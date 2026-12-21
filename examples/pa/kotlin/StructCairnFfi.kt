// Cross-language product-struct golden-vector consumer for Cairn's PA C ABI
// (Kotlin/JNI).
//
// Pure Kotlin standard library: a tiny built-in JSON reader parses the shared
// `struct_golden_vectors.json` corpus, the data classes model the three C
// structs, and the `StructCairnFfi` native methods marshal primitive fields
// through `cairn_struct_jni.c` to the verified cairn.h structs. Every vector is
// asserted with a literal `golden_struct:<id>` marker. Prints
// `KOTLIN_CAIRN_STRUCT_FFI_OK <count>`.

package cairn.pa

import java.io.File
import kotlin.system.exitProcess

// Explicit per-vector marker anchors. tests/ffi_struct_golden.rs verifies every
// JSON id appears here as `golden_struct:<id>`; a new vector without an anchor
// fails the marker-coverage gate.
val STRUCT_GOLDEN_MARKERS: List<String> = listOf(
    "golden_struct:eval_req_low_allowed",
    "golden_struct:eval_req_low_denied",
    "golden_struct:eval_req_medium_allowed",
    "golden_struct:eval_req_high_allowed",
    "golden_struct:eval_req_low_not_allowed",
    "golden_struct:eval_req_high_denied",
    "golden_struct:norm_env_steady",
    "golden_struct:norm_env_negative_attempts",
    "golden_struct:norm_env_zero",
    "golden_struct:norm_env_high_values",
    "golden_struct:check_env_steady",
    "golden_struct:check_env_clamp",
    "golden_struct:check_env_zero",
    "golden_struct:dispatch_low_allowed",
    "golden_struct:dispatch_denied",
    "golden_struct:dispatch_medium_pending",
)

val STRUCT_GOLDEN_MARKER_SET: Set<String> = STRUCT_GOLDEN_MARKERS.toSet()

/** Kotlin models of the cairn.h product structs. */
data class DecisionBadge(val allow: Boolean, val code: Int)

data class AuditRequest(
    val risk: Int,
    val toolId: Int,
    val allowed: Boolean,
    val denied: Boolean,
)

data class GuardEnvelope(
    val risk: Int,
    val toolId: Int,
    val attempts: Int,
    val budgetTag: Int,
    val policyCode: Int,
)

/** Minimal recursive-descent JSON parser returning Map/List/String/Number/Boolean. */
object StructMiniJson {
    fun parse(text: String): Any? = Parser(text).parseValue()

    private class Parser(private val text: String) {
        private var pos = 0

        fun parseValue(): Any? {
            skipWs()
            return when (text[pos]) {
                '{' -> parseObject()
                '[' -> parseArray()
                '"' -> parseString()
                't', 'f' -> parseBool()
                'n' -> parseNull()
                '-' -> parseNumber()
                in '0'..'9' -> parseNumber()
                else -> error("unexpected character '${text[pos]}' at $pos")
            }
        }

        private fun skipWs() {
            while (pos < text.length && text[pos].isWhitespace()) pos++
        }

        private fun parseObject(): Map<String, Any?> {
            pos++ // {
            val map = linkedMapOf<String, Any?>()
            skipWs()
            if (text[pos] == '}') {
                pos++
                return map
            }
            while (true) {
                skipWs()
                val key = parseString()
                skipWs()
                require(text[pos] == ':') { "expected ':' at $pos" }
                pos++
                val value = parseValue()
                map[key] = value
                skipWs()
                when (text[pos]) {
                    ',' -> {
                        pos++
                        continue
                    }
                    '}' -> {
                        pos++
                        return map
                    }
                    else -> error("expected ',' or '}' at $pos")
                }
            }
        }

        private fun parseArray(): List<Any?> {
            pos++ // [
            val list = mutableListOf<Any?>()
            skipWs()
            if (text[pos] == ']') {
                pos++
                return list
            }
            while (true) {
                list.add(parseValue())
                skipWs()
                when (text[pos]) {
                    ',' -> {
                        pos++
                        continue
                    }
                    ']' -> {
                        pos++
                        return list
                    }
                    else -> error("expected ',' or ']' at $pos")
                }
            }
        }

        private fun parseString(): String {
            require(text[pos] == '"') { "expected string at $pos" }
            pos++
            val sb = StringBuilder()
            while (pos < text.length) {
                val c = text[pos++]
                if (c == '"') return sb.toString()
                if (c != '\\') {
                    sb.append(c)
                    continue
                }
                val esc = text[pos++]
                when (esc) {
                    '"' -> sb.append('"')
                    '\\' -> sb.append('\\')
                    '/' -> sb.append('/')
                    'b' -> sb.append('\b')
                    'f' -> sb.append('\u000C')
                    'n' -> sb.append('\n')
                    'r' -> sb.append('\r')
                    't' -> sb.append('\t')
                    'u' -> {
                        val hex = text.substring(pos, pos + 4)
                        pos += 4
                        sb.append(hex.toInt(16).toChar())
                    }
                    else -> error("bad escape \\$esc")
                }
            }
            error("unterminated string")
        }

        private fun parseBool(): Boolean {
            if (text.startsWith("true", pos)) {
                pos += 4
                return true
            }
            if (text.startsWith("false", pos)) {
                pos += 5
                return false
            }
            error("invalid literal at $pos")
        }

        private fun parseNull(): Nothing? {
            require(text.startsWith("null", pos)) { "invalid literal at $pos" }
            pos += 4
            return null
        }

        private fun parseNumber(): Number {
            val start = pos
            if (text[pos] == '-') pos++
            while (pos < text.length && (text[pos].isDigit() || text[pos] in ".eE+-")) pos++
            val token = text.substring(start, pos)
            return if (token.contains('.') || token.contains('e') || token.contains('E')) {
                token.toDouble()
            } else {
                token.toLong()
            }
        }
    }
}

class StructCairnFfi {
    // Badge outputs are packed as [allow(0/1), code].
    external fun evaluateRequest(
        risk: Int, toolId: Int, allowed: Boolean, denied: Boolean,
    ): IntArray

    external fun dispatchBadge(
        risk: Int, toolId: Int, allowed: Boolean, denied: Boolean,
    ): IntArray

    // Envelope outputs are packed as [risk, toolId, attempts, budgetTag, policyCode].
    external fun normalizeEnvelope(
        risk: Int, toolId: Int, attempts: Int, budgetTag: Int, policyCode: Int,
    ): IntArray

    external fun checkEnvelope(
        risk: Int, toolId: Int, attempts: Int, budgetTag: Int, policyCode: Int,
    ): IntArray

    companion object {
        @JvmStatic
        fun main(args: Array<String>) {
            if (args.size < 2) {
                System.err.println("usage: StructCairnFfi <struct_golden_vectors.json> <libcairn_struct_jni.so>")
                exitProcess(2)
            }
            val vectorsPath = args[0]
            val jniLibPath = args[1]
            System.load(File(jniLibPath).absolutePath)

            val root = StructMiniJson.parse(File(vectorsPath).readText(Charsets.UTF_8)) as Map<String, Any?>
            check(root["schema"] == "cairn.struct_golden.v1") { "unexpected struct golden schema" }
            val vectors = root["vectors"] as List<Any?>

            val ffi = StructCairnFfi()
            var count = 0
            for (rawVector in vectors) {
                val vector = rawVector as Map<String, Any?>
                val id = vector["id"] as String
                val symbol = vector["symbol"] as String
                val marker = "golden_struct:$id"
                check(marker in STRUCT_GOLDEN_MARKER_SET) { "missing Kotlin marker for vector $id" }

                val input = vector["input"] as Map<String, Any?>
                val expected = vector["expected"] as Map<String, Any?>
                val mismatch = when (symbol) {
                    "cairn_pa_policy_struct__evaluate_request" -> {
                        val got = ffi.evaluateRequest(
                            input.int("risk"), input.int("tool_id"),
                            input.bool("allowed"), input.bool("denied"),
                        )
                        badgeMismatch(got, expected)
                    }
                    "cairn_pa_policy_struct__dispatch_badge" -> {
                        val got = ffi.dispatchBadge(
                            input.int("risk"), input.int("tool_id"),
                            input.bool("allowed"), input.bool("denied"),
                        )
                        badgeMismatch(got, expected)
                    }
                    "cairn_pa_policy_struct__normalize_envelope" -> {
                        val got = ffi.normalizeEnvelope(
                            input.int("risk"), input.int("tool_id"), input.int("attempts"),
                            input.int("budget_tag"), input.int("policy_code"),
                        )
                        envelopeMismatch(got, expected)
                    }
                    "cairn_pa_policy_struct__check_envelope" -> {
                        val got = ffi.checkEnvelope(
                            input.int("risk"), input.int("tool_id"), input.int("attempts"),
                            input.int("budget_tag"), input.int("policy_code"),
                        )
                        envelopeMismatch(got, expected)
                    }
                    else -> error("unknown cairn symbol $symbol")
                }

                if (mismatch != null) {
                    System.err.println("$marker FAIL $mismatch symbol=$symbol")
                    exitProcess(1)
                }
                println("$marker PASS")
                count++
            }
            println("KOTLIN_CAIRN_STRUCT_FFI_OK $count")
        }

        private fun Map<String, Any?>.int(key: String): Int = (this[key] as Number).toInt()

        private fun Map<String, Any?>.bool(key: String): Boolean = when (val value = this[key]) {
            is Boolean -> value
            is Number -> value.toInt() != 0
            else -> error("field $key must be a JSON bool")
        }

        private fun badgeMismatch(got: IntArray, expected: Map<String, Any?>): String? {
            check(got.size == 2) { "badge JNI result must have 2 ints" }
            if (expected.containsKey("allow")) {
                val want = (expected["allow"] as Boolean)
                if (got[0] != if (want) 1 else 0) {
                    return "allow expected=$want actual=${got[0] != 0}"
                }
            }
            if (expected.containsKey("code")) {
                val want = (expected["code"] as Number).toInt()
                if (got[1] != want) return "code expected=$want actual=${got[1]}"
            }
            return null
        }

        private fun envelopeMismatch(got: IntArray, expected: Map<String, Any?>): String? {
            check(got.size == 5) { "envelope JNI result must have 5 ints" }
            val names = listOf("risk", "tool_id", "attempts", "budget_tag", "policy_code")
            for ((idx, name) in names.withIndex()) {
                if (expected.containsKey(name)) {
                    val want = (expected[name] as Number).toInt()
                    if (got[idx] != want) return "$name expected=$want actual=${got[idx]}"
                }
            }
            return null
        }
    }
}
