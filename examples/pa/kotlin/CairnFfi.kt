// Cross-language golden-vector consumer for Cairn's PA C ABI (Kotlin/JNI).
//
// Pure Kotlin standard library: a tiny built-in JSON reader parses the shared
// `golden_vectors.json` corpus, the `CairnFfi` external methods forward through
// `cairn_jni.c` to the verified `libcairn.a`, and every vector is asserted with
// a `golden:<id>` marker. Prints `KOTLIN_CAIRN_FFI_OK <count>`.

package cairn.pa

import java.io.File
import kotlin.system.exitProcess

// Explicit per-vector marker anchors. tests/ffi_golden.rs verifies every JSON id
// appears here as `golden:<id>`; a new vector without an anchor fails the gate.
val GOLDEN_MARKERS: List<String> = listOf(
    "golden:eval_low_auto_allow",
    "golden:eval_low_denied_match",
    "golden:eval_low_no_allowed_match",
    "golden:eval_medium_allowed",
    "golden:eval_medium_denied",
    "golden:eval_high_allowed",
    "golden:eval_high_denied",
    "golden:eval_high_no_matches",
    "golden:decide_pending_approve",
    "golden:decide_pending_deny",
    "golden:decide_pending_expired",
    "golden:decide_approved_sticky",
    "golden:decide_denied_sticky",
    "golden:decide_expired_sticky",
    "golden:guard_idle_begin",
    "golden:guard_confirm_match",
    "golden:guard_confirm_wrong_id",
    "golden:guard_reset_from_confirming",
    "golden:guard_cancel_confirming",
    "golden:guard_cancel_idle",
    "golden:guard_begin_blank_id",
    "golden:guard_begin_wrong_req_state",
    "golden:guard_submitted_begin_same",
    "golden:guard_submitted_begin_diff_id",
    "golden:dispatch_low_executed",
    "golden:dispatch_denied",
    "golden:dispatch_high_pending",
    "golden:dispatch_medium_pending",
    "golden:dispatch_low_not_allowed",
    "golden:dispatch_denied_high",
    "golden:dispatch_medium_no_match",
    "golden:dispatch_low_executed_negative_tool",
)

val GOLDEN_MARKER_SET: Set<String> = GOLDEN_MARKERS.toSet()

/** Minimal recursive-descent JSON parser returning Map/List/String/Number/Boolean/null. */
object MiniJson {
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

class CairnFfi {
    external fun evaluate(risk: Int, deniedMatch: Boolean, allowedMatch: Boolean): Int
    external fun decide(state: Int, decision: Int, expired: Boolean): Int
    external fun guardStep(
        guardState: Int,
        action: Int,
        reqState: Int,
        sameId: Boolean,
        blankId: Boolean,
    ): Int
    external fun dispatch(
        risk: Int,
        deniedMatch: Boolean,
        allowedMatch: Boolean,
        toolId: Int,
    ): Int

    companion object {
        @JvmStatic
        fun main(args: Array<String>) {
            if (args.size < 2) {
                System.err.println("usage: CairnFfi <golden_vectors.json> <libcairn_jni.so>")
                exitProcess(2)
            }
            val vectorsPath = args[0]
            val jniLibPath = args[1]
            System.load(File(jniLibPath).absolutePath)

            @Suppress("UNCHECKED_CAST")
            val root = MiniJson.parse(File(vectorsPath).readText(Charsets.UTF_8)) as Map<String, Any?>
            check(root["schema"] == "cairn.golden.v1") { "unexpected golden schema" }
            @Suppress("UNCHECKED_CAST")
            val vectors = root["vectors"] as List<Any?>

            val ffi = CairnFfi()
            var count = 0
            for (rawVector in vectors) {
                @Suppress("UNCHECKED_CAST")
                val vector = rawVector as Map<String, Any?>
                val id = vector["id"] as String
                val symbol = vector["symbol"] as String
                val expected = (vector["expected"] as Number).toInt()
                @Suppress("UNCHECKED_CAST")
                val rawArgs = vector["args"] as List<Any?>

                val marker = "golden:$id"
                check(marker in GOLDEN_MARKER_SET) { "missing Kotlin marker for vector $id" }

                val actual = callSymbol(ffi, symbol, rawArgs)
                if (actual != expected) {
                    System.err.println(
                        "$marker FAIL expected=$expected actual=$actual symbol=$symbol"
                    )
                    exitProcess(1)
                }
                println("$marker PASS actual=$actual")
                count++
            }
            println("KOTLIN_CAIRN_FFI_OK $count")
        }

        private fun argMap(arg: Any?): Map<String, Any?> {
            @Suppress("UNCHECKED_CAST")
            return arg as Map<String, Any?>
        }

        private fun asInt(arg: Any?, index: Int): Int {
            val a = argMap(arg)
            check(a["ty"] != "bool") { "arg #$index is bool but slot is integer" }
            return (a["value"] as Number).toInt()
        }

        private fun asBool(arg: Any?, index: Int): Boolean {
            val a = argMap(arg)
            check(a["ty"] == "bool") { "arg #$index must be bool" }
            return (a["value"] as Number).toInt() != 0
        }

        private fun callSymbol(ffi: CairnFfi, symbol: String, args: List<Any?>): Int = when (symbol) {
            "cairn_pa_approval__evaluate" ->
                ffi.evaluate(asInt(args[0], 0), asBool(args[1], 1), asBool(args[2], 2))
            "cairn_pa_approval__decide" ->
                ffi.decide(asInt(args[0], 0), asInt(args[1], 1), asBool(args[2], 2))
            "cairn_pa_guard__step" ->
                ffi.guardStep(
                    asInt(args[0], 0),
                    asInt(args[1], 1),
                    asInt(args[2], 2),
                    asBool(args[3], 3),
                    asBool(args[4], 4),
                )
            "cairn_pa_tools__dispatch" ->
                ffi.dispatch(
                    asInt(args[0], 0),
                    asBool(args[1], 1),
                    asBool(args[2], 2),
                    asInt(args[3], 3),
                )
            else -> error("unknown cairn symbol $symbol")
        }
    }
}
