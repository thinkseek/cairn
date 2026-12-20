#include <stdint.h>

static int32_t nonneg_i32(int32_t x) {
  if (x == INT32_MIN) {
    return INT32_MAX;
  }
  return x < 0 ? -x : x;
}

/* Clean foreign black-box implementations linked against Cairn's verified LLVM object. */
int32_t pa_ext_run_handler(int32_t tool_id) {
  return nonneg_i32(tool_id);
}

int32_t pa_ext_enqueue_approval(int32_t tool_id) {
  return tool_id == 0 ? 1 : nonneg_i32(tool_id);
}

int32_t pa_ext_redact_output(int32_t raw_code) {
  return raw_code < 0 ? 0 : raw_code;
}
