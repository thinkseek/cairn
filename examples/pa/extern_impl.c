#include <stdint.h>

/* Clean foreign black-box implementations linked against Cairn's verified LLVM object. */
int32_t pa_ext_run_handler(int32_t tool_id) {
  return tool_id < 0 ? -tool_id : tool_id;
}

int32_t pa_ext_enqueue_approval(int32_t tool_id) {
  return tool_id == 0 ? 1 : (tool_id < 0 ? -tool_id : tool_id);
}

int32_t pa_ext_redact_output(int32_t raw_code) {
  return raw_code < 0 ? 0 : raw_code;
}
