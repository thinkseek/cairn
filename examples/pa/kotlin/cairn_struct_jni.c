/*
 * JNI bridge for the Cairn product-struct golden-vector consumer.
 *
 * Marshals the primitive fields of `cairn.pa.StructCairnFfi` native methods into
 * the generated cairn.h structs and calls the verified C ABI symbols. Struct
 * arguments/returns are passed by value through the natural C ABI (including the
 * >16B GuardEnvelope stack/sret lowering), so this file is the single place that
 * touches the C struct layouts; the Kotlin side only sees primitive arrays.
 *
 * Linked against the same release object + examples/pa/struct_extern_impl.c used
 * by the C / Rust / Python / Swift layers. No golden expectation table lives here.
 */

#include <jni.h>
#include <stdint.h>

#include "cairn.h"

JNIEXPORT jintArray JNICALL
Java_cairn_pa_StructCairnFfi_evaluateRequest(JNIEnv *env, jobject thiz,
                                             jint risk, jint tool_id,
                                             jboolean allowed, jboolean denied) {
  (void)thiz;
  cairn_pa_policy_struct_AuditRequest req = {
      (int32_t)risk, (int32_t)tool_id,
      allowed == JNI_TRUE, denied == JNI_TRUE};
  cairn_pa_policy_struct_DecisionBadge badge =
      cairn_pa_policy_struct__evaluate_request(req);
  jint out[2] = {badge.allow ? 1 : 0, (jint)badge.code};
  jintArray arr = (*env)->NewIntArray(env, 2);
  if (arr != NULL) {
    (*env)->SetIntArrayRegion(env, arr, 0, 2, out);
  }
  return arr;
}

JNIEXPORT jintArray JNICALL
Java_cairn_pa_StructCairnFfi_dispatchBadge(JNIEnv *env, jobject thiz,
                                           jint risk, jint tool_id,
                                           jboolean allowed, jboolean denied) {
  (void)thiz;
  cairn_pa_policy_struct_AuditRequest req = {
      (int32_t)risk, (int32_t)tool_id,
      allowed == JNI_TRUE, denied == JNI_TRUE};
  cairn_pa_policy_struct_DecisionBadge badge =
      cairn_pa_policy_struct__dispatch_badge(req);
  jint out[2] = {badge.allow ? 1 : 0, (jint)badge.code};
  jintArray arr = (*env)->NewIntArray(env, 2);
  if (arr != NULL) {
    (*env)->SetIntArrayRegion(env, arr, 0, 2, out);
  }
  return arr;
}

JNIEXPORT jintArray JNICALL
Java_cairn_pa_StructCairnFfi_normalizeEnvelope(JNIEnv *env, jobject thiz,
                                              jint risk, jint tool_id,
                                              jint attempts, jint budget_tag,
                                              jint policy_code) {
  (void)thiz;
  cairn_pa_policy_struct_GuardEnvelope env_struct = {
      (int32_t)risk, (int32_t)tool_id, (int32_t)attempts,
      (int32_t)budget_tag, (int32_t)policy_code};
  cairn_pa_policy_struct_GuardEnvelope out_struct =
      cairn_pa_policy_struct__normalize_envelope(env_struct);
  jint out[5] = {
      (jint)out_struct.risk, (jint)out_struct.tool_id,
      (jint)out_struct.attempts, (jint)out_struct.budget_tag,
      (jint)out_struct.policy_code};
  jintArray arr = (*env)->NewIntArray(env, 5);
  if (arr != NULL) {
    (*env)->SetIntArrayRegion(env, arr, 0, 5, out);
  }
  return arr;
}

JNIEXPORT jintArray JNICALL
Java_cairn_pa_StructCairnFfi_checkEnvelope(JNIEnv *env, jobject thiz,
                                           jint risk, jint tool_id,
                                           jint attempts, jint budget_tag,
                                           jint policy_code) {
  (void)thiz;
  cairn_pa_policy_struct_GuardEnvelope env_struct = {
      (int32_t)risk, (int32_t)tool_id, (int32_t)attempts,
      (int32_t)budget_tag, (int32_t)policy_code};
  cairn_pa_policy_struct_GuardEnvelope out_struct =
      cairn_pa_policy_struct__check_envelope(env_struct);
  jint out[5] = {
      (jint)out_struct.risk, (jint)out_struct.tool_id,
      (jint)out_struct.attempts, (jint)out_struct.budget_tag,
      (jint)out_struct.policy_code};
  jintArray arr = (*env)->NewIntArray(env, 5);
  if (arr != NULL) {
    (*env)->SetIntArrayRegion(env, arr, 0, 5, out);
  }
  return arr;
}
