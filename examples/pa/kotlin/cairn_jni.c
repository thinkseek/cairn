/*
 * JNI bridge for the Cairn PA golden-vector consumer.
 *
 * Thin forwarders from `cairn.pa.CairnFfi` native methods to the verified C ABI
 * symbols emitted in cairn.h. All golden expectations and per-vector markers
 * live in examples/pa/kotlin/CairnFfi.kt (driven by golden_vectors.json); this
 * file has no vector table of its own.
 *
 * The shared library is linked against the same libcairn.a release object plus
 * examples/pa/extern_impl.c used by the C / Rust / Python / Swift layers.
 */

#include <jni.h>
#include <stdint.h>

#include "cairn.h"

JNIEXPORT jint JNICALL
Java_cairn_pa_CairnFfi_evaluate(JNIEnv *env, jobject thiz,
                                jint risk, jboolean denied_match,
                                jboolean allowed_match) {
  (void)env;
  (void)thiz;
  return (jint)cairn_pa_approval__evaluate(
      (int32_t)risk,
      denied_match == JNI_TRUE,
      allowed_match == JNI_TRUE);
}

JNIEXPORT jint JNICALL
Java_cairn_pa_CairnFfi_decide(JNIEnv *env, jobject thiz,
                              jint state, jint decision, jboolean expired) {
  (void)env;
  (void)thiz;
  return (jint)cairn_pa_approval__decide(
      (int32_t)state, (int32_t)decision, expired == JNI_TRUE);
}

JNIEXPORT jint JNICALL
Java_cairn_pa_CairnFfi_guardStep(JNIEnv *env, jobject thiz,
                                 jint guard_state, jint action,
                                 jint req_state, jboolean same_id,
                                 jboolean blank_id) {
  (void)env;
  (void)thiz;
  return (jint)cairn_pa_guard__step(
      (int32_t)guard_state,
      (int32_t)action,
      (int32_t)req_state,
      same_id == JNI_TRUE,
      blank_id == JNI_TRUE);
}

JNIEXPORT jint JNICALL
Java_cairn_pa_CairnFfi_dispatch(JNIEnv *env, jobject thiz,
                                jint risk, jboolean denied_match,
                                jboolean allowed_match, jint tool_id) {
  (void)env;
  (void)thiz;
  return (jint)cairn_pa_tools__dispatch(
      (int32_t)risk,
      denied_match == JNI_TRUE,
      allowed_match == JNI_TRUE,
      (int32_t)tool_id);
}
