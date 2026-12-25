/* Test-only adapter for bitcoinj 0.14.4's context, signing and verification
 * JNI interfaces. Cryptographic operations remain in installed libsecp256k1.
 * This is not a replacement for bitcoinj's complete historical JNI library.
 */
#include <jni.h>
#include <secp256k1.h>
#include <stdint.h>
#include <errno.h>
#include <sys/random.h>

static void fail(JNIEnv *env, const char *message) {
    jclass type = (*env)->FindClass(env, "java/lang/IllegalArgumentException");
    if (type != NULL) {
        (*env)->ThrowNew(env, type, message);
        (*env)->DeleteLocalRef(env, type);
    }
}

static secp256k1_context *context(JNIEnv *env, jlong handle) {
    if (handle == 0) {
        fail(env, "Missing secp256k1 context");
        return NULL;
    }
    return (secp256k1_context *)(uintptr_t)handle;
}

static const unsigned char *buffer(JNIEnv *env, jobject bytes, jlong length) {
    if (bytes == NULL || (*env)->GetDirectBufferCapacity(env, bytes) < length) {
        fail(env, "Expected a direct buffer with sufficient capacity");
        return NULL;
    }
    const unsigned char *data = (*env)->GetDirectBufferAddress(env, bytes);
    if (data == NULL) {
        fail(env, "Expected a direct buffer");
    }
    return data;
}

JNIEXPORT jlong JNICALL
Java_org_bitcoin_Secp256k1Context_secp256k1_1init_1context(JNIEnv *env, jclass type) {
    (void)type;
    secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    unsigned char seed[32];
    size_t used = 0;
    while (used < sizeof seed) {
        ssize_t count = getrandom(seed + used, sizeof seed - used, 0);
        if (count < 0 && errno == EINTR) {
            continue;
        }
        if (count <= 0) {
            secp256k1_context_destroy(ctx);
            fail(env, "Could not obtain context randomization bytes");
            return 0;
        }
        used += (size_t)count;
    }
    if (!secp256k1_context_randomize(ctx, seed)) {
        secp256k1_context_destroy(ctx);
        fail(env, "Could not randomize secp256k1 context");
        return 0;
    }
    return (jlong)(uintptr_t)ctx;
}

JNIEXPORT void JNICALL
Java_org_bitcoin_NativeSecp256k1_secp256k1_1destroy_1context(
        JNIEnv *env, jclass type, jlong handle) {
    (void)type;
    secp256k1_context *ctx = context(env, handle);
    if (ctx != NULL) {
        secp256k1_context_destroy(ctx);
    }
}

JNIEXPORT jobjectArray JNICALL
Java_org_bitcoin_NativeSecp256k1_secp256k1_1ecdsa_1sign(
        JNIEnv *env, jclass type, jobject bytes, jlong handle) {
    (void)type;
    secp256k1_context *ctx = context(env, handle);
    if (ctx == NULL) return NULL;
    const unsigned char *data = buffer(env, bytes, 64);
    if (data == NULL) return NULL;

    secp256k1_ecdsa_signature signature;
    unsigned char encoded[72];
    size_t length = sizeof encoded;
    int ok = secp256k1_ecdsa_sign(ctx, &signature, data, data + 32, NULL, NULL);
    if (ok) {
        ok = secp256k1_ecdsa_signature_serialize_der(ctx, encoded, &length, &signature);
    }
    if (!ok) length = 0;

    /* bitcoinj expects {DER bytes, {length, success}}. */
    jclass byte_array = (*env)->FindClass(env, "[B");
    if (byte_array == NULL) return NULL;
    jobjectArray result = (*env)->NewObjectArray(env, 2, byte_array, NULL);
    (*env)->DeleteLocalRef(env, byte_array);
    if (result == NULL) return NULL;
    jbyteArray der = (*env)->NewByteArray(env, (jsize)length);
    if (der == NULL) return NULL;
    jbyteArray metadata = (*env)->NewByteArray(env, 2);
    if (metadata == NULL) return NULL;
    jbyte status[2] = {(jbyte)length, (jbyte)ok};
    if (length != 0) {
        (*env)->SetByteArrayRegion(env, der, 0, (jsize)length, (const jbyte *)encoded);
    }
    (*env)->SetByteArrayRegion(env, metadata, 0, 2, status);
    (*env)->SetObjectArrayElement(env, result, 0, der);
    (*env)->SetObjectArrayElement(env, result, 1, metadata);
    (*env)->DeleteLocalRef(env, der);
    (*env)->DeleteLocalRef(env, metadata);
    return result;
}

JNIEXPORT jint JNICALL
Java_org_bitcoin_NativeSecp256k1_secp256k1_1ecdsa_1verify(
        JNIEnv *env, jclass type, jobject bytes, jlong handle,
        jint signature_length, jint public_length) {
    (void)type;
    secp256k1_context *ctx = context(env, handle);
    if (ctx == NULL) return 0;
    if (signature_length <= 0 || signature_length > 72 ||
            (public_length != 33 && public_length != 65)) return 0;
    const unsigned char *data = buffer(env, bytes,
            32 + (jlong)signature_length + public_length);
    if (data == NULL) return 0;
    secp256k1_ecdsa_signature signature;
    secp256k1_pubkey public_key;
    return secp256k1_ecdsa_signature_parse_der(ctx, &signature, data + 32,
                (size_t)signature_length) &&
           secp256k1_ec_pubkey_parse(ctx, &public_key, data + 32 + signature_length,
                (size_t)public_length) &&
           secp256k1_ecdsa_verify(ctx, &signature, data, &public_key);
}
