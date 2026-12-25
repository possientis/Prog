# Legacy bitcoinj regression tests

Run `./test.sh`, or the parent `../test.sh`. GCJ remains disabled in the parent.

The tests retain bitcoinj 0.14.4 and the dependencies linked under `lib/`.
They require a JDK supporting `java.util.HexFormat` (Java 17 or later), a C
compiler, pkg-config, and libsecp256k1 development headers/library. Restoration
was verified on Debian with OpenJDK 21 and libsecp256k1 0.7.0.

`test.sh` compiles classes and a small JNI adapter into an allocated temporary
directory, then removes it on normal exit and compiler/test failure. Signal
termination cleanup has not been verified. No system library or JAR is
replaced. An explicit Java source path prevents stale classes in this source
directory from contaminating a clean temporary build.

The adapter implements ONLY the bitcoinj JNI entry points needed here: context
creation/destruction, ECDSA signing, and ECDSA verification. It delegates the
cryptographic operations to the installed libsecp256k1. Its filename satisfies
bitcoinj's historical `loadLibrary("secp256k1")`; its distinct SONAME and the
installed library's versioned SONAME keep the adapter and implementation apart.
The remaining historical NativeSecp256k1 APIs (tweaks, ECDH, Schnorr, etc.) are
not provided by this adapter. It is not a general-purpose JNI replacement.

`Test_NativeBridge` checks that native support is really enabled, native/Java
signatures agree, verification accepts valid compressed/uncompressed public
keys, invalid inputs are rejected, and unsuitable JNI buffers raise Java
exceptions. Existing native-signature assertions remain enabled.

The suite restores historical offline examples, not a supported production
wallet stack. Existing TODO/placeholder checks remain limitations of the
original examples; successful execution is not a security audit.
