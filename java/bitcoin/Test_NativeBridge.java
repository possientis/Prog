import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;

import org.bitcoin.NativeSecp256k1;
import org.bitcoin.Secp256k1Context;
import org.bitcoinj.core.ECKey;
import org.bitcoinj.core.Sha256Hash;

public class Test_NativeBridge extends Test_Abstract {
  public void run() {
    logMessage("Native signing/verification adapter unit test running ...");
    checkCondition(Secp256k1Context.isEnabled(), "native bridge enabled");
    checkCondition(Secp256k1Context.getContext() != 0, "native context created");
    try {
      ECKey key = new ECKey();
      Sha256Hash hash = Sha256Hash.of(
          "bitcoinj JNI interoperability".getBytes(StandardCharsets.UTF_8));
      byte[] signature = NativeSecp256k1.sign(hash.getBytes(), key.getPrivKeyBytes());
      byte[] reference = EC_Test_Utils.signSpongy(hash, key.getPrivKeyBytes()).encodeToDER();
      checkCondition(Arrays.equals(signature, reference), "native/Java signature agreement");
      checkCondition(NativeSecp256k1.verify(hash.getBytes(), signature, key.getPubKey()),
          "native verify compressed public key");
      checkCondition(NativeSecp256k1.verify(hash.getBytes(), signature,
          key.decompress().getPubKey()), "native verify uncompressed public key");
      byte[] differentHash = hash.getBytes().clone();
      differentHash[0] ^= 1;
      checkCondition(!NativeSecp256k1.verify(differentHash, signature, key.getPubKey()),
          "native reject different message");
      checkCondition(!NativeSecp256k1.verify(hash.getBytes(), new byte[] {0}, key.getPubKey()),
          "native reject malformed DER");

      // Exercise the adapter's boundary checks, below Java's public wrappers.
      Method sign = NativeSecp256k1.class.getDeclaredMethod(
          "secp256k1_ecdsa_sign", ByteBuffer.class, long.class);
      sign.setAccessible(true);
      rejectBuffer(sign, ByteBuffer.allocate(64));
      rejectBuffer(sign, ByteBuffer.allocateDirect(63));
      rejectBuffer(sign, null);
    } catch (Exception e) {
      throw new AssertionError("Native adapter regression", e);
    }
  }

  private void rejectBuffer(Method sign, ByteBuffer buffer) throws Exception {
    try {
      sign.invoke(null, buffer, Secp256k1Context.getContext());
      checkCondition(false, "native reject unsuitable buffer");
    } catch (InvocationTargetException e) {
      checkCondition(e.getCause() instanceof IllegalArgumentException,
          "native buffer error reported as a Java exception");
    }
  }
}
