import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Cookie.OpenCookieListener

/-! # The flags octet of a decoded segment

`Tcp::take_with_mtu` routes a segment by octet 13 of its bytes; the general
path reads the flags `decode_received` decoded. For a segment
`decode_received` accepts they are the same octet (`flags_octet`, RFC 9293
section 3.1). An ACK without SYN and RST among the decoded flags, read as
`confirm_cookie` reads them, is one among the octet's as `take_cookie_ack`
reads them (`ack_only_of_confirmBits`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (tcpOcts)

set_option autoImplicit false

namespace TcpLayerTimeWaitRoute

/-- A segment `decode_received` accepts carries its decoded flags in octet 13. -/
theorem flags_octet {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    Slice.index_usize bytes 13#usize = ok decoded.fields.flags := by
  obtain ⟨h20, -, -, -, hph⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨b, read, value⟩ := TcpLayerAcceptable.ok_of_spec
    (Slice.index_usize_spec bytes 13#usize (by simp [Slice.length] at h20 ⊢; omega))
  rw [read]
  congr 1
  have flags := congrArg TcpProtoSpec.Header.flags hph
  simp only [TcpSegmentRfc.hdrOf, TcpProtoSpec.parseHeader] at flags
  have octet : TcpProtoSpec.byteAt (tcpOcts bytes.val) 13 = bytes.val[13]!.val :=
    TcpSegmentRfc.byteAt_tb bytes.val 13 (by simp [Slice.length] at h20; omega)
  have bval : b.val = bytes.val[13]!.val := by
    rw [value]
    have lt : 13 < bytes.val.length := by simp [Slice.length] at h20; omega
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  rw [octet, ← bval] at flags
  simp only [TcpProtoSpec.Flags.ofNat, TcpProtoSpec.Flags.mk.injEq] at flags
  obtain ⟨c7, c6, c5, c4, c3, c2, c1, c0⟩ := flags
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < 8
  · interval_cases i <;> simp_all
  · have big : (256 : Nat) ≤ 2 ^ i :=
      calc (256 : Nat) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have b8 : b.val < 256 := by have := b.hBounds; simpa [U8.size] using this
    have f8 : decoded.fields.flags.val < 256 := by
      have := decoded.fields.flags.hBounds; simpa [U8.size] using this
    have lb : b.val < 2 ^ i := lt_of_lt_of_le b8 big
    have lf : decoded.fields.flags.val < 2 ^ i := lt_of_lt_of_le f8 big
    rw [Nat.testBit_lt_two_pow lb, Nat.testBit_lt_two_pow lf]

private theorem ack_only_nat : ∀ x < 256, x &&& 22 = 16 → x &&& 20 = 16 := by decide +kernel

/-- Flags whose SYN, ACK and RST bits are ACK only have ACK and no RST. -/
theorem ack_only_of_confirmBits {f : U8} (bits : TcpEffect.confirmBits f = arrive.ACK) :
    (f &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK := by
  have hv : f.val &&& 22 = 16 := by
    have := congrArg UScalar.val bits
    unfold TcpEffect.confirmBits at this
    rw [UScalar.val_and] at this
    simpa [arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq] using this
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have lt : f.val < 256 := by have := f.hBounds; simpa [U8.size] using this
  simpa [arrive.ACK_eq, arrive.RST_eq] using ack_only_nat f.val lt hv

end TcpLayerTimeWaitRoute
