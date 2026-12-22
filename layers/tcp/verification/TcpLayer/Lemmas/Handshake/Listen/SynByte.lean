import TcpSegment
import RfcFormTcpReading
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpSegmentRfc.Constants

/-! # The flags octet of a received SYN

A segment the wire accepts carries its flags in octet 13 (RFC 9293 section
3.1). `Tcp::take_with_mtu` reads that octet to send a SYN to the general
path; for a SYN the SYN bit is set there.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

/-- A segment the wire accepts with SYN set has the SYN bit in octet 13. -/
theorem syn_byte_of_received {net : TcpProtoSpec.Network} {bytes : Slice U8}
    {seg : TcpProtoSpec.Segment}
    (received : TcpProtoSpec.Received net (TcpProtoSpec.HostCalls.tcpOcts bytes.val) (.accept seg))
    (syn : seg.header.flags.syn = true) :
    fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes ∧
    ∃ b, Slice.index_usize bytes 13#usize = ok b ∧ b &&& arrive.SYN ≠ 0#u8 := by
  have long : 20 ≤ bytes.length := by
    have h := received.1
    simpa [TcpProtoSpec.HostCalls.tcpOcts, Slice.length, TcpProtoSpec.fixedHeaderLen] using h
  refine ⟨?_, ?_⟩
  · have fixed : (fictionet_proto_tcp.segment.FIXED_LEN).val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    rw [fixed, Slice.len_val]; exact long
  · obtain ⟨b, read, value⟩ := TcpLayerAcceptable.ok_of_spec
      (Slice.index_usize_spec bytes 13#usize (by simp [Slice.length] at long ⊢; omega))
    refine ⟨b, read, ?_⟩
    have header := received.2.2.2.2.2.1
    have flags := congrArg (fun h => h.flags.syn) header
    simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.Flags.ofNat] at flags
    have octet : TcpProtoSpec.byteAt (TcpProtoSpec.HostCalls.tcpOcts bytes.val) 13 = bytes.val[13]!.val :=
      TcpSegmentRfc.byteAt_tb bytes.val 13 (by simp [Slice.length] at long; omega)
    rw [syn, octet] at flags
    have bit : b.val.testBit 1 = true := by
      rw [value]; have h13 := flags.symm; have lt : 13 < bytes.val.length := by simp [Slice.length] at long; omega
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt] using h13
    intro zero
    have set := (TcpLayerTopHandshakeArriveListenSyn.flag_test_iff b arrive.SYN 1
      (by simp [arrive.SYN_eq]) (by omega)).mpr bit
    rw [zero] at set
    simp at set

end TcpLayerListenMtu
