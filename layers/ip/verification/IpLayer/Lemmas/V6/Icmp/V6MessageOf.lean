import IcmpHeaderRfc
import IpLayer.Lemmas.V6.Icmp.V6Echo
import IpLayer.Lemmas.V6.TooBig
import IpLayer.Lemmas.SpecFields.StepArrive

/-! # Reading an ICMPv6 message out of a datagram (`v6.message_of`)

This file: `v6_message_of_spec`, which reads the ICMPv6 message after the IPv6 headers and
checks its checksum. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

theorem v6_message_of_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let src := addr6 (source6 (wire d.val))
    let dst := addr6 (destination6 (wire d.val))
    ∃ om, v6.message_of h at_ d = ok om ∧
      match om with
      | none => ∃ e, Icmp6HasError src dst m e
      | some msg =>
        (∀ e, ¬ Icmp6HasError src dst m e) ∧
        Icmp6ChecksumVerifies src dst m ∧
        icmp6Meaning m = match msg with
          | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
          | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
          | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
              else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
          | _ => none := by
  have hsrc_bv : h.source.bv = addr6 (source6 (wire d.val)) := by
    rw [source6_eq (wire d.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = addr6 (destination6 (wire d.val)) := by
    rw [destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  obtain ⟨msl, hmsl_ok, hmsl_v, hmsl_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_, «end» := h.end } d hle hend)
  dsimp only at hmsl_v hmsl_l
  have hmsl_w : wire msl.val = slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := by
    rw [hmsl_v, ← hlim]; unfold wire slice List.slice
    rw [List.map_take, List.map_drop]
  obtain ⟨ck, hck_ok, hck_iff⟩ := ok_of_spec (IcmpChecksum.icmp6_checksum h.source h.destination msl)
  change ck.val = 0 ↔ Icmp6ChecksumVerifies h.source.bv h.destination.bv (wire msl.val) at hck_iff
  rw [hsrc_bv, hdst_bv, hmsl_w] at hck_iff
  by_cases hck0 : ck != 0#u16
  · have hck_nz : ck.val ≠ 0 := by simpa using hck0
    have hncv : ¬ Icmp6ChecksumVerifies (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
        (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) := fun hv => hck_nz (hck_iff.mpr hv)
    refine ⟨none, ?_, ?_⟩
    · unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_t hck0]))
    · by_cases h4 : (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length < 4
      · refine ⟨.truncated, ?_⟩
        unfold Icmp6HasError; split_ifs <;> omega
      · exact ⟨.badChecksum, by omega, hncv⟩
  · have hck_z : ck.val = 0 := by simpa using hck0
    have hcv := hck_iff.mp hck_z
    obtain ⟨rr, hrr_ok, hrr_spec⟩ := ok_of_spec (IcmpHeaderRfc.icmp6_header_decode msl)
    have hmsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) msl.val =
        slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := hmsl_w
    rw [hmsl_w'] at hrr_spec
    cases rr with
    | Err err =>
      refine ⟨none, ?_, ?_⟩
      · unfold v6.message_of
        exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))
      · rcases hrr_spec with ⟨_, ht⟩ | ⟨_, hc⟩
        · exact ⟨.truncated, ht _ _⟩
        · exact ⟨.undefinedCode, hc _ _⟩
    | Ok rd =>
      obtain ⟨_, hmean⟩ := hrr_spec
      have hnot_none : icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) ≠ none := by
        intro hnn
        rw [← hmsl_w] at hnn
        have hlen_lt : msl.length < (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) := by
          unfold icmp6Meaning at hnn
          by_contra hge
          rw [v6_if_f (by rw [wire_length]; exact hge)] at hnn
          split_ifs at hnn
        unfold fictionet_proto_ip.icmp.read at hrr_ok
        dsimp only at hrr_ok
        by_cases hlt2 : msl.len < 2#usize
        · rw [v6_if_t hlt2] at hrr_ok; simp at hrr_ok
        rw [v6_if_f hlt2] at hrr_ok
        have h2' : 2 ≤ msl.length := by scalar_tac
        obtain ⟨t0, c1⟩ := IcmpHeaderRfc.kc msl h2'
        rw [IcmpHeaderRfc.idx_lit msl 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
          IcmpHeaderRfc.idx_lit msl 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)] at hrr_ok
        simp only [bind_ok] at hrr_ok
        obtain ⟨rc, hrc_ok, _⟩ := ok_of_spec (IcmpHeaderRfc.code6_spec (msl.val[0]!) (msl.val[1]!))
        rw [hrc_ok, bind_ok] at hrr_ok
        cases rc with
        | Err _ => simp at hrr_ok
        | Ok _ =>
          dsimp only at hrr_ok
          obtain ⟨L, hL_ok, hL_val⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (msl.val[0]!))
          rw [hL_ok, bind_ok] at hrr_ok
          have hL_ge : (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) = L.val := by
            have ht0 : msl.val[0]!.val = byteAt (wire msl.val) 0 := t0.symm
            rw [hL_val, ht0]; unfold IcmpHeaderRfc.hlen6 icmp6IsKnown icmpType
            by_cases h1 : byteAt (wire msl.val) 0 = 1 <;>
            by_cases h2 : byteAt (wire msl.val) 0 = 2 <;>
            by_cases h3 : byteAt (wire msl.val) 0 = 3 <;>
            by_cases h4 : byteAt (wire msl.val) 0 = 4 <;>
            by_cases h128 : byteAt (wire msl.val) 0 = 128 <;>
            by_cases h129 : byteAt (wire msl.val) 0 = 129 <;>
            simp [h1, h2, h3, h4, h128, h129]
          have hltL : msl.len < L := by
            change msl.length < L.val; omega
          rw [v6_if_t hltL] at hrr_ok; simp at hrr_ok
      have hno_err := (icmp6Meaning_some_of_msg _ rd.message hmean).resolve_right hnot_none _ _ hcv
      refine ⟨some rd.message, ?_, hno_err, hcv, hmean⟩
      unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))

end IpLayerV6
