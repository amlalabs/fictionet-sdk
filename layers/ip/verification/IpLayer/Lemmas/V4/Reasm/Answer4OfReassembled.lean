import IpLayer.Lemmas.V4.Reasm.Ipv4RejoinEqReassembledEcn4
import IpLayer.Lemmas.V4.Refused
import IpLayer.Lemmas.V4.QuietStep
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.Pmtu4

/-! # The answer to a reassembled ICMPv4 message

This file: `answer4_of_reassembled_icmp`, the `Answer4` for a reassembled ICMPv4 message that is
not a Redirect, unless it is an Echo Request the host answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- `Answer4` for a reassembled ICMPv4 message that is not a Redirect, unless it is an Echo
Request the host answers. -/
theorem answer4_of_reassembled_icmp
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat) (sl : reasm.Slot)
    (unit1 : Slice U8) (h1 : fictionet_proto_ip.ipv4.Header)
    (hdst1 : h1.destination.val = v4Dst (wire unit1.val)) (ac : v4.Cast4)
    (hbc1 : ac = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧
      IsBcast4 e4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination)
    (hmc1 : ac = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) ∧
      IsGroup4 g4 h1.destination ∧ ¬ IsLocal4 e4 h1.destination ∧ ¬ IsBcast4 e4 h1.destination)
    (hac_not : ac ≠ .Not) (hac_acq : ac ≠ .Acquiring)
    (h8 : 8 ≤ (payload4 (wire unit1.val)).length) (kind code : U8)
    (hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val)
    (hbt1 : byteAt (payload4 (wire unit1.val)) 1 = code.val)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning (wire unit1.val) = some d_m)
    (hdm_pay : d_m.payload = payload4 (wire unit1.val))
    (hcond8 : ¬ ((kind = 8#u8 ∧ code = 0#u8) ∧ ac = .Ours)) (hk5 : ¬ kind = 5#u8)
    (spec_c : Option (List UInt8))
    (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire unit1.val)) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths
      (wire unit1.val) (castOf sl.cast) act [] q.paths := by
  by_cases hk8 : kind = 8#u8
  · have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
    refine ⟨.discard, ⟨fun hia => ⟨d_m, hdm, fun hnoerr => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases hc0_u : code = 0#u8
    · have hac_no : ac ≠ .Ours := fun e => hcond8 ⟨⟨hk8, hc0_u⟩, e⟩
      have hc0 : byteAt (payload4 (wire unit1.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
      have hme : icmp4Meaning d_m.payload = some (.echo 0
          (BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 4))
          (BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 6))
          ((payload4 (wire unit1.val)).drop 8)) := by
        rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
        rw [ht8, hc0]; simp [show ¬ (payload4 (wire unit1.val)).length < 8 by omega]
      have hdm_dst : d_m.header.dst = h1.destination.bv := by
        unfold ipv4Meaning at hdm; dsimp only at hdm
        split at hdm
        · split at hdm
          · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst1, Nat.mod_eq_of_lt (u32_lt h1.destination)])
          · cases hdm
        · cases hdm
      refine Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
        x := _
        dest_spec := spec_c
        meaning := hme
        spec_dest := hspec_c
        frag_reply := false
        received_at := none
        transmitted_at := none
        received_clock := 0
        transmitted_clock := 0
        allowed := ⟨hown_c, hdst_c, hme, Or.inr ⟨rfl, Or.inl ?_⟩⟩
        outcome := ⟨rfl, rfl⟩ }
      rw [hdm_dst]
      cases hcc : ac with
      | Not => exact absurd hcc hac_not
      | Ours => exact absurd hcc hac_no
      | Acquiring => exact absurd hcc hac_acq
      | Broadcast =>
        obtain ⟨_, hbi, _⟩ := hbc1.mp hcc
        rcases hbi with h1b | h2b | ⟨e, he, hp, hd⟩
        · left; unfold v4IsLimitedBroadcast; simpa using h1b
        · right; left; unfold v4IsZeroBroadcast; simpa using h2b
        · right; right; left
          show (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h1.destination.val) = true
          rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
      | Multicast =>
        obtain ⟨_, hgrp, _, _⟩ := hmc1.mp hcc
        have hmc_d : h1.destination.val / 2 ^ 28 = 14 := by
          rcases hgrp with h | hm
          · omega
          · exact (hinv.cfgOk.groups4_ok h1.destination hm).1
        right; right; right; unfold v4IsMulticast
        simp only [UScalar.bv_toNat, hmc_d]
    · exfalso; apply hnoerr .undefinedCode
      rw [hdm_pay]; unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes
      rw [ht8, hbt1]
      exact ⟨by omega, by decide, fun e => hc0_u (UScalar.eq_of_val_eq e)⟩
  · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
    · have htk : byteAt (payload4 (wire unit1.val)) 0 = 3 ∨
          byteAt (payload4 (wire unit1.val)) 0 = 11 ∨ byteAt (payload4 (wire unit1.val)) 0 = 12 := by
        rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
      exact answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire unit1.val) (castOf sl.cast)
        d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
    · have hne3v : byteAt (payload4 (wire unit1.val)) 0 ≠ 3 := fun e => hkerr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl)))
      have hne5v : byteAt (payload4 (wire unit1.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
      have hne8v : byteAt (payload4 (wire unit1.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
      have hne11v : byteAt (payload4 (wire unit1.val)) 0 ≠ 11 := fun e => hkerr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
      have hne12v : byteAt (payload4 (wire unit1.val)) 0 ≠ 12 := fun e => hkerr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
      by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast)
      · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
        · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
            fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
        · obtain ⟨_, _, hkind⟩ := hia.2.2 none
          obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire unit1.val)) h8 hkind
          rw [← hdm_pay] at hx
          cases hx_case : x with
          | echo _ _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne8v
          | destinationUnreachable _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne3v
          | timeExceeded _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne11v
          | parameterProblem _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne12v
          | redirect _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.type_eq hne5v
          | echoReply c0 id0 sq0 data0 =>
            rw [hx_case] at hx
            exact ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          | sourceQuench c0 q0 =>
            rw [hx_case] at hx
            exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          | timestamp c0 id0 sq0 o0 r0 t0 =>
            rw [hx_case] at hx
            exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          | timestampReply c0 id0 sq0 o0 r0 t0 =>
            rw [hx_case] at hx
            exact ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, rfl⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          | informationRequest c0 id0 sq0 =>
            rw [hx_case] at hx
            exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          | informationReply c0 id0 sq0 =>
            rw [hx_case] at hx
            exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, Or.inl rfl⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          | unknown t0 c0 rest0 =>
            rw [hx_case] at hx
            exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (ch := ipChoices) (now := t) {
                x := _
                dest_spec := spec_c
                meaning := hx
                spec_dest := hspec_c
                frag_reply := false
                received_at := none
                transmitted_at := none
                received_clock := 0
                transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hx, rfl⟩
                outcome := ⟨rfl, rfl⟩ }, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

end IpLayerV4
