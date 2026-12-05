import IpLayer.Lemmas.V6.Arrive.V6Deliver
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `v6_arrive_carried_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- Actual IPv6 arrival with stored fragment facts and a conditional live remainder:
- Non-ICMP transport packets NEVER bail out on `icmp.len >= icmp.count`!
- Only accepted ICMPv6 (`Accepted6 ... 58`) or malformed IPv6 (`Ipv6HasError`) can bail out when `0 < s.host.icmp.len.val` (Form 2 `controlOnly`).
- Fragments refine `Whole.Step.recv6` (early drops) or `Whole.Step.frag6` (+ optional `abandon`/`dropReasm6`/`completeReasm*`/`Held` with `V6HeldCarried`).
- Preserves `IpInv` and stored facts; the incoming live guard also preserves live admission. -/
theorem v6_arrive_carried_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
      ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
        (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live)
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) := by
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  have hquiet_done :
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q →
      v6.arrive mem s now link p = ok (.Done, s) →
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ArriveBody6 mem c e4 e6 g4 g6 s q now t link p a s'
          (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live)
          (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) := fun hstep harr =>
    ⟨.Done, s, harr, trivial, Or.inr ⟨s, q, [], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), hinv, hinv6, rfl,
      .recv6 (wire p.val) (link != .Unicast) .none, q, hstep, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, hinv6, rfl⟩⟩⟩⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err refusal =>
    have herr_c : Ipv6HasError Ipv6Walk.C (wire p.val) (Ipv6Walk.spec6 refusal) := by
      cases refusal <;> exact hdec_spec
    have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) (Ipv6Walk.spec6 refusal) :=
      (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) (Ipv6Walk.spec6 refusal)).mpr herr_c
    have hnot_acc : ∀ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos → pr = 50 ∨ pr = 51 := by
      intro pr pos hacc
      obtain ⟨⟨h40w, hv6w, hfitw⟩, _, hwf_u⟩ := hacc
      have hrest : v6EarlyHbhError Ipv6Walk.C (wire p.val) = some (Ipv6Walk.spec6 refusal) ∨
          ((wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
           (Ipv6Walk.spec6 refusal ∈ (ipv6Walk Ipv6Walk.C (wire p.val)).soft ∨
            ∃ es, (ipv6Walk Ipv6Walk.C (wire p.val)).result = .error es ∧ Ipv6Walk.spec6 refusal ∈ es)) := by
        cases refusal with
        | Truncated =>
          exfalso; unfold Ipv6HasError Ipv6Walk.spec6 at herr_c
          have hfitw' : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := hfitw
          rcases herr_c with hlt | ⟨_, _, hlt⟩ <;> omega
        | BadVersion =>
          exfalso; unfold Ipv6HasError Ipv6Walk.spec6 at herr_c; exact herr_c.2 hv6w
        | ExtOverrun _ | OptionOverrun _ | OptionUnrecognized _ _ | HopByHopMisplaced _
        | RoutingUnrecognized _ | FragmentMisaligned | FragmentTooLong _
        | FirstFragmentIncomplete | IpsecMalformed _ | JumboMalformed _ =>
          exact herr_c.2.2
      have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
          v6ValidJumboField (wire p.val) = none) := by
        intro hmj
        have hwalk_u := hwf_u
        unfold walkFrom at hwalk_u; rw [walk] at hwalk_u
        have hnh0 : byteAt (wire p.val) 6 = 0 := hmj.2.1
        have hmj_t : (true && (byteAt (wire p.val) 6 == 0) && (v6PayloadLength (wire p.val) == 0) &&
            (validJumbo6 (wire p.val)).isNone) = true := by
          simp only [hnh0, hmj.1, validJumbo6, hmj.2.2, Option.map_none, Option.isNone_none, beq_self_eq_true, Bool.and_self]
        have hne59 : ¬ (byteAt (wire p.val) 6 = 59) := by omega
        have hne0f : ¬ (byteAt (wire p.val) 6 = 0 ∧ true = false) := by intro ⟨_, h⟩; cases h
        have hne44 : ¬ (byteAt (wire p.val) 6 = 44) := by omega
        have hisext : byteAt (wire p.val) 6 = 0 ∨ byteAt (wire p.val) 6 = 60 ∨ byteAt (wire p.val) 6 = 43 := Or.inl hnh0
        have hne43 : ¬ (byteAt (wire p.val) 6 = 43) := by omega
        rw [v6_if_f hne59, v6_if_f hne0f, v6_if_f hne44, v6_if_t hisext, hmj_t] at hwalk_u
        dsimp only at hwalk_u; rw [v6_if_t rfl] at hwalk_u
        by_cases h48 : (wire p.val).length < 40 + (8 + 8 * byteAt (wire p.val) (40 + 1))
        · rw [v6_if_t h48] at hwalk_u; cases hwalk_u
        · rw [v6_if_f h48, v6_if_f hne43] at hwalk_u
          cases ho : options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val)))
              (byteAt (wire p.val) 6 == 0) (8 + 8 * byteAt (wire p.val) (40 + 1) - 2) (40 + 2)
              (40 + (8 + 8 * byteAt (wire p.val) (40 + 1))) <;>
            (rw [ho] at hwalk_u; cases hwalk_u)
      have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) h40w hfitw hno_mj
      cases hcw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error errs =>
        exact hto_wf.error errs hcw pr pos hwf_u
      | ok tl =>
        cases tl with
        | ipsec pr' at' =>
          obtain ⟨h5051, hwk⟩ := hto_wf.ipsec pr' at' hcw
          rw [hwk] at hwf_u; injection hwf_u with h1 _; rw [← h1]; exact h5051
        | noNext at' =>
          have hwk := hto_wf.no_next at' hcw; rw [hwk] at hwf_u; cases hwf_u
        | fragmentData at' =>
          obtain ⟨_, _, hwk⟩ := hto_wf.fragment at' hcw; rw [hwk] at hwf_u; cases hwf_u
        | upper pr' at' =>
          exfalso
          rcases hrest with hearly | ⟨_, hwalk_e⟩
          · unfold v6EarlyHbhError at hearly
            by_cases hc : v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
                (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41
            · rw [v6_if_t hc] at hearly
              unfold ipv6Walk at hcw; rw [v6_if_f hno_mj] at hcw
              have hnh0 : v6NextHeader (wire p.val) = nhHopByHop := hc.2.1
              have hpl0 : v6PayloadLength (wire p.val) = 0 := hc.1
              rw [hnh0, hpl0] at hcw
              unfold walkChain at hcw
              have hne59 : ¬ (nhHopByHop = nhNoNext) := by decide
              have hne0f : ¬ (nhHopByHop = nhHopByHop ∧ ¬ true = true) := by decide
              have hisext : nhHopByHop = nhHopByHop ∨ nhHopByHop = nhDestination ∨ nhHopByHop = nhRouting := Or.inl rfl
              have hne43 : ¬ (nhHopByHop = nhRouting) := by decide
              rw [v6_if_f hne59, v6_if_f hne0f, v6_if_t hisext] at hcw
              by_cases hl2 : (v6Payload (wire p.val)).length < 2
              · rw [v6_if_t hl2] at hcw; cases hcw
              · rw [v6_if_f hl2] at hcw
                by_cases hfit8 : 8 + 8 * byteAt (v6Payload (wire p.val)) 1 ≤ (v6Payload (wire p.val)).length
                · simp only [hfit8, ↓reduceDIte] at hcw; rw [v6_if_f hne43] at hcw
                  have hb41 : byteAt (v6Payload (wire p.val)) 1 = byteAt (wire p.val) 41 := by
                    unfold v6Payload slice byteAt
                    rw [List.getElem?_take_of_lt (by unfold v6Payload slice at hl2; rw [List.length_take, List.length_drop] at hl2; omega),
                        List.getElem?_drop]
                  have hsl42 : slice (v6Payload (wire p.val)) 2 (8 + 8 * byteAt (v6Payload (wire p.val)) 1 - 2) =
                      slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
                    rw [hb41]; unfold v6Payload slice
                    rw [List.drop_take, List.take_take, List.drop_drop]
                    have hle8 : 8 + 8 * byteAt (wire p.val) 41 ≤ v6PacketPayloadLength (wire p.val) := by
                      rw [hb41] at hfit8; unfold v6Payload slice at hfit8; rw [List.length_take, List.length_drop] at hfit8; omega
                    congr 1; omega
                  rw [hsl42, show decide True = true from rfl, show (40 : Nat) + 2 = 42 from rfl, hearly] at hcw; cases hcw
                · simp only [hfit8, ↓reduceDIte] at hcw; cases hcw
            · rw [v6_if_f hc] at hearly; cases hearly
          · rcases hwalk_e with hsm | ⟨es, heq, _⟩
            · unfold ipv6Walk at hsm hcw; rw [v6_if_f hno_mj] at hsm hcw
              have hsoft := walkChain_upper_soft_only Ipv6Walk.C _ _ _ _ _ _ _ _ _ _ (le_refl _) hcw _ hsm
              cases refusal <;> rcases hsoft with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Ipv6Walk.spec6] at h
            · rw [hcw] at heq; cases heq
    have hstep_quiet : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨pr, pos, ha, _, h50, h51, _⟩; rcases hnot_acc pr pos ha with rfl | rfl <;> contradiction
      · rintro ⟨pos, ha⟩; rcases hnot_acc 58 pos ha with h | h <;> omega
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have hends_eq : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
      unfold v6.ends; exact v6_step_bind hfix_ok (by cases ofix <;> rfl)
    cases ofix with
    | none =>
      exact hquiet_done hstep_quiet (by unfold v6.arrive; exact v6_step_bind hdec_ok (v6_step_bind hends_eq rfl))
    | some fixed =>
      have hfx := Ipv6FixedFields.of hfix_spec
      have h40w := hfx.len_ge_40; have hv6 := hfx.version_6; have hfsrc := hfx.source_eq
      have hfdst := hfx.destination_eq
      have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
      obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec fixed.source)
      by_cases hsok : bsok = true
      · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s q hinv fixed.destination)
        by_cases hus : b_us = true
        · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
            have h40w' : 40 ≤ (wire p.val).length := h40w
            have hfsrc' : fixed.source.val = v6Src (wire p.val) := hfsrc
            have hfdst' : fixed.destination.val = v6Dst (wire p.val) := hfdst
            rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) h40w']
            rw [source6_eq _ h40w', destination6_eq _ h40w', ← hfsrc', ← hfdst']
            exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
          have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
            rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
          have hcast32 : ∀ (u : Usize), ¬ (u > UScalar.cast .Usize core.num.U32.MAX) → (UScalar.cast .U32 u : U32).val = u.val := by
            intro u hle
            have hu : u.val ≤ U32.max := by have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < u.val := fun h => hle h; omega
            rw [UScalar.cast_val_eq]
            have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          have hpo_spec : ∃ op, v6.problem_of refusal = ok op ∧
              match op with
              | none => True
              | some prob =>
                prob.code.val ≤ 3 ∧
                (Ipv6Walk.spec6 refusal).report = .parameterProblem prob.code.val prob.pointer.val ∧
                (prob.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) := by
            cases refusal with
            | Truncated | BadVersion | ExtOverrun _ | OptionOverrun _ | IpsecMalformed _ =>
              exact ⟨none, by unfold v6.problem_of; rfl, trivial⟩
            | OptionUnrecognized pos act =>
              by_cases hlt2 : act < 2#u8
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_t hlt2], trivial⟩
              · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
                · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
                · have hge2 : 2 ≤ act.val := by scalar_tac
                  refine ⟨some { code := 2#u8, pointer := UScalar.cast .U32 pos, group := decide (act = 2#u8) }, ?_, by dsimp only; decide,
                    by simp [Ipv6Walk.spec6, Ipv6Error.report, hge2, hcast32 pos hgt], ?_⟩
                  · unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
                  · simp only [Ipv6Walk.spec6, Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
                    exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
            | HopByHopMisplaced pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 1#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
            | RoutingUnrecognized pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
            | FragmentMisaligned =>
              have hng : ¬ (4#usize > UScalar.cast .Usize core.num.U32.MAX) := by
                intro h; have : U32.max < 4 := by rw [← hmax32]; exact h
                have : (4 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
                omega
              refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 4#usize, group := false }, ?_, by decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 4#usize hng], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
            | FragmentTooLong pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
            | FirstFragmentIncomplete =>
              have hng : ¬ (0#usize > UScalar.cast .Usize core.num.U32.MAX) := by intro h; have : (0#usize : Usize).val = 0 := rfl; scalar_tac
              refine ⟨some { code := 3#u8, pointer := UScalar.cast .U32 0#usize, group := false }, ?_, by decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 0#usize hng], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
            | JumboMalformed pos =>
              by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
                unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          obtain ⟨op, hop_ok, hop_spec⟩ := hpo_spec
          cases op with
          | none =>
            exact hquiet_done hstep_quiet (by
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]; exact v6_step_bind hop_ok rfl)
          | some prob =>
            obtain ⟨hcle, hrep_eq, hgrp_iff⟩ := hop_spec
            -- From a host with room in its queue (`s.host` itself, or the settled one).
            have hpar_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (qx : Whole.State),
                IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
                hx.icmp.len.val < hx.icmp.count.val →
                s.host.now.val ≤ hx.now.val → hx.now.val ≤ t →
                ∃ h' ev q', (do
                    let (now1, h1) ← Host.tick mem hx now
                    let h2 ← v6.parameter mem h1 now1 link p prob
                    ok (fictionet_core.layer.Arrival.Done, ({ host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb))) =
                    (ok (fictionet_core.layer.Arrival.Done, { s with host := h' }) : Result (fictionet_core.layer.Arrival
                      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
                        (fictionet_interface_datagrams.Errored (Slice U8)))
                      fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb)) ∧
                  Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qx ev q' ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [.input (.ipv6 (wire p.val) (link != .Unicast))] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t ∧ h'.now.val = t ∧
                  IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
                  q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
              intro hx qx hinvx hroomx hge hle
              let eff : U64 := if now > hx.now then now else hx.now
              have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := by
                unfold Host.tick; rw [call_time_eq, bind_ok, callNow_of_lt (by omega)]; dsimp only [eff]; split_ifs <;> rfl
              have heff_val : eff.val = t := by
                have hle' : hx.now.val ≤ max now.val s.host.now.val := ht ▸ hle
                rw [ht]; dsimp only [eff]; split_ifs with hg
                · have : hx.now.val < now.val := hg; omega
                · have : ¬ (hx.now.val < now.val) := hg; omega
              have heff_ge : hx.now.val ≤ eff.val := by
                dsimp only [eff]; split_ifs with hg
                · have : hx.now.val < now.val := hg; omega
                · exact le_refl _
              have hinv_eff := ipInv_with_now hinvx eff heff_ge (by rw [heff_val]; exact ht_lt)
              obtain ⟨h', hpar_ok, hcore', hpar_res⟩ :=
                v6_parameter_spec mem c e4 e6 g4 g6 { s with host := { hx with now := eff } } qx eff link p prob
                  (Ipv6Walk.spec6 refusal) hinv_eff rfl h40p hv6 haddr herr_host hcle hrep_eq hgrp_iff
              rcases hpar_res with ⟨owe, q', hstep_p, hinv'⟩ | ⟨_, hlen_eq⟩
              · have hnow' : h'.now.val = t := by rw [hcore'.now_eq]; exact heff_val
                have hq_fields : q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
                  obtain ⟨_, hq'⟩ := hstep_p; rw [hq']; exact ⟨rfl, rfl⟩
                refine ⟨h', _, q', v6_step_bind htick (v6_step_bind hpar_ok rfl), hstep_p,
                  rfl, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val], hnow', hinv', hq_fields.1, hq_fields.2⟩
              · exfalso; change hx.icmp.len.val = hx.icmp.count.val at hlen_eq; omega
            have harr_pre : ∀ (k : Result (fictionet_core.layer.Arrival
                  (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
                    (fictionet_interface_datagrams.Errored (Slice U8)))
                  fictionet_interface_packets.Taken × Ip M A4 A6 R4 R6 Sl Re Ms Mb)),
                (if s.host.icmp.len >= s.host.icmp.count then do
                   let h ← Host.settle_owed mem s.host now
                   if h.icmp.len >= h.icmp.count then ok (fictionet_core.layer.Arrival.Done, { host := h, reasm := s.reasm })
                   else do
                     let (now1, h1) ← Host.tick mem h now
                     let h2 ← v6.parameter mem h1 now1 link p prob
                     ok (fictionet_core.layer.Arrival.Done, { host := h2, reasm := s.reasm })
                 else do
                   let (now1, h1) ← Host.tick mem s.host now
                   let h2 ← v6.parameter mem h1 now1 link p prob
                   ok (fictionet_core.layer.Arrival.Done, ({ host := h2, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb))) = k →
                v6.arrive mem s now link p = k := by
              intro k hk
              rw [← hk]
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
              refine v6_step_bind hop_ok ?_; rfl
            by_cases hfull : s.host.icmp.len >= s.host.icmp.count
            · obtain ⟨settled⟩ :=
                IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
              have hsettle := settled.run; have hft := settled.fitted
              have hnnil := settled.none_dropped; have hncons := settled.now_eq
              have hinv0 := settled.inv
              have hcnt_eq : settled.ring.count = s.host.icmp.count := hft.count
              by_cases hfull1 : settled.ring.len >= settled.ring.count
              · -- Nothing was dropped: the queue is still full, and its head fits.
                have hds : settled.drops = [] := by
                  have h1 := hft.len
                  have h2 : settled.ring.count.val ≤ settled.ring.len.val := hfull1
                  have h3 : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.len_le
                  rw [hcnt_eq] at h2
                  cases dropped : settled.drops with
                  | nil => rfl
                  | cons _ _ => simp only [dropped, List.length_cons] at h1; omega
                have hi' : settled.ring = s.host.icmp := hft.same hds
                have hn' : settled.clock = s.host.now := hnnil hds
                have harr_bail0 : v6.arrive mem s now link p =
                    ok (.Done, { s with host := { s.host with icmp := settled.ring, now := settled.clock } }) := by
                  apply harr_pre
                  simp only [hfull, ↓reduceIte, hsettle, bind_ok]
                  show (if settled.ring.len >= settled.ring.count then _ else _) = _
                  simp only [hfull1, ↓reduceIte]
                have harr_bail : v6.arrive mem s now link p = ok (.Done, s) := by
                  rw [harr_bail0, hi', hn']
                refine ⟨.Done, s, harr_bail, trivial, Or.inl ⟨rfl, rfl, ?_, Or.inr ⟨Ipv6Walk.spec6 refusal, herr_host⟩⟩⟩
                rw [← hft.rest]; intro hnil
                have h1 := hinv0.owed.frames_len
                rw [hnil, hi'] at h1
                have h2 : s.host.icmp.count.val ≤ s.host.icmp.len.val := hfull
                simp only [List.length_nil] at h1
                have := hinv.owed.count_pos
                omega
              · have hroom1 : settled.ring.len.val < settled.ring.count.val := by
                  have : ¬ (settled.ring.count.val ≤ settled.ring.len.val) := fun hc => hfull1 hc; omega
                have hn_ge : s.host.now.val ≤ settled.clock.val := by
                  by_cases hd : settled.drops = []
                  · rw [hnnil hd]
                  · rw [hncons hd]; exact Nat.le_max_right _ _
                have hn_le : settled.clock.val ≤ t := by
                  calc
                    settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
                      by_cases hd : settled.drops = []
                      · rw [hnnil hd]; exact Nat.le_max_right _ _
                      · exact (hncons hd).le
                    _ = t := htc.symm
                have hq0 := hft.stateEq
                obtain ⟨h', ev, q', hk, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', hqs'⟩ :=
                  hpar_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 hroom1 hn_ge hn_le
                have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                  apply harr_pre
                  simp only [hfull, ↓reduceIte, hsettle, bind_ok]
                  show (if settled.ring.len >= settled.ring.count then _ else _) = _
                  simp only [hfull1, ↓reduceIte]
                  exact hk
                exact ⟨.Done, { s with host := h' }, harr_par, trivial,
                  Or.inr ⟨{ s with host := { s.host with icmp := settled.ring, now := settled.clock } }, settled.state, settled.drops.map (Whole.Ev.outTooBig t),
                    Or.inr ⟨settled.drops,
                        { pre_eq := rfl, runs := hft.runs, state_eq := hq0, inv := hinv0,
                          host_only := ⟨_, rfl⟩, limit_last := rfl,
                          none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                          now_eq := fun hd => (hncons hd).trans htc.symm }⟩,
                    hinv0, by rw [hq0]; exact hinv6, by rw [hq0], ev, q', hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
                    Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr', hq0]; exact hinv6, by rw [hqs', hq0]⟩⟩⟩⟩
            · have hroom : s.host.icmp.len.val < s.host.icmp.count.val := by
                have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := fun hc => hfull hc; omega
              obtain ⟨h', ev, q', hk, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', hqs'⟩ :=
                hpar_from s.host q hinv hroom (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _)
              have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                apply harr_pre
                simp only [hfull, ↓reduceIte]
                exact hk
              exact ⟨.Done, { s with host := h' }, harr_par, trivial,
                Or.inr ⟨s, q, [], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), hinv, hinv6, rfl, ev, q', hstep_p, hbel, habv, hdwn,
                  Or.inr ⟨htm, hnow'⟩,
                  Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6, hqs'⟩⟩⟩⟩
        · exact hquiet_done hstep_quiet (by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
      · exact hquiet_done hstep_quiet (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
    have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := by
      unfold ipv6Meaning at hmean
      by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
      rw [v6_if_f hneg] at hmean; cases hmean
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
    have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := hcond.2.1
    have hlim_eq : h.end.val = limit6 (wire p.val) := hend_eq
    have hend_le : h.end.val ≤ p.length := by rw [hlim_eq]; simpa [wire_length] using hfitp
    have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        v6ValidJumboField (wire p.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean
      rw [v6_if_t hcond', v6_if_t hmj'] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
      · rw [v6_if_t h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
      · rw [v6_if_f h48] at hmean; cases hmean
    have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
        .ok (match h.tail with
             | .Upper pr a => .upper pr.val a.val
             | .Ipsec pr a => .ipsec pr.val a.val
             | .NoNext a => .noNext a.val
             | .Fragment a => .fragmentData (a.val + 8)) := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      rw [v6_if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t0 =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean
        have ht0 : m.tail = t0 := by rw [← hmean]
        rw [← ht0, hmtail]; rfl
    have hends_ok : v6.ends (.Ok h) p = ok (some (h.source, h.destination)) := rfl
    obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec h.source)
    by_cases hsok : bsok = true
    · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 g4 g6 s q hinv h.destination)
      by_cases hus : b_us = true
      · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          have h40w' : 40 ≤ (wire p.val).length := hcond.1
          have hsrc' : h.source.val = v6Src (wire p.val) := hsrc_eq
          have hdst' : h.destination.val = v6Dst (wire p.val) := hdst_eq
          rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) h40w']
          rw [source6_eq _ h40w', destination6_eq _ h40w', ← hsrc', ← hdst']
          exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
        cases htl : h.tail with
        | Fragment at_f =>
          obtain ⟨a, s', hgc⟩ :=
            v6_gather_carried_spec mem c e4 e6 g4 g6 s q hinv live hinv6 hunf now t ht ht_lt link p h at_f hdec_ok htl h40p hcond.2.2 haddr
              hsrc_eq hdst_eq
          obtain ⟨s1, q0, pre, harr⟩ := hgc.arrival
          have hpre := harr.pre_ok; have hinv1 := harr.inv; have hinv6_1 := harr.table
          have hs4x := harr.sent4_eq; have hbody := harr.body
          have harr_ok : v6.arrive mem s now link p = ok (a, s') := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact hgc.gather_ok
          rcases hbody with ⟨rfl, hs_eq, hst⟩ | hdone | hheld
          · subst hs_eq
            exact ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s', q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .recv6 (wire p.val) (link != .Unicast) .none, q0, hst,
                rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv1, hinv6_1, hs4x⟩⟩⟩⟩
          · obtain rfl := hdone.done
            have hnow' := hdone.clock
            obtain ⟨q1, hst1, hrest⟩ := hdone.next
            refine ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .frag6 t (wire p.val) (link != .Unicast) at_f.val h.field.val,
                q1, hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
            rcases hrest with ⟨hi, hi6, hs4''⟩ | ⟨ev2, q2, hsilent⟩
            · exact Or.inl ⟨hi, hi6, hs4''.trans hs4x⟩
            · exact Or.inr ⟨ev2, q2, hnow', hsilent.step, hsilent.below, hsilent.above, hsilent.up, hsilent.down,
                hsilent.time, hsilent.inv, hsilent.table, hsilent.sent4_eq.trans hs4x⟩
          · obtain rfl := hheld.held
            have hnow' := hheld.clock
            obtain ⟨q1, hst1, hhd_d, hs4'⟩ := hheld.next
            exact ⟨.Held, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl hpre, hinv1, hinv6_1, hs4x, .frag6 t (wire p.val) (link != .Unicast) at_f.val h.field.val,
                q1, hst1, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩,
                Or.inr (Or.inr ⟨rfl, hnow', rfl, hhd_d, hs4'.trans hs4x⟩)⟩⟩
        | Upper _ _ | Ipsec _ _ | NoNext _ =>
          obtain ⟨a, h', hdel⟩ :=
            v6_deliver_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos now t htc link p h hdec_ok h40p hcond.2.2
              hend_le hlim_eq hsrc_eq hdst_eq hno_mj hcw_ok haddr
          have hdel_ok := hdel.deliver_ok
          have ha_ok := hdel.not_held
          have hres := hdel.outcome
          have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact v6_step_bind hdel_ok rfl
          rcases hres with ⟨rfl, rfl, hrest, hacc58⟩ |
              ⟨ds, q0, hruns0, hq0, hnow0, ⟨h1, hinv1, hlim1, hnil1, hcons1⟩, ev, q', hst, hbel, habv, hdwn, htm, hup, hinv', hqr', hs4', _⟩
          · exact ⟨.Done, s, harr_ok, trivial, Or.inl ⟨rfl, rfl, hrest, Or.inl hacc58⟩⟩
          · refine ⟨a, { s with host := h' }, harr_ok, by cases a <;> simp at ha_ok ⊢,
              Or.inr ⟨{ s with host := h1 }, q0, ds.map (Whole.Ev.outTooBig t),
                Or.inr ⟨ds,
                    { pre_eq := rfl, runs := hruns0, state_eq := hq0, inv := hinv1,
                      host_only := ⟨h1, rfl⟩, limit_last := hlim1,
                      none_dropped := (fun hd => by rw [hnil1 hd]), now_eq := hcons1 }⟩,
                hinv1, by rw [hq0]; exact hinv6, by rw [hq0], ev, q', hst, hbel, habv, hdwn, ?_, ?_⟩⟩
            · rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
              · refine Or.inl ⟨htn, ?_⟩
                by_cases hd : ds = []
                · show h'.now = h1.now; rw [hnw, hnil1 hd]
                · exact UScalar.eq_of_val_eq ((hnow0 hd).trans (hcons1 hd).symm)
              · exact Or.inr ⟨hts, hnw⟩
            cases a with
            | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6, hs4'⟩⟩
            | Up u =>
              obtain ⟨u', hup_eq, hru, htr⟩ := hup
              exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', by rw [hqr']; exact hinv6, hs4'⟩)
            | Held | Refused _ => exact False.elim ha_ok
      · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hcond.1] at ha
          have hdst' : h.destination.val = v6Dst (wire p.val) := hdst_eq
          rw [destination6_eq _ hcond.1, ← hdst'] at ha
          have := ha.2; rw [← hus_val, Bool.eq_false_iff.mpr hus] at this; cases this
        have hstep_na : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
          ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hna ha.2.1, fun ⟨_, ha⟩ => hna ha.2.1⟩, rfl⟩
        exact hquiet_done hstep_na (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
          refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
    · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
        intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hcond.1] at ha
        have hsrc' : h.source.val = v6Src (wire p.val) := hsrc_eq
        rw [source6_eq _ hcond.1, ← hsrc'] at ha
        exact hsok (hsrc_ok_iff.mpr ha.1)
      have hstep_na : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (link != .Unicast) .none) q :=
        ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hna ha.2.1, fun ⟨_, ha⟩ => hna ha.2.1⟩, rfl⟩
      exact hquiet_done hstep_na (by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])

#print axioms v6_arrive_carried_spec

end IpLayerV6
