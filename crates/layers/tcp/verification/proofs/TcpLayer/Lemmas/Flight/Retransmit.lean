import TcpLayer.Lemmas.Flight.Replace
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.Lemmas.Flight.Cut
import TcpLayer.CoreProofs.SentFlight
import TcpLayer.Effect.Flight.ReplacePacket
import TcpLayer.Effect.Flight.Repaired
import TcpLayer.Effect.Flight.Retransmitted
import Library
import TcpLayer.Effect.Flight.PacketRunEmpty

/-! # `Flight::retransmitted` keeps the table well formed

Totality and `FlightWf` across a timer resend, read through
`TcpLayer.Effect.Flight.Retransmitted`, and where the groups and the pending
mark of the new table come from (`RetransmittedCut`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- The pending mark after a resend of `[start, finish)`: cleared, or kept
when the range does not cover it. -/
theorem retransPendingEnd_mark (pending start finish : U64) :
    retransPendingEnd pending start finish = 0#u64 ∨
      (retransPendingEnd pending start finish = pending ∧
        ¬ (start.val < pending.val ∧ pending.val ≤ finish.val)) := by
  by_cases covered : start.val < pending.val ∧ pending.val ≤ finish.val
  · left
    have marked : pending ≠ 0#u64 := by
      intro none
      rw [none] at covered
      have zero : (0#u64).val = 0 := rfl
      omega
    have low : start < pending := covered.1
    have high : finish ≥ pending := covered.2
    simp [retransPendingEnd, marked, low, high]
  · right
    refine ⟨?_, covered⟩
    unfold retransPendingEnd
    split
    · rename_i condition
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at condition
      exact (covered ⟨condition.1.2, condition.2⟩).elim
    · rfl

theorem flight_retransmitted_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (start end_ una_ : U64)
    (hspan : end_.val - start.val ≤ 1073741826)
    (hend_max : end_.val ≤ maxBound) (hend_text : end_.val ≤ textBound)
    (hiss : iss < start.val) :
    ∃ f' : flight.Flight E,
      flight.Flight.retransmitted eR eM f start end_ una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      (start.val < end_.val → RetransmittedCut lw f f' start.val end_.val) := by
  have h1u : (1#usize).val = 1 := rfl
  have h1u64 : (1#u64).val = 1 := rfl
  by_cases hle : end_ ≤ start
  · exact ⟨f, (flight_retransmitted_effect eR eM f start end_ una_ f).mpr (.empty hle), hwf,
      fun positive => (Nat.not_lt_of_le hle positive).elim⟩
  · have hst_lt : start.val < end_.val := by change ¬ end_.val ≤ start.val at hle; omega
    obtain ⟨f1, hcap_step, hwf1, hlen1, _, _, _, _, hre1, hpend1, hgrp1, hf1_cap⟩ :=
      flight_ensure_capacity_total hwf
    by_cases hcz : f1.capacity = 0#usize
    · let f2 : flight.Flight E := { f1 with len := 0#usize, tail := { f1.tail with packet_len := 0#u64 } }
      let f3 := flightCancelled f2
      have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
        hwf1.of_clear_groups
      exact ⟨f3, (flight_retransmitted_effect eR eM f start end_ una_ f3).mpr
        (.zero_cap hle hcap_step hcz (flight_clear_groups_eq f1) (flight_cancel_retry_eq f2)),
        hwf2.of_cancel_retry,
        fun _ => ⟨fun i present => (Nat.not_lt_zero i present).elim,
          fun _ member => by simp [flightGroups, f3, f2] at member, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · have hf1_cap_pos : 0 < f1.capacity.val := by
        by_contra hc; exact hcz (UScalar.eq_of_val_eq (by change f1.capacity.val = 0; omega))
      obtain ⟨f2, hdisc, hwf2, hf2_cap_eq, hf2_ar_eq, _, hre2, hpend2, hlen2, hgrp2⟩ :=
        flight_discard_acked_groups_total hwf1 una_
      have hcap2 : ∀ a, f2.arena = some a → f2.capacity.val = (lw.view a).length / 2 := by
        intro a ha
        rw [hf2_cap_eq]
        exact hf1_cap a (by rw [← hf2_ar_eq]; exact ha)
      obtain ⟨first, hfirst, hfirst_le, hfirst_lo, hfirst_hi⟩ :=
        flight_first_after_total hwf2 start
      obtain ⟨end1, hend1, hend1v⟩ := Library.sub_ok end_ 1#u64 (by omega)
      obtain ⟨last, hlast, hlast_le, hlast_lo, hlast_hi⟩ :=
        flight_first_after_total hwf2 end1
      have hfirst_le_last : first.val ≤ last.val := by
        by_contra hgt
        have hlt : last.val < first.val := by omega
        have h1 := hfirst_lo last.val hlt
        have h2 := hlast_hi last.val (le_refl _) (by omega)
        omega
      obtain ⟨sent, hsent, hsent_at, hsent_pos⟩ := packet_run_single_total start end_ (by omega)
        hspan hend_max hend_text
      have hpref_ex : ∃ pref pref_tail : flight.PacketRun,
          RetransPrefix eR eM f2 first start (pref, pref_tail) ∧
          (pref.start.val < pref.end.val →
            PacketGroupWf (pref.start.val, pref.end.val, pref.packet_len.val) maxBound textBound ∧
            pref.end.val ≤ start.val ∧
            (∀ i, i < first.val → (flightGroupAt lw f2 i).2.1 ≤ pref.start.val) ∧
            (pref_tail.start.val < pref_tail.end.val → pref.end.val ≤ pref_tail.start.val)) ∧
          (pref_tail.start.val < pref_tail.end.val →
            PacketGroupWf (pref_tail.start.val, pref_tail.end.val, pref_tail.packet_len.val) maxBound textBound ∧
            pref_tail.end.val = start.val ∧
            (∀ i, i < first.val → (flightGroupAt lw f2 i).2.1 ≤ pref_tail.start.val)) ∧
          (pref.start.val < pref.end.val → PartOrigin lw f2 start.val end_.val
            pref.start.val pref.end.val pref.packet_len.val) ∧
          (pref_tail.start.val < pref_tail.end.val → PartOrigin lw f2 start.val end_.val
            pref_tail.start.val pref_tail.end.val pref_tail.packet_len.val) ∧
          OncePart lw f2 start.val end_.val pref ∧ OncePart lw f2 start.val end_.val pref_tail := by
        have none : OncePart lw f2 start.val end_.val flight.PacketRun.EMPTY :=
          .of_resent (by rw [flight.PacketRun.EMPTY_eq])
        by_cases hlt : first < f2.len
        · have hltv : first.val < f2.len.val := hlt
          have hgrp := flight_group_ok hwf2.cap first hltv
          have here : flightRunAt lw f2 first.val ∈ flightGroups lw f2 :=
            mem_flightGroups.mpr ⟨first.val, hltv, rfl⟩
          set grp := flightRunAt lw f2 first.val
          have hgv : (grp.start.val, grp.end.val, grp.packet_len.val) =
              flightGroupAt lw f2 first.val := rfl
          have hgw := hwf2.groups_wf first.val hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, hge_max, hge_text⟩ := hgw
          by_cases hgs : grp.start < start
          · have hgsv : grp.start.val < start.val := hgs
            have hst_lt_ge : start.val < grp.end.val := by
              have h := hfirst_hi first.val (le_refl _) hltv; rw [← hgv] at h; exact h
            obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_le, hpkt_len, hpkt_divl, hpkt_divr, hpkt_cov⟩ :=
              packet_run_packet_total grp start hplen_pos hplen_le hgs_lt hdiv_len (by omega) hst_lt_ge
            obtain ⟨hpkt_st_le, hpkt_end_gt⟩ := hpkt_cov (by omega)
            obtain ⟨pt, hpt, hpt_at, hpt_pos⟩ := packet_run_single_total (maxBound := maxBound)
              (textBound := textBound) pkt.start start hpkt_st_le (by omega) (by omega) (by omega)
            refine ⟨{ grp with «end» := pkt.start }, pt, .split hlt hgrp hgs hpkt hpt, ?_, ?_,
              fun _ => PartOrigin.head hltv hgv hpkt_lt hpkt_le hpkt_len hpkt_divr hpkt_st_le,
              ?_, fun _ => ⟨grp, here, rfl, rfl, Nat.le_refl _, hpkt_lt.le.trans hpkt_le,
                by rw [Nat.sub_self]; exact Nat.dvd_zero _, Or.inl hpkt_st_le⟩, .of_resent hpt_at⟩
            · intro hne
              refine ⟨by dsimp only [PacketGroupWf]; exact ⟨hplen_pos, hplen_le, hne, hpkt_divl, by omega, by omega⟩,
                hpkt_st_le, ?_, ?_⟩
              · intro i hi
                have hs := hwf2.groups_sorted i first.val hi hltv; rw [← hgv] at hs; exact hs
              · intro hptne; rw [(hpt_pos hptne).1]
            · intro hptne
              obtain ⟨hpt_s, hpt_e, hpt_wf⟩ := hpt_pos hptne
              refine ⟨hpt_wf, by rw [hpt_e], fun i hi => ?_⟩
              have hs := hwf2.groups_sorted i first.val hi hltv; rw [← hgv] at hs; dsimp only at hs
              rw [hpt_s]; omega
            · intro hptne
              obtain ⟨hpt_s, hpt_e, hpt_wf⟩ := hpt_pos hptne
              have ptLen : pt.packet_len.val ≤ pt.end.val - pt.start.val := by
                obtain ⟨_, _, _, divisor, _, _⟩ := hpt_wf
                exact Nat.le_of_dvd (by omega) divisor
              rw [hpt_s, hpt_e] at ptLen
              rw [hpt_s, hpt_e]
              exact PartOrigin.front hltv hgv hpkt_ge hpkt_le hpkt_len hpkt_divr (Nat.le_refl _)
                hpkt_end_gt ptLen
          · exact ⟨flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .no_split hlt hgrp hgs,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h, none, none⟩
        · exact ⟨flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .past_end hlt,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h, none, none⟩
      obtain ⟨pref, pref_tail, hPref, hpref_p, hpt_p, hpref_o, hpt_o, hpref_once, hpt_once⟩ :=
        hpref_ex
      have hsuff_ex : ∃ (after_ : Usize) (suff suff_head : flight.PacketRun),
          RetransSuffix eR eM f2 last end_ end1 (after_, suff, suff_head) ∧
          first.val ≤ after_.val ∧ after_.val ≤ f2.len.val ∧
          (∀ j, after_.val ≤ j → j < f2.len.val → end_.val ≤ (flightGroupAt lw f2 j).1) ∧
          (suff_head.start.val < suff_head.end.val →
            PacketGroupWf (suff_head.start.val, suff_head.end.val, suff_head.packet_len.val) maxBound textBound ∧
            suff_head.start.val = end_.val ∧
            (∀ j, after_.val ≤ j → j < f2.len.val → suff_head.end.val ≤ (flightGroupAt lw f2 j).1) ∧
            (suff.start.val < suff.end.val → suff_head.end.val ≤ suff.start.val)) ∧
          (suff.start.val < suff.end.val →
            PacketGroupWf (suff.start.val, suff.end.val, suff.packet_len.val) maxBound textBound ∧
            end_.val ≤ suff.start.val ∧
            (∀ j, after_.val ≤ j → j < f2.len.val → suff.end.val ≤ (flightGroupAt lw f2 j).1)) ∧
          (suff_head.start.val < suff_head.end.val → PartOrigin lw f2 start.val end_.val
            suff_head.start.val suff_head.end.val suff_head.packet_len.val) ∧
          (suff.start.val < suff.end.val → PartOrigin lw f2 start.val end_.val
            suff.start.val suff.end.val suff.packet_len.val) ∧
          OncePart lw f2 start.val end_.val suff_head ∧ OncePart lw f2 start.val end_.val suff := by
        have none : OncePart lw f2 start.val end_.val flight.PacketRun.EMPTY :=
          .of_resent (by rw [flight.PacketRun.EMPTY_eq])
        by_cases hlt : last < f2.len
        · have hltv : last.val < f2.len.val := hlt
          have hgrp := flight_group_ok hwf2.cap last hltv
          have here : flightRunAt lw f2 last.val ∈ flightGroups lw f2 :=
            mem_flightGroups.mpr ⟨last.val, hltv, rfl⟩
          set grp := flightRunAt lw f2 last.val
          have hgv : (grp.start.val, grp.end.val, grp.packet_len.val) =
              flightGroupAt lw f2 last.val := rfl
          have hgw := hwf2.groups_wf last.val hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, hge_max, hge_text⟩ := hgw
          by_cases hge : grp.start < end_
          · have hgev : grp.start.val < end_.val := hge
            have he1_lt_ge : end1.val < grp.end.val := by
              have h := hlast_hi last.val (le_refl _) hltv; rw [← hgv] at h; exact h
            obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_le, hpkt_len, hpkt_divl, hpkt_divr, hpkt_cov⟩ :=
              packet_run_packet_total grp end1 hplen_pos hplen_le hgs_lt hdiv_len (by omega) he1_lt_ge
            obtain ⟨hpkt_st_le, hpkt_end_gt⟩ := hpkt_cov (by omega)
            obtain ⟨sh, hsh, hsh_at, hsh_pos⟩ := packet_run_single_total (maxBound := maxBound)
              (textBound := textBound) end_ pkt.end (by omega) (by omega) (by omega) (by omega)
            have hf2_u := usize_le_max f2.len
            obtain ⟨after_, hafter, hafterv⟩ := Library.usize_add_ok last 1#usize (by omega)
            refine ⟨after_, { grp with start := pkt.end }, sh, .split hlt hgrp hge hpkt hsh hafter,
              by omega, by omega, ?_, ?_, ?_, ?_,
              fun _ => PartOrigin.tail hltv hgv (show grp.start.val ≤ pkt.end.val by omega)
                (show end_.val ≤ pkt.end.val by omega),
              .of_resent hsh_at, fun _ => ⟨grp, here, rfl, rfl,
                (show grp.start.val ≤ pkt.end.val by omega), Nat.le_refl _, ?_,
                Or.inr (show end_.val ≤ pkt.end.val by omega)⟩⟩
            · intro j hj hjlt
              have hs := hwf2.groups_sorted last.val j (by omega) hjlt; rw [← hgv] at hs; dsimp only at hs; omega
            · intro hshne
              obtain ⟨hsh_s, hsh_e, hsh_wf⟩ := hsh_pos hshne
              refine ⟨hsh_wf, by rw [hsh_s], fun j hj hjlt => ?_, fun _ => by rw [hsh_e]⟩
              have hs := hwf2.groups_sorted last.val j (by omega) hjlt; rw [← hgv] at hs; dsimp only at hs
              rw [hsh_e]; omega
            · intro hsne
              refine ⟨by dsimp only [PacketGroupWf]; exact ⟨hplen_pos, hplen_le, hsne, hpkt_divr, hge_max, hge_text⟩,
                by dsimp only; omega, fun j hj hjlt => ?_⟩
              have hs := hwf2.groups_sorted last.val j (by omega) hjlt; rw [← hgv] at hs; exact hs
            · intro hshne
              obtain ⟨hsh_s, hsh_e, hsh_wf⟩ := hsh_pos hshne
              have shLen : sh.packet_len.val ≤ sh.end.val - sh.start.val := by
                obtain ⟨_, _, _, divisor, _, _⟩ := hsh_wf
                exact Nat.le_of_dvd (by omega) divisor
              rw [hsh_s, hsh_e] at shLen
              rw [hsh_s, hsh_e]
              exact PartOrigin.rest hltv hgv hpkt_ge hpkt_le hpkt_len hpkt_divr (by omega)
                (Nat.le_refl _) shLen
            · show grp.packet_len.val ∣ pkt.end.val - grp.start.val
              rw [show pkt.end.val - grp.start.val = (pkt.start.val - grp.start.val) +
                (pkt.end.val - pkt.start.val) by omega, hpkt_len]
              exact Nat.dvd_add hpkt_divl (Nat.dvd_refl _)
          · have hge' : end_.val ≤ grp.start.val := by change ¬ grp.start.val < end_.val at hge; omega
            refine ⟨last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .no_split hlt hgrp hge,
              hfirst_le_last, hlast_le, fun j hj hjlt => ?_,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
              fun h => by simp [flight.PacketRun.EMPTY_eq] at h, none, none⟩
            by_cases hjl : j = last.val
            · subst hjl; rw [← hgv]; exact hge'
            · have hs := hwf2.groups_sorted last.val j (by omega) hjlt; rw [← hgv] at hs; dsimp only at hs; omega
        · have hlast_eq : last.val = f2.len.val := by
            change ¬ last.val < f2.len.val at hlt; omega
          exact ⟨last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .past_end hlt,
            hfirst_le_last, hlast_le, fun _ hj hjlt => by omega,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h,
            fun h => by simp [flight.PacketRun.EMPTY_eq] at h, none, none⟩
      obtain ⟨after_, suff, suff_head, hSuff, hfa, haf, hright_end, hsh_p, hsuff_p, hsh_o, hsuff_o,
        hsh_once, hsuff_once⟩ :=
        hsuff_ex
      let parts : Slice flight.PacketRun :=
        Array.to_slice (Array.make 5#usize [pref, pref_tail, sent, suff_head, suff])
      have hparts_val : parts.val = [pref, pref_tail, sent, suff_head, suff] := rfl
      have hmem_case : ∀ p ∈ nonEmptyParts parts.val,
          (p = pref ∧ pref.start.val < pref.end.val) ∨
          (p = pref_tail ∧ pref_tail.start.val < pref_tail.end.val) ∨
          (p = sent ∧ sent.start.val < sent.end.val) ∨
          (p = suff_head ∧ suff_head.start.val < suff_head.end.val) ∨
          (p = suff ∧ suff.start.val < suff.end.val) := by
        intro p hp
        simp only [nonEmptyParts, hparts_val, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq] at hp
        rcases hp with ⟨rfl | rfl | rfl | rfl | rfl, hlt⟩
        · exact Or.inl ⟨rfl, hlt⟩
        · exact Or.inr (Or.inl ⟨rfl, hlt⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hlt⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlt⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hlt⟩)))
      have hpwf_all : ∀ p ∈ nonEmptyParts parts.val,
          PacketGroupWf (p.start.val, p.end.val, p.packet_len.val) maxBound textBound := by
        intro p hp
        rcases hmem_case p hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact (hpref_p h).1
        · exact (hpt_p h).1
        · obtain ⟨_, _, wellFormed⟩ := hsent_pos h
          exact wellFormed
        · exact (hsh_p h).1
        · exact (hsuff_p h).1
      have hpw_sorted : (nonEmptyParts parts.val).Pairwise (fun a b => a.end.val ≤ b.start.val) := by
        rw [hparts_val]
        refine pairwise_nonEmptyParts ?_
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
          false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy prefixNonempty laterNonempty
          obtain ⟨_, prefixBound, _, prefixBeforeTail⟩ := hpref_p prefixNonempty
          rcases hy with rfl | rfl | rfl | rfl
          · exact prefixBeforeTail laterNonempty
          · obtain ⟨sentStart, _, _⟩ := hsent_pos laterNonempty
            rwa [sentStart]
          · obtain ⟨_, suffixHeadStart, _, _⟩ := hsh_p laterNonempty
            omega
          · obtain ⟨_, suffixStart, _⟩ := hsuff_p laterNonempty
            omega
        · intro y hy tailNonempty laterNonempty
          obtain ⟨_, tailEnd, _⟩ := hpt_p tailNonempty
          rcases hy with rfl | rfl | rfl
          · obtain ⟨sentStart, _, _⟩ := hsent_pos laterNonempty
            rw [sentStart]
            omega
          · obtain ⟨_, suffixHeadStart, _, _⟩ := hsh_p laterNonempty
            omega
          · obtain ⟨_, suffixStart, _⟩ := hsuff_p laterNonempty
            omega
        · intro y hy sentNonempty laterNonempty
          obtain ⟨_, sentEnd, _⟩ := hsent_pos sentNonempty
          rcases hy with rfl | rfl
          · obtain ⟨_, suffixHeadStart, _, _⟩ := hsh_p laterNonempty
            rw [sentEnd]
            omega
          · obtain ⟨_, suffixStart, _⟩ := hsuff_p laterNonempty
            rwa [sentEnd]
        · rintro y rfl headNonempty suffixNonempty
          obtain ⟨_, _, _, headBeforeSuffix⟩ := hsh_p headNonempty
          exact headBeforeSuffix suffixNonempty
      have hleft : ∀ i p, i < first.val → p ∈ nonEmptyParts parts.val →
          (flightGroupAt lw f2 i).2.1 ≤ p.start.val := by
        intro i p hi hp
        have hlo := hfirst_lo i hi
        rcases hmem_case p hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact (hpref_p h).2.2.1 i hi
        · exact (hpt_p h).2.2 i hi
        · rw [(hsent_pos h).1]; exact hlo
        · have := (hsh_p h).2.1; omega
        · have := (hsuff_p h).2.1; omega
      have hright : ∀ j p, after_.val ≤ j → j < f2.len.val → p ∈ nonEmptyParts parts.val →
          p.end.val ≤ (flightGroupAt lw f2 j).1 := by
        intro j p hj hjlt hp
        have hre := hright_end j hj hjlt
        rcases hmem_case p hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · have := (hpref_p h).2.1; omega
        · have := (hpt_p h).2.1; omega
        · rw [(hsent_pos h).2.1]; exact hre
        · exact (hsh_p h).2.2.1 j hj hjlt
        · exact (hsuff_p h).2.2 j hj hjlt
      let f2p : flight.Flight E :=
        { f2 with
          retry_at := retransRetryAt f2.retry_at start end_
          pending_packet_end := retransPendingEnd f2.pending_packet_end start end_ }
      have hwf2p : FlightWf lw f2p iss una maxBound textBound :=
        hwf2.of_marks hwf2.retry_end_le hwf2.retry_after_syn hwf2.fin_storage
      have alone : first = after_ → (nonEmptyParts parts.val).length ≤ 1 := by
        intro none
        have suff_empty : (suff, suff_head) = (flight.PacketRun.EMPTY, flight.PacketRun.EMPTY) := by
          cases hSuff with
          | past_end | no_split => rfl
          | split _ _ _ _ _ next =>
            have past : after_.val = last.val + 1 := Library.add_val next
            have := congrArg UScalar.val none
            omega
        have pref_empty : (pref, pref_tail) = (flight.PacketRun.EMPTY, flight.PacketRun.EMPTY) := by
          cases hPref with
          | past_end | no_split => rfl
          | split lt found before =>
            have low := hright_end first.val (by rw [none]) lt
            obtain rfl := Library.ok_inj ((flight_group_ok hwf2.cap first lt).symm.trans found)
            have before' : (flightGroupAt lw f2 first.val).1 < start.val := before
            omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj pref_empty
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj suff_empty
        rw [hparts_val]
        have none : ¬ flight.PacketRun.EMPTY.start < flight.PacketRun.EMPTY.end := by
          rw [flight.PacketRun.EMPTY_eq]; exact Nat.lt_irrefl _
        simp only [nonEmptyParts, List.filter_cons, List.filter_nil, none, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        split <;> simp
      have hparts_iss : ∀ p ∈ nonEmptyParts parts.val, iss < p.start.val := by
        intro p hp
        rcases hmem_case p hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact (hpref_o h).start_past hwf2.groups_past_iss
        · exact (hpt_o h).start_past hwf2.groups_past_iss
        · rw [(hsent_pos h).1]; exact hiss
        · exact (hsh_o h).start_past hwf2.groups_past_iss
        · exact (hsuff_o h).start_past hwf2.groups_past_iss
      obtain ⟨f', hrep, hwf', origin⟩ := flight_replace_groups_total hwf2p
        (by show f2.capacity ≠ _; rw [hf2_cap_eq]; exact hcz) hcap2 first after_ parts hfa haf
        (Nat.le_refl 5) alone hpwf_all hpw_sorted hparts_iss hleft hright
      refine ⟨f', (flight_retransmitted_effect eR eM f start end_ una_ f').mpr
        (.replaced hle hcap_step hcz hdisc hfirst hend1 hlast hsent hPref hSuff hrep), hwf',
        fun _ => ?_⟩
      have run2p : ∀ k, flightRunAt lw f2p k = flightRunAt lw f2 k := fun k => by
        simp only [flightRunAt, f2p]
      have same2p : ∀ k, flightGroupAt lw f2p k = flightGroupAt lw f2 k := fun k => by
        simp only [flightGroupAt, run2p]
      have toOldRun : ∀ k, k < f2.len.val → ∃ k', k' < f.len.val ∧
          flightRunAt lw f2 k = flightRunAt lw f k' := by
        intro k present
        have inFirst : f1.len.val - f2.len.val + k < f1.len.val := by omega
        exact ⟨f1.len.val - f2.len.val + k, by rw [← hlen1]; exact inFirst,
          (hgrp2 k present).trans (hgrp1 _ inFirst)⟩
      have toOld : ∀ k, k < f2.len.val → ∃ k', k' < f.len.val ∧
          flightGroupAt lw f2 k = flightGroupAt lw f k' := fun k present =>
        (toOldRun k present).imp fun _ ⟨inside, same⟩ => ⟨inside, by simp only [flightGroupAt, same]⟩
      have pend : f2.pending_packet_end = f.pending_packet_end := hpend2.trans hpend1
      rcases origin with ⟨empty, stopped, cleared⟩ | ⟨_, running, samePending, groups⟩
      · exact ⟨fun i present => by omega, fun _ member => by
          obtain ⟨i, present, _⟩ := mem_flightGroups.mp member; omega, Or.inl cleared, Or.inr ⟨stopped, cleared⟩⟩
      · refine ⟨?_, ?_, ?_, Or.inl (running.trans (hre2.trans hre1))⟩
        · refine CutOrigin.of_parts fun i present => ?_
          rcases replaced_numbers (groups i present) with ⟨k, side, trimmed, sameEnd, sameSize⟩ |
              ⟨part, member, trimmed, sameEnd, sameSize⟩
          · rw [same2p k] at trimmed sameEnd sameSize
            have inTable : k < f2.len.val := by
              rcases side with early | ⟨_, late⟩
              · omega
              · exact late
            refine Or.inl ((PartOrigin.whole inTable (Nat.le_refl _) rfl rfl ?_).cut toOld
              trimmed sameEnd sameSize)
            rcases side with early | ⟨late, inside⟩
            · exact Or.inl (hfirst_lo k early)
            · exact Or.inr (hright_end k late inside)
          · rcases hmem_case part member with ⟨samePart, h⟩ | ⟨samePart, h⟩ | ⟨samePart, h⟩ |
                ⟨samePart, h⟩ | ⟨samePart, h⟩
            all_goals subst part
            · exact Or.inl ((hpref_o h).cut toOld trimmed sameEnd sameSize)
            · exact Or.inl ((hpt_o h).cut toOld trimmed sameEnd sameSize)
            · obtain ⟨sentStart, sentEnd, sentWf⟩ := hsent_pos h
              have sentLength : sent.packet_len.val ≤ sent.end.val - sent.start.val := by
                obtain ⟨_, _, _, divisor, _, _⟩ := sentWf
                exact Nat.le_of_dvd (by omega) divisor
              rw [sentStart] at trimmed sentLength
              rw [sentEnd] at sameEnd sentLength
              exact Or.inr ⟨trimmed, by omega, by omega⟩
            · exact Or.inl ((hsh_o h).cut toOld trimmed sameEnd sameSize)
            · exact Or.inl ((hsuff_o h).cut toOld trimmed sameEnd sameSize)
        · intro g member once
          obtain ⟨i, present, rfl⟩ := mem_flightGroups.mp member
          have kept : OncePart lw f2 start.val end_.val (flightRunAt lw f' i) := by
            rcases groups i present with ⟨k, side, same⟩ | part
            · rw [same, run2p]
              have inTable : k < f2.len.val := by
                rcases side with early | ⟨_, late⟩
                · omega
                · exact late
              refine .whole (mem_flightGroups.mpr ⟨k, inTable, rfl⟩) ?_
              rcases side with early | ⟨late, inside⟩
              · exact Or.inl (hfirst_lo k early)
              · exact Or.inr (hright_end k late inside)
            · rcases hmem_case _ part with ⟨same, _⟩ | ⟨same, _⟩ | ⟨same, _⟩ | ⟨same, _⟩ | ⟨same, _⟩
              all_goals rw [same]
              · exact hpref_once
              · exact hpt_once
              · exact .of_resent hsent_at
              · exact hsh_once
              · exact hsuff_once
          obtain ⟨old, inOld, rest⟩ := kept once
          obtain ⟨k, inside, rfl⟩ := mem_flightGroups.mp inOld
          obtain ⟨k', inside', same⟩ := toOldRun k inside
          rw [same] at rest
          exact ⟨_, mem_flightGroups.mpr ⟨k', inside', rfl⟩, rest⟩
        · have mark := retransPendingEnd_mark f2.pending_packet_end start end_
          rw [pend] at mark
          have marked : f2p.pending_packet_end =
              retransPendingEnd f.pending_packet_end start end_ := by
            show retransPendingEnd f2.pending_packet_end start end_ = _
            rw [pend]
          rw [samePending, marked]
          exact mark

/-- Where the groups and the pending mark come from after a timer resend. -/
theorem flight_retransmitted_cut {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f f' : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    {start end_ una_ : U64}
    (hspan : end_.val - start.val ≤ 1073741826)
    (hend_max : end_.val ≤ maxBound) (hend_text : end_.val ≤ textBound)
    (hiss : iss < start.val)
    (positive : start.val < end_.val)
    (native : flight.Flight.retransmitted eR eM f start end_ una_ = ok f') :
    RetransmittedCut lw f f' start.val end_.val := by
  obtain ⟨result, actual, _, cut⟩ :=
    flight_retransmitted_total hwf hlim start end_ una_ hspan hend_max hend_text hiss
  obtain rfl := Library.ok_inj (native.symm.trans actual)
  exact cut positive

end TcpLayerFlight
