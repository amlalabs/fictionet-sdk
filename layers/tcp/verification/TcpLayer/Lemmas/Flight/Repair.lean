import TcpLayer.Lemmas.Flight.Replace
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.CoreProofs.SentFlight
import TcpLayer.Effect.Flight.ReplacePacket
import TcpLayer.Effect.Flight.Repaired
import TcpLayer.Effect.Flight.Retransmitted
import TcpLayer.Effect.Flight.RecordPacket
import TcpLayer.Effect.Flight.Record
import Library

/-! # Totality and `FlightWf` preservation for flight repair and retransmission

Proves totality and `FlightWf` preservation for:
- `flight.Flight.replace_packet`
- `flight.Flight.repaired`
- `flight.Flight.retransmitted`

All proofs read translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

private theorem pairwise_nonEmptyParts {L : List flight.PacketRun}
    (h : L.Pairwise (fun a b => a.start.val < a.end.val → b.start.val < b.end.val → a.end.val ≤ b.start.val)) :
    (nonEmptyParts L).Pairwise (fun a b => a.end.val ≤ b.start.val) := by
  induction L with
  | nil => simp [nonEmptyParts]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hhead, htail⟩
    simp only [nonEmptyParts, List.filter_cons]
    split
    · rename_i hx
      have hxv : x.start.val < x.end.val := of_decide_eq_true hx
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htail⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      exact hhead y hy.1 hxv hy.2
    · exact ih htail

/-- After replacing a packet, bytes in the sent range have a fresh recorded
length. The remaining groups refer to earlier packets on either side. -/
def PacketReplacementOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (start finish : Nat) : Prop :=
  ∀ i pos, i < after.len.val →
    let group := flightGroupAt law after i
    group.1 ≤ pos → pos < group.2.1 →
      (start ≤ pos ∧ pos < finish ∧ group.2.2 ≤ finish - start) ∨
      ((pos < start ∨ finish ≤ pos) ∧ ∃ old, old < before.len.val ∧
        let prior := flightGroupAt law before old
        prior.1 ≤ pos ∧ pos < prior.2.1 ∧ group.2.2 ≤ prior.2.2)

theorem flight_replace_packet_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (offset : Usize) (group : flight.PacketRun) (packet repaired : assemble.Run) (una_ : U64)
    (hroom : maxBound - una_.val ≤ 2147483647)
    (hoff_lt : offset.val < f.len.val)
    (hgrp_eq : (group.start.val, group.end.val, group.packet_len.val) = flightGroupAt lw f offset.val)
    (hpkt_ge : group.start.val ≤ packet.start.val)
    (hpkt_lt : packet.start.val < packet.end.val)
    (hpkt_le : packet.end.val ≤ group.end.val)
    (hpkt_len : packet.end.val - packet.start.val = group.packet_len.val)
    (hpkt_divl : group.packet_len.val ∣ (packet.start.val - group.start.val))
    (hpkt_divr : group.packet_len.val ∣ (group.end.val - packet.end.val))
    (hrep_in : packet.start.val ≤ repaired.start.val ∧ repaired.start.val ≤ repaired.end.val ∧
      repaired.end.val ≤ packet.end.val) :
    ∃ f' : flight.Flight E,
      flight.Flight.replace_packet eR eM f offset group packet repaired una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      PacketReplacementOrigin lw f f' repaired.start.val repaired.end.val := by
  have h1u : (1#usize).val = 1 := rfl
  have hgw := hwf.groups_wf offset.val hoff_lt
  rw [← hgrp_eq] at hgw; dsimp only [PacketGroupWf] at hgw
  obtain ⟨hplen_pos, hplen_le, hgs_lt, _, hge_max, hge_text⟩ := hgw
  set kept := greater packet.start una_
  have hkept_ok : seq.max64 packet.start una_ = ok kept := max64_eq packet.start una_
  have hkept_v : kept.val = max packet.start.val una_.val := greater_val packet.start una_
  have hpt_ex : ∃ prefix_tail : flight.PacketRun,
      ReplacePrefixTail kept repaired.start prefix_tail ∧
      (prefix_tail.start.val < prefix_tail.end.val →
        prefix_tail.start = kept ∧ prefix_tail.end = repaired.start ∧
        kept.val < repaired.start.val ∧
        PacketGroupWf (prefix_tail.start.val, prefix_tail.end.val, prefix_tail.packet_len.val)
          maxBound textBound) := by
    by_cases hgt : repaired.start > kept
    · have hgtv : kept.val < repaired.start.val := hgt
      obtain ⟨pt, hpt, hpt_pos, _⟩ := packet_run_single_total (maxBound := maxBound)
        (textBound := textBound) kept repaired.start (by omega) (by omega) (by omega) (by omega)
      exact ⟨pt, .some hgt hpt, fun hlt =>
        let ⟨h1, h2, h3⟩ := hpt_pos hlt
        ⟨h1, h2, hgtv, h3⟩⟩
    · exact ⟨flight.PacketRun.EMPTY, .empty hgt, fun h => by simp [flight.PacketRun.EMPTY] at h⟩
  obtain ⟨prefix_tail, hpt_step, hpt_pos⟩ := hpt_ex
  obtain ⟨packetStart, orderedRepair, packetEnd⟩ := hrep_in
  obtain ⟨sent, hsent, hsent_pos, _⟩ := packet_run_single_total (maxBound := maxBound)
    (textBound := textBound) repaired.start repaired.end orderedRepair (by omega) (by omega) (by omega)
  obtain ⟨pend_len, hpend, hpendv⟩ := Library.sub_ok packet.end repaired.end packetEnd
  have hflen_u := usize_le_max f.len
  obtain ⟨after_, hafter, hafterv⟩ := Library.usize_add_ok offset 1#usize (by omega)
  let p0 : flight.PacketRun := { group with «end» := packet.start }
  let p3 : flight.PacketRun := { start := repaired.end, «end» := packet.end, packet_len := pend_len }
  let p4 : flight.PacketRun := { group with start := packet.end }
  let parts : Slice flight.PacketRun := Array.to_slice (Array.make 5#usize [p0, prefix_tail, sent, p3, p4])
  have hparts_val : parts.val = [p0, prefix_tail, sent, p3, p4] := rfl
  have hmem_case : ∀ p ∈ nonEmptyParts parts.val,
      (p = p0 ∧ group.start.val < packet.start.val) ∨
      (p = prefix_tail ∧ prefix_tail.start.val < prefix_tail.end.val) ∨
      (p = sent ∧ sent.start.val < sent.end.val) ∨
      (p = p3 ∧ repaired.end.val < packet.end.val) ∨
      (p = p4 ∧ packet.end.val < group.end.val) := by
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
    rcases hmem_case p hp with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
    · dsimp only [p0, PacketGroupWf]; exact ⟨hplen_pos, hplen_le, hlt, hpkt_divl, by omega, by omega⟩
    · obtain ⟨_, _, _, wellFormed⟩ := hpt_pos hlt
      exact wellFormed
    · obtain ⟨_, _, wellFormed⟩ := hsent_pos hlt
      exact wellFormed
    · dsimp only [p3, PacketGroupWf]
      exact ⟨by omega, by omega, hlt, by rw [hpendv], by omega, by omega⟩
    · dsimp only [p4, PacketGroupWf]; exact ⟨hplen_pos, hplen_le, hlt, hpkt_divr, hge_max, hge_text⟩
  have hsent_bounds : sent.start.val < sent.end.val → sent.start = repaired.start ∧ sent.end = repaired.end :=
    fun h =>
      let ⟨start, finish, _⟩ := hsent_pos h
      ⟨start, finish⟩
  have hpw_sorted : (nonEmptyParts parts.val).Pairwise (fun a b => a.end.val ≤ b.start.val) := by
    rw [hparts_val]
    refine pairwise_nonEmptyParts ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
      false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro y (rfl | rfl | rfl | rfl) _ hy
      · have := hpt_pos hy; dsimp only [p0]; rw [this.1]; omega
      · have := hsent_bounds hy; dsimp only [p0]; rw [this.1]; omega
      · dsimp only [p0, p3]; omega
      · dsimp only [p0, p4]; omega
    · rintro y (rfl | rfl | rfl) hpt hy
      · obtain ⟨_, hpte, _, _⟩ := hpt_pos hpt
        obtain ⟨hss, _⟩ := hsent_bounds hy
        rw [hpte, hss]
      · obtain ⟨_, hpte, _, _⟩ := hpt_pos hpt
        dsimp only [p3]; rw [hpte]; omega
      · obtain ⟨_, hpte, _, _⟩ := hpt_pos hpt
        dsimp only [p4]; rw [hpte]; omega
    · rintro y (rfl | rfl) hs _
      · have := hsent_bounds hs; dsimp only [p3]; rw [this.2]
      · have := hsent_bounds hs; dsimp only [p4]; rw [this.2]; omega
    · rintro y rfl _ _
      dsimp only [p3, p4]; omega
  have hcap_p : ∀ a, f.arena = some a → f.capacity.val = (lw.view a).length ∧ 0 < f.capacity.val := by
    intro a ha
    obtain ⟨a', ha', hlen, hpos, _, _⟩ := hwf.cap.arena_of_pos (by omega)
    rw [ha, Option.some.injEq] at ha'; subst ha'; exact ⟨hlen, hpos⟩
  have hleft : ∀ i p, i < offset.val → p ∈ nonEmptyParts parts.val →
      (flightGroupAt lw f i).2.1 ≤ p.start.val := by
    intro i p hi hp
    have hs := hwf.groups_sorted i offset.val hi hoff_lt
    rw [← hgrp_eq] at hs
    rcases hmem_case p hp with ⟨rfl, _⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · dsimp only [p0] at *; omega
    · have := hpt_pos hlt; rw [this.1]; omega
    · have := hsent_bounds hlt; rw [this.1]; omega
    · dsimp only [p3] at *; omega
    · dsimp only [p4] at *; omega
  have hright : ∀ j p, after_.val ≤ j → j < f.len.val → p ∈ nonEmptyParts parts.val →
      p.end.val ≤ (flightGroupAt lw f j).1 := by
    intro j p hj hjlt hp
    have hs := hwf.groups_sorted offset.val j (by omega) hjlt
    rw [← hgrp_eq] at hs; dsimp only at hs
    rcases hmem_case p hp with ⟨rfl, _⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · dsimp only [p0] at *; omega
    · obtain ⟨_, prefixEnd, _, _⟩ := hpt_pos hlt
      rw [prefixEnd]
      omega
    · have := hsent_bounds hlt; rw [this.2]; omega
    · dsimp only [p3] at *; omega
    · dsimp only [p4] at *; omega
  obtain ⟨f', hrep, hwf', origin⟩ := flight_replace_groups_total hwf hcap_p hlim offset after_ parts una_
    hroom (by omega) (by omega) hpwf_all hpw_sorted hleft hright
  refine ⟨f', (flight_replace_packet_effect eR eM f offset group packet repaired una_ f').mpr
    (.mk hkept_ok hpt_step hsent hpend hafter hrep), hwf', ?_⟩
  intro i pos present
  dsimp only
  intro low high
  rcases origin with ⟨empty, _, _⟩ | ⟨_, _, _, groups⟩
  · omega
  rcases groups i present with ⟨old, side, trimmed, sameEnd, sameSize⟩ |
      ⟨part, member, trimmed, sameEnd, sameSize⟩
  · have outside : pos < repaired.start.val ∨ repaired.end.val ≤ pos := by
      rcases side with prior | ⟨later, oldIndex⟩
      · have sorted := hwf.groups_sorted old offset.val prior hoff_lt
        rw [← hgrp_eq] at sorted
        exact Or.inl (high.trans_le (sameEnd.trans_le (sorted.trans (hpkt_ge.trans packetStart))))
      · have sorted := hwf.groups_sorted offset.val old (by omega) oldIndex
        rw [← hgrp_eq] at sorted
        exact Or.inr (packetEnd.trans (hpkt_le.trans (sorted.trans (trimmed.trans low))))
    have oldIndex : old < f.len.val := by
      rcases side with before | ⟨_, after⟩
      · exact before.trans hoff_lt
      · exact after
    exact Or.inr ⟨outside, old, oldIndex, trimmed.trans low, sameEnd ▸ high, sameSize.le⟩
  · rw [sameEnd] at high
    have partLow := trimmed.trans low
    have prior (start : group.start.val ≤ pos) (finish : pos < group.end.val)
        (small : part.packet_len.val ≤ group.packet_len.val) (outside : pos < repaired.start.val ∨ repaired.end.val ≤ pos) :
        (pos < repaired.start.val ∨ repaired.end.val ≤ pos) ∧
          ∃ old, old < f.len.val ∧
            let g := flightGroupAt lw f old
            g.1 ≤ pos ∧ pos < g.2.1 ∧ (flightGroupAt lw f' i).2.2 ≤ g.2.2 := by
      refine ⟨outside, offset.val, hoff_lt, ?_⟩
      rw [← hgrp_eq]
      exact ⟨start, finish, sameSize.trans_le small⟩
    rcases hmem_case part member with ⟨samePart, _⟩ | ⟨samePart, presentPrefix⟩ |
        ⟨samePart, presentSent⟩ | ⟨samePart, _⟩ | ⟨samePart, _⟩
    all_goals subst part
    · exact Or.inr (prior partLow (by dsimp [p0] at high; omega) (Nat.le_refl _)
        (Or.inl (high.trans_le packetStart)))
    · obtain ⟨prefixStart, prefixEnd, _, prefixWf⟩ := hpt_pos presentPrefix
      have prefixLength : prefix_tail.packet_len.val ≤ prefix_tail.end.val - prefix_tail.start.val := by
        obtain ⟨_, _, _, divisor, _, _⟩ := prefixWf
        exact Nat.le_of_dvd (by omega) divisor
      rw [prefixStart] at partLow prefixLength
      rw [prefixEnd] at high prefixLength presentPrefix
      exact Or.inr (prior (by omega) (by omega) (by omega) (Or.inl high))
    · obtain ⟨sentStart, sentEnd, sentWf⟩ := hsent_pos presentSent
      have sentLength : sent.packet_len.val ≤ sent.end.val - sent.start.val := by
        obtain ⟨_, _, _, divisor, _, _⟩ := sentWf
        exact Nat.le_of_dvd (by omega) divisor
      rw [sentStart] at partLow sentLength
      rw [sentEnd] at high sentLength
      exact Or.inl ⟨partLow, high, sameSize.trans_le sentLength⟩
    · exact Or.inr (prior (by dsimp [p3] at partLow; omega)
        (high.trans_le hpkt_le) (by dsimp [p3]; omega) (Or.inr partLow))
    · exact Or.inr (prior (by dsimp [p4] at partLow; omega) high (Nat.le_refl _)
        (Or.inr (packetEnd.trans partLow)))

theorem flight_repaired_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (una_ start end_ mss : U64)
    (hroom : maxBound - una_.val ≤ 2147483647)
    (hle : start.val ≤ end_.val) :
    ∃ f' : flight.Flight E,
      flight.Flight.repaired eR eM f una_ start end_ mss = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      (FlightContainsPacket lw f start.val end_.val → PacketReplacementOrigin lw f f' start.val end_.val) := by
  let f0 : flight.Flight E := { f with retry_at := end_ }
  have hwf0 : FlightWf lw f0 iss una maxBound textBound :=
    { cap := ⟨hwf.cap.cap_ok⟩
      empty_tail := hwf.empty_tail
      groups_wf := fun i hi => by simpa [flightGroupAt, f0] using hwf.groups_wf i hi
      groups_sorted := fun i j hij hj => by simpa [flightGroupAt, f0] using hwf.groups_sorted i j hij hj
      retry_end_le := hwf.retry_end_le
      retry_after_syn := hwf.retry_after_syn
      fin_storage := hwf.fin_storage }
  obtain ⟨offset, hfirst, hoff_le, beforeOffset, hoff_gt⟩ := flight_first_after_total hwf0 hlim start
  have fromSource (source : FlightContainsPacket lw f start.val end_.val)
      (strict : start.val < end_.val) :
      offset.val < f.len.val ∧ PacketGroupContains (flightGroupAt lw f offset.val) start.val end_.val := by
    obtain ⟨i, present, lower, upper, inPacket⟩ := source
    have sound : i = offset.val := by
      by_contra different
      rcases Nat.lt_or_gt_of_ne different with older | later
      · have ends := beforeOffset i older
        change (flightGroupAt lw f i).2.1 ≤ start.val at ends
        omega
      · have offsetPresent := later.trans present
        have notBefore := hoff_gt offset.val (Nat.le_refl _) offsetPresent
        change start.val < (flightGroupAt lw f offset.val).2.1 at notBefore
        have ends := hwf.groups_sorted offset.val i later present
        omega
    subst i
    exact ⟨present, inPacket⟩
  have hupd_ex : ∃ f1 : flight.Flight E,
      RepairedUpdate eR eM f una_ start end_ offset f1 ∧
      FlightWf lw f1 iss una maxBound textBound ∧
      (FlightContainsPacket lw f start.val end_.val → PacketReplacementOrigin lw f f1 start.val end_.val) := by
    by_cases hlt : offset < f.len
    · have hltv : offset.val < f.len.val := hlt
      obtain ⟨group, hgrp, hgv⟩ := flight_group_total hwf0 hlim offset hltv
      have hgw := hwf0.groups_wf offset.val hltv
      rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
      obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, hge_max, hge_text⟩ := hgw
      have hst_lt_ge : start.val < group.end.val := by
        have h := hoff_gt offset.val (le_refl _) hltv; rw [← hgv] at h; exact h
      obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_le, hpkt_len, hpkt_divl, hpkt_divr, packetBounds⟩ :=
        packet_run_packet_total group start hplen_pos hplen_le hgs_lt hdiv_len (by omega) hst_lt_ge
      by_cases hin : pkt.start ≤ start ∧ end_ ≤ pkt.end
      · rcases hin with ⟨hps, hpe⟩
        let f_pend : flight.Flight E :=
          { f with
            retry_at := end_,
            pending_packet_end := if end_ = pkt.end then 0#u64 else pkt.end }
        have hwf_pend : FlightWf lw f_pend iss una maxBound textBound :=
          { cap := ⟨hwf.cap.cap_ok⟩
            empty_tail := hwf.empty_tail
            groups_wf := fun i hi => by simpa [flightGroupAt, f_pend] using hwf.groups_wf i hi
            groups_sorted := fun i j hij hj => by
              simpa [flightGroupAt, f_pend] using hwf.groups_sorted i j hij hj
            retry_end_le := hwf.retry_end_le
            retry_after_syn := hwf.retry_after_syn
            fin_storage := hwf.fin_storage }
        have hgv_pend : (group.start.val, group.end.val, group.packet_len.val) =
            flightGroupAt lw f_pend offset.val := by
          simpa [flightGroupAt, f0, f_pend] using hgv
        by_cases hsh : start > pkt.start
        · obtain ⟨f1, hrep, hwf1, replaced⟩ := flight_replace_packet_total hwf_pend hlim offset group pkt
            { start := start, «end» := end_ } una_ hroom hltv hgv_pend hpkt_ge hpkt_lt hpkt_le
            hpkt_len hpkt_divl hpkt_divr ⟨hps, hle, hpe⟩
          exact ⟨f1, .replace_shifted hlt hgrp hpkt hps hpe hsh hrep, hwf1, fun _ => replaced⟩
        · by_cases hltp : end_ < pkt.end
          · obtain ⟨f1, hrep, hwf1, replaced⟩ := flight_replace_packet_total hwf_pend hlim offset group pkt
              { start := start, «end» := end_ } una_ hroom hltv hgv_pend hpkt_ge hpkt_lt hpkt_le
              hpkt_len hpkt_divl hpkt_divr ⟨hps, hle, hpe⟩
            exact ⟨f1, .replace_partial hlt hgrp hpkt hps hpe hsh hltp hrep, hwf1, fun _ => replaced⟩
          · obtain ⟨diff, hsub, _⟩ := Library.sub_ok end_ start hle
            have hmin := flight_smallest_mss_eq
            by_cases hsm : diff ≤ 16#u64
            · obtain ⟨f1, hrep, hwf1, replaced⟩ := flight_replace_packet_total hwf_pend hlim offset group pkt
                { start := start, «end» := end_ } una_ hroom hltv hgv_pend hpkt_ge hpkt_lt hpkt_le
                hpkt_len hpkt_divl hpkt_divr ⟨hps, hle, hpe⟩
              exact ⟨f1, .replace_small hlt hgrp hpkt hps hpe hsh hltp hsub hmin hsm hrep, hwf1, fun _ => replaced⟩
            · refine ⟨f_pend, .keep_groups hlt hgrp hpkt hps hpe hsh hltp hsub hmin hsm, hwf_pend, ?_⟩
              intro _ i pos inTable
              dsimp only
              intro low high
              have groupRead : flightGroupAt lw f_pend i = flightGroupAt lw f i := by
                simp [flightGroupAt, f_pend]
              have groupBefore : (group.start.val, group.end.val, group.packet_len.val) =
                  flightGroupAt lw f offset.val := by
                simpa [flightGroupAt, f0] using hgv
              rw [groupRead] at low high ⊢
              by_cases selected : i = offset.val
              · subst i
                rw [← groupBefore] at low high ⊢
                by_cases current : start.val ≤ pos ∧ pos < end_.val
                · exact Or.inl ⟨current.1, current.2, by
                    have starts : start.val = pkt.start.val := by exact Nat.le_antisymm (Nat.le_of_not_gt hsh) hps
                    have ends : end_.val = pkt.end.val := by exact Nat.le_antisymm hpe (Nat.le_of_not_gt hltp)
                    dsimp only
                    omega⟩
                · exact Or.inr ⟨by omega, offset.val, hltv, by rw [← groupBefore]; exact ⟨low, high, Nat.le_refl _⟩⟩
              · refine Or.inr ⟨?_, i, inTable, low, high, Nat.le_refl _⟩
                rcases Nat.lt_or_gt_of_ne selected with prior | later
                · have sorted := hwf.groups_sorted i offset.val prior hltv
                  rw [← groupBefore] at sorted
                  exact Or.inl (high.trans_le (sorted.trans (hpkt_ge.trans hps)))
                · have sorted := hwf.groups_sorted offset.val i later inTable
                  rw [← groupBefore] at sorted
                  have packetFinish : end_.val ≤ pkt.end.val := hpe
                  exact Or.inr (packetFinish.trans (hpkt_le.trans (sorted.trans low)))
      · refine ⟨f0, .outside_packet hlt hgrp hpkt hin, hwf0, ?_⟩
        intro source
        by_cases strict : start.val < end_.val
        · obtain ⟨_, located⟩ := fromSource source strict
          have groupRead : (group.start.val, group.end.val, group.packet_len.val) =
              flightGroupAt lw f offset.val := by simpa [flightGroupAt, f0] using hgv
          rw [← groupRead] at located
          have contains := located
          obtain ⟨_, baseGe, _, beforeStart, _⟩ := located
          obtain ⟨baseLe, beforeEnd⟩ := packetBounds (baseGe.trans beforeStart)
          have fits := contains.packet_end_bound hpkt_ge hpkt_divl hpkt_len beforeEnd hpkt_lt
          exact (hin ⟨baseLe, fits⟩).elim
        · intro i pos present
          dsimp only
          intro low high
          exact Or.inr ⟨by omega, i, present, low, high, Nat.le_refl _⟩
    · refine ⟨f0, .past_end hlt, hwf0, ?_⟩
      intro source
      by_cases strict : start.val < end_.val
      · obtain ⟨present, _⟩ := fromSource source strict
        exact (hlt present).elim
      · intro i pos present
        dsimp only
        intro low high
        exact Or.inr ⟨by omega, i, present, low, high, Nat.le_refl _⟩
  obtain ⟨f1, hupd, hwf1, origin⟩ := hupd_ex
  cases fin : f1.retry_fin with
  | true =>
    exact ⟨f1, (flight_repaired_effect eR eM f una_ start end_ mss f1).mpr
      (.fin hfirst hupd fin), hwf1, origin⟩
  | false =>
    obtain ⟨o, hover, _⟩ := flight_oversized_total hwf1 hlim end_ una_ mss
    cases o with
    | none =>
      let f2 := flightCancelled f1
      exact ⟨f2, (flight_repaired_effect eR eM f una_ start end_ mss f2).mpr
        (.done hfirst hupd fin hover (flight_cancel_retry_eq f1)), hwf1.of_cancel_retry, origin⟩
    | some pkt =>
      exact ⟨f1, (flight_repaired_effect eR eM f una_ start end_ mss f1).mpr
        (.more hfirst hupd fin hover), hwf1, origin⟩

theorem flight_repaired_packet_origin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {iss una maxBound textBound : Nat} {una_ start finish mss : U64}
    (wf : FlightWf law before iss una maxBound textBound) (range : maxBound < seq.LIMIT.val)
    (room : maxBound - una_.val ≤ 2147483647) (ordered : start.val ≤ finish.val)
    (selected : FlightContainsPacket law before start.val finish.val)
    (native : flight.Flight.repaired eR eM before una_ start finish mss = ok after) :
    PacketReplacementOrigin law before after start.val finish.val := by
  obtain ⟨result, actual, _, origin⟩ := flight_repaired_total wf range una_ start finish mss room ordered
  obtain rfl := Library.ok_inj (native.symm.trans actual)
  exact origin selected

theorem flight_retransmitted_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (start end_ una_ : U64)
    (hroom : maxBound - una_.val ≤ 2147483647)
    (hspan : end_.val - start.val ≤ 1073741826)
    (hend_max : end_.val ≤ maxBound) (hend_text : end_.val ≤ textBound) :
    ∃ f' : flight.Flight E,
      flight.Flight.retransmitted eR eM f start end_ una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound := by
  have h1u : (1#usize).val = 1 := rfl
  have h1u64 : (1#u64).val = 1 := rfl
  by_cases hle : end_ ≤ start
  · exact ⟨f, (flight_retransmitted_effect eR eM f start end_ una_ f).mpr (.empty hle), hwf⟩
  · have hst_lt : start.val < end_.val := by change ¬ end_.val ≤ start.val at hle; omega
    obtain ⟨f1, hcap_step, hwf1, _, _, _, _, _, _, _, _, hf1_cap⟩ := flight_ensure_capacity_total hwf
    by_cases hcz : f1.capacity = 0#usize
    · let f2 : flight.Flight E := { f1 with len := 0#usize, tail := { f1.tail with packet_len := 0#u64 } }
      let f3 := flightCancelled f2
      have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
        { cap := hwf1.cap.of_clear_groups
          empty_tail := fun _ => by simp [f2]
          groups_wf := fun _ hi => by simp [f2] at hi
          groups_sorted := fun _ _ _ hj => by simp [f2] at hj
          retry_end_le := hwf1.retry_end_le
          retry_after_syn := hwf1.retry_after_syn
          fin_storage := hwf1.fin_storage }
      exact ⟨f3, (flight_retransmitted_effect eR eM f start end_ una_ f3).mpr
        (.zero_cap hle hcap_step hcz (flight_clear_groups_eq f1) (flight_cancel_retry_eq f2)),
        hwf2.of_cancel_retry⟩
    · have hf1_cap_pos : 0 < f1.capacity.val := by
        by_contra hc; exact hcz (UScalar.eq_of_val_eq (by change f1.capacity.val = 0; omega))
      obtain ⟨f2, hdisc, hwf2, hf2_cap_eq, hf2_ar_eq, _, _, _, _, _⟩ :=
        flight_discard_acked_groups_total hwf1 (Nat.le_of_lt hlim) una_
      have hcap2 : ∀ a, f2.arena = some a → f2.capacity.val = (lw.view a).length ∧ 0 < f2.capacity.val := by
        intro a ha
        rw [hf2_cap_eq]
        exact ⟨hf1_cap a (by rw [← hf2_ar_eq]; exact ha), hf1_cap_pos⟩
      obtain ⟨first, hfirst, hfirst_le, hfirst_lo, hfirst_hi⟩ :=
        flight_first_after_total hwf2 hlim start
      obtain ⟨end1, hend1, hend1v⟩ := Library.sub_ok end_ 1#u64 (by omega)
      obtain ⟨last, hlast, hlast_le, hlast_lo, hlast_hi⟩ :=
        flight_first_after_total hwf2 hlim end1
      have hfirst_le_last : first.val ≤ last.val := by
        by_contra hgt
        have hlt : last.val < first.val := by omega
        have h1 := hfirst_lo last.val hlt
        have h2 := hlast_hi last.val (le_refl _) (by omega)
        omega
      obtain ⟨sent, hsent, hsent_pos, _⟩ := packet_run_single_total start end_ (by omega)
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
            (∀ i, i < first.val → (flightGroupAt lw f2 i).2.1 ≤ pref_tail.start.val)) := by
        by_cases hlt : first < f2.len
        · have hltv : first.val < f2.len.val := hlt
          obtain ⟨grp, hgrp, hgv⟩ := flight_group_total hwf2 hlim first hltv
          have hgw := hwf2.groups_wf first.val hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, hge_max, hge_text⟩ := hgw
          by_cases hgs : grp.start < start
          · have hgsv : grp.start.val < start.val := hgs
            have hst_lt_ge : start.val < grp.end.val := by
              have h := hfirst_hi first.val (le_refl _) hltv; rw [← hgv] at h; exact h
            obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_le, hpkt_len, hpkt_divl, _, hpkt_cov⟩ :=
              packet_run_packet_total grp start hplen_pos hplen_le hgs_lt hdiv_len (by omega) hst_lt_ge
            obtain ⟨hpkt_st_le, hpkt_end_gt⟩ := hpkt_cov (by omega)
            obtain ⟨pt, hpt, hpt_pos, _⟩ := packet_run_single_total (maxBound := maxBound)
              (textBound := textBound) pkt.start start hpkt_st_le (by omega) (by omega) (by omega)
            refine ⟨{ grp with «end» := pkt.start }, pt, .split hlt hgrp hgs hpkt hpt, ?_, ?_⟩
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
          · exact ⟨flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .no_split hlt hgrp hgs,
              fun h => by simp [flight.PacketRun.EMPTY] at h,
              fun h => by simp [flight.PacketRun.EMPTY] at h⟩
        · exact ⟨flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .past_end hlt,
            fun h => by simp [flight.PacketRun.EMPTY] at h,
            fun h => by simp [flight.PacketRun.EMPTY] at h⟩
      obtain ⟨pref, pref_tail, hPref, hpref_p, hpt_p⟩ := hpref_ex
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
            (∀ j, after_.val ≤ j → j < f2.len.val → suff.end.val ≤ (flightGroupAt lw f2 j).1)) := by
        by_cases hlt : last < f2.len
        · have hltv : last.val < f2.len.val := hlt
          obtain ⟨grp, hgrp, hgv⟩ := flight_group_total hwf2 hlim last hltv
          have hgw := hwf2.groups_wf last.val hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, hge_max, hge_text⟩ := hgw
          by_cases hge : grp.start < end_
          · have hgev : grp.start.val < end_.val := hge
            have he1_lt_ge : end1.val < grp.end.val := by
              have h := hlast_hi last.val (le_refl _) hltv; rw [← hgv] at h; exact h
            obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_le, hpkt_len, _, hpkt_divr, hpkt_cov⟩ :=
              packet_run_packet_total grp end1 hplen_pos hplen_le hgs_lt hdiv_len (by omega) he1_lt_ge
            obtain ⟨_, hpkt_end_gt⟩ := hpkt_cov (by omega)
            obtain ⟨sh, hsh, hsh_pos, _⟩ := packet_run_single_total (maxBound := maxBound)
              (textBound := textBound) end_ pkt.end (by omega) (by omega) (by omega) (by omega)
            have hf2_u := usize_le_max f2.len
            obtain ⟨after_, hafter, hafterv⟩ := Library.usize_add_ok last 1#usize (by omega)
            refine ⟨after_, { grp with start := pkt.end }, sh, .split hlt hgrp hge hpkt hsh hafter,
              by omega, by omega, ?_, ?_, ?_⟩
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
          · have hge' : end_.val ≤ grp.start.val := by change ¬ grp.start.val < end_.val at hge; omega
            refine ⟨last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .no_split hlt hgrp hge,
              hfirst_le_last, hlast_le, fun j hj hjlt => ?_,
              fun h => by simp [flight.PacketRun.EMPTY] at h,
              fun h => by simp [flight.PacketRun.EMPTY] at h⟩
            by_cases hjl : j = last.val
            · subst hjl; rw [← hgv]; exact hge'
            · have hs := hwf2.groups_sorted last.val j (by omega) hjlt; rw [← hgv] at hs; dsimp only at hs; omega
        · have hlast_eq : last.val = f2.len.val := by
            change ¬ last.val < f2.len.val at hlt; omega
          exact ⟨last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY, .past_end hlt,
            hfirst_le_last, hlast_le, fun _ hj hjlt => by omega,
            fun h => by simp [flight.PacketRun.EMPTY] at h,
            fun h => by simp [flight.PacketRun.EMPTY] at h⟩
      obtain ⟨after_, suff, suff_head, hSuff, hfa, haf, hright_end, hsh_p, hsuff_p⟩ := hsuff_ex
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
        { f2 with pending_packet_end := retransPendingEnd f2.pending_packet_end start end_ }
      have hwf2p : FlightWf lw f2p iss una maxBound textBound :=
        { cap := ⟨hwf2.cap.cap_ok⟩
          empty_tail := hwf2.empty_tail
          groups_wf := fun i hi => by simpa [flightGroupAt, f2p] using hwf2.groups_wf i hi
          groups_sorted := fun i j hij hj => by simpa [flightGroupAt, f2p] using hwf2.groups_sorted i j hij hj
          retry_end_le := hwf2.retry_end_le
          retry_after_syn := hwf2.retry_after_syn
          fin_storage := hwf2.fin_storage }
      obtain ⟨f', hrep, hwf', _⟩ := flight_replace_groups_total hwf2p hcap2 hlim first after_ parts una_
        hroom hfa haf hpwf_all hpw_sorted hleft hright
      exact ⟨f', (flight_retransmitted_effect eR eM f start end_ una_ f').mpr
        (.replaced hle hcap_step hcz hdisc hfirst hend1 hlast hsent hPref hSuff hrep), hwf'⟩

private theorem discard_acked_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f f1 : flight.Flight E} {una : U64}
    (h : flight.Flight.discard_acked_groups eR eM f una = ok f1) :
    FlightRetryFields f f1 := by
  cases (flight_discard_acked_groups_effect eR eM f una f1).mp h with
  | clear _ hcl =>
    rw [flight_clear_groups_eq, Result.ok.injEq] at hcl
    rw [← hcl]; exact ⟨rfl, rfl, rfl⟩
  | no_arena => exact ⟨rfl, rfl, rfl⟩
  | trim => exact ⟨rfl, rfl, rfl⟩

theorem flight_replace_groups_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {first after_ : Usize} {parts : Slice flight.PacketRun} {una : U64}
    (h : flight.Flight.replace_groups eR eM f first after_ parts una = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = f.retry_at) ∨ out.retry_end = 0#u64 := by
  match (flight_replace_groups_effect eR eM f first after_ parts una out).mp h with
  | .overflow (cancel_ok := hcan) .. =>
    rw [flight_cancel_retry_eq, Result.ok.injEq] at hcan
    rw [← hcan]; exact Or.inr rfl
  | .no_arena .. => exact Or.inl ⟨rfl, rfl⟩
  | .to_empty (clear_ok := hcl) .. =>
    rw [flight_clear_groups_eq, Result.ok.injEq] at hcl
    rw [← hcl]; exact Or.inl ⟨rfl, rfl⟩
  | .updated .. => exact Or.inl ⟨rfl, rfl⟩

theorem flight_replace_packet_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {offset : Usize} {group : flight.PacketRun}
    {packet repaired : assemble.Run} {una : U64}
    (h : flight.Flight.replace_packet eR eM f offset group packet repaired una = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = f.retry_at) ∨ out.retry_end = 0#u64 := by
  match (flight_replace_packet_effect eR eM f offset group packet repaired una out).mp h with
  | .mk (replace_ok := hrep) .. => exact flight_replace_groups_retry_fields hrep

theorem flight_repaired_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {una start «end» mss : U64}
    (h : flight.Flight.repaired eR eM f una start «end» mss = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = «end») ∨ out.retry_end = 0#u64 := by
  have hupd : ∀ {off f1}, RepairedUpdate eR eM f una start «end» off f1 →
      (f1.retry_end = f.retry_end ∧ f1.retry_at = «end») ∨ f1.retry_end = 0#u64 := by
    intro off f1 hu
    match hu with
    | .past_end .. => exact Or.inl ⟨rfl, rfl⟩
    | .outside_packet .. => exact Or.inl ⟨rfl, rfl⟩
    | .keep_groups .. => exact Or.inl ⟨rfl, rfl⟩
    | .replace_shifted (replace_ok := hrep) .. => exact flight_replace_packet_retry_fields hrep
    | .replace_partial (replace_ok := hrep) .. => exact flight_replace_packet_retry_fields hrep
    | .replace_small (replace_ok := hrep) .. => exact flight_replace_packet_retry_fields hrep
  match (flight_repaired_effect eR eM f una start «end» mss out).mp h with
  | .done (cancel_ok := hcan) .. =>
    rw [flight_cancel_retry_eq, Result.ok.injEq] at hcan
    rw [← hcan]; exact Or.inr rfl
  | .more (update := hu) .. | .fin (update := hu) .. => exact hupd hu

theorem sent_path_retry_native_repair {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val)
    (sent : SentRepairRun eR eM row plan tracked) :
    ∃ end_, plan.seq + plan.text = ok end_ ∧
      flight.Flight.repaired eR eM row.flight row.send.una plan.seq end_ row.agreed.send_mss = ok tracked := by
  obtain ⟨atMax, _, _, _, _, withinMax, _⟩ := plan_path_retry_some_pure chosen
  obtain ⟨active, _, _, _, _, _, window, notFast, _⟩ :=
    plan_path_retry_retry_bounds chosen positive
  have beforeMax : plan.seq < row.incarnation.send.max := by
    change plan.seq.val < row.incarnation.send.max.val
    omega
  have hasText : plan.text > 0#u64 := positive
  have repairSelected : sentRepairCond row plan = true := by
    cases recovery : row.incarnation.congestion.recovery <;>
      simp_all [sentRepairCond, sentRepairReady, bne_iff_ne.mpr active]
  match sent with
  | .repaired (repEnd := repairedEnd) (end_ok := endOk) (repaired_ok := repair) .. =>
    exact ⟨repairedEnd, endOk, repair⟩
  | .retransmitted (no_repair := ordinary) .. =>
    rw [repairSelected] at ordinary
    cases ordinary
  | .skip (no_retx := skipped) => exact (skipped ⟨beforeMax, hasText⟩).elim

/-- Sending a selected path-MTU repair consumes part of the pending interval,
even when the repair completes or the flight store cancels it. -/
theorem sent_path_retry_consumes_range {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val)
    (sent : SentRepairRun eR eM row plan tracked) :
    tracked.retry_end.val - tracked.retry_at.val < row.flight.retry_end.val - row.flight.retry_at.val := by
  obtain ⟨_, afterCursor, _, _, withinRetry, _, _, _, _⟩ := plan_path_retry_retry_bounds chosen positive
  obtain ⟨end_, endOk, repair⟩ := sent_path_retry_native_repair noResend chosen positive sent
  have endValue : end_.val = plan.seq.val + plan.text.val := Library.add_val endOk
  rcases flight_repaired_retry_fields repair with ⟨keptEnd, nextCursor⟩ | cancelled
  · rw [keptEnd, nextCursor, endValue]
    omega
  · rw [cancelled]
    change 0 - _ < _
    omega

/-- The real repair of a selected data plan returns the aligned packet origins. -/
theorem sent_path_retry_packet_origin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    {textBound : Nat}
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    (room : row.send.max.val - row.send.una.val ≤ 2147483647)
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val) (sent : SentRepairRun eR eM row plan tracked) :
    PacketReplacementOrigin law row.flight tracked plan.seq.val (plan.seq.val + plan.text.val) := by
  obtain ⟨end_, endOk, repair⟩ := sent_path_retry_native_repair noResend chosen positive sent
  have endValue : end_.val = plan.seq.val + plan.text.val := Library.add_val endOk
  have selected := plan_path_retry_data_in_packet wf maxInRange chosen positive
  rw [← endValue] at selected ⊢
  exact flight_repaired_packet_origin wf maxInRange room (by omega) selected repair

/-- A payload repair removes byte positions ahead of any pending FIN. -/
theorem sent_path_retry_consumes_work {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val) (sent : SentRepairRun eR eM row plan tracked) :
    flightRetryWork tracked < flightRetryWork row.flight := by
  have bytes := sent_path_retry_consumes_range noResend chosen positive sent
  cases oldFin : row.flight.retry_fin <;> cases newFin : tracked.retry_fin <;>
    simp only [flightRetryWork_data_eq, flightRetryWork_with_fin_eq, oldFin, newFin] <;> omega

theorem flight_retransmitted_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una : U64}
    (h : flight.Flight.retransmitted eR eM f start «end» una = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = f.retry_at) ∨ out.retry_end = 0#u64 := by
  match (flight_retransmitted_effect eR eM f start «end» una out).mp h with
  | .empty .. => exact Or.inl ⟨rfl, rfl⟩
  | .zero_cap (cancel_ok := hcan) .. =>
    rw [flight_cancel_retry_eq, Result.ok.injEq] at hcan
    rw [← hcan]; exact Or.inr rfl
  | .replaced (cap_step := hc) (discard_ok := hd) (replace_ok := hrep) .. =>
    obtain ⟨hce, hca, _⟩ := hc.retry_fields
    obtain ⟨hde, hda, _⟩ := discard_acked_retry_fields hd
    rcases flight_replace_groups_retry_fields hrep with ⟨h1, h2⟩ | h0
    · exact Or.inl ⟨h1.trans (hde.trans hce), h2.trans (hda.trans hca)⟩
    · exact Or.inr h0

theorem flight_record_packet_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una plen : U64}
    (h : flight.Flight.record_packet eR eM f start «end» una plen = ok out) :
    FlightRetryFields f out := by
  match (flight_record_packet_effect eR eM f start «end» una plen out).mp h with
  | .extend .. => exact ⟨rfl, rfl, rfl⟩
  | .append (append_ok := happ) .. =>
    match (flight_append_group_effect eR eM f start «end» plen una out).mp happ with
    | .full (cap_step := capacity) (discard_ok := discard) ..
    | .into_empty (cap_step := capacity) (discard_ok := discard) ..
    | .no_arena (cap_step := capacity) (discard_ok := discard) ..
    | .spilled (cap_step := capacity) (discard_ok := discard) .. =>
      have kept := capacity.retry_fields.trans (discard_acked_retry_fields discard)
      exact ⟨kept.upper, kept.cursor, kept.fin⟩

theorem flight_record_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una : U64}
    (h : flight.Flight.record eR eM f start «end» una = ok out) :
    FlightRetryFields f out := by
  match (flight_record_effect eR eM f start «end» una out).mp h with
  | .small .. => exact ⟨rfl, rfl, rfl⟩
  | .kept (record_ok := hrec) .. => exact flight_record_packet_retry_fields hrec

/-- The data history written after a send keeps the path repair work. -/
theorem sent_flight_record_keeps_work {B E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row midway : conn.Conn B E} {plan : output.Plan} {dataEnd endSeq : U64} {f : flight.Flight E}
    (run : SentFlightRecordRun eR eM row midway plan dataEnd endSeq f) :
    flightRetryWork f = flightRetryWork midway.flight := by
  have reads : FlightRetryFields midway.flight f := by
    match run with
    | .no_advance .. | .small_text .. => exact ⟨rfl, rfl, rfl⟩
    | .record_packet (rec_ok := record) .. => exact flight_record_packet_retry_fields record
    | .record_overlap (rec_ok := record) .. => exact flight_record_retry_fields record
  exact flightRetryWork_congr reads.upper reads.cursor reads.fin

end TcpLayerFlight
