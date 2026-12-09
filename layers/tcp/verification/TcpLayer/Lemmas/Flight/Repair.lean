import TcpLayer.Lemmas.Flight.Replace
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.Lemmas.Flight.Cut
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

Both also say where the groups of the new table come from (`CutOrigin`,
`RepairedCut`).

All proofs read translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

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
      PacketReplacementOrigin lw f f' repaired.start.val repaired.end.val ∧
      (repaired.start.val < repaired.end.val →
        CutOrigin lw f f' repaired.start.val repaired.end.val) ∧
      ((f'.pending_packet_end = f.pending_packet_end ∧ f'.retry_end = f.retry_end) ∨
        (f'.pending_packet_end = 0#u64 ∧ f'.retry_end = 0#u64)) := by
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
    (.mk hkept_ok hpt_step hsent hpend hafter hrep), hwf', ?_, ?_, ?_⟩
  · intro i pos present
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
  · intro positive i present
    have groupStart : (flightGroupAt lw f offset.val).1 = group.start.val := by rw [← hgrp_eq]
    have groupEnd : (flightGroupAt lw f offset.val).2.1 = group.end.val := by rw [← hgrp_eq]
    have groupLen : (flightGroupAt lw f offset.val).2.2 = group.packet_len.val := by rw [← hgrp_eq]
    rcases origin with ⟨empty, _, _⟩ | ⟨_, _, _, groups⟩
    · omega
    rcases groups i present with ⟨old, side, trimmed, sameEnd, sameSize⟩ |
        ⟨part, member, trimmed, sameEnd, sameSize⟩
    · have none : (flightGroupAt lw f old).2.1 - (flightGroupAt lw f' i).2.1 = 0 := by omega
      rcases side with prior | ⟨later, oldIndex⟩
      · have sorted := hwf.groups_sorted old offset.val prior hoff_lt
        exact Or.inl ⟨old, by omega, trimmed, by omega, sameSize,
          by rw [none]; exact Nat.dvd_zero _, Or.inl (by omega)⟩
      · have sorted := hwf.groups_sorted offset.val old (by omega) oldIndex
        exact Or.inl ⟨old, oldIndex, trimmed, by omega, sameSize,
          by rw [none]; exact Nat.dvd_zero _, Or.inr (by omega)⟩
    · have boundary : (flightGroupAt lw f offset.val).2.2 ∣
          ((flightGroupAt lw f offset.val).2.1 - packet.end.val) := by
        rw [groupLen, groupEnd]; exact hpkt_divr
      rcases hmem_case part member with ⟨samePart, _⟩ | ⟨samePart, presentPrefix⟩ |
          ⟨samePart, presentSent⟩ | ⟨samePart, _⟩ | ⟨samePart, _⟩
      all_goals subst part
      · dsimp only [p0] at trimmed sameEnd sameSize
        refine Or.inl ⟨offset.val, hoff_lt, by omega, by omega, by omega, ?_, Or.inl (by omega)⟩
        have split : (flightGroupAt lw f offset.val).2.1 - (flightGroupAt lw f' i).2.1 =
            (group.end.val - packet.end.val) + group.packet_len.val := by omega
        rw [split, groupLen]
        exact Nat.dvd_add hpkt_divr (Nat.dvd_refl _)
      · obtain ⟨prefixStart, prefixEnd, _, prefixWf⟩ := hpt_pos presentPrefix
        have prefixLength : prefix_tail.packet_len.val ≤ prefix_tail.end.val - prefix_tail.start.val := by
          obtain ⟨_, _, _, divisor, _, _⟩ := prefixWf
          exact Nat.le_of_dvd (by omega) divisor
        rw [prefixStart] at trimmed prefixLength
        rw [prefixEnd] at sameEnd prefixLength
        exact Or.inr (Or.inl ⟨offset.val, packet.start.val, packet.end.val, hoff_lt, by omega,
          by omega, by omega, by omega, by omega, boundary, by omega, Or.inr ⟨by omega, by omega⟩⟩)
      · obtain ⟨sentStart, sentEnd, sentWf⟩ := hsent_pos presentSent
        have sentLength : sent.packet_len.val ≤ sent.end.val - sent.start.val := by
          obtain ⟨_, _, _, divisor, _, _⟩ := sentWf
          exact Nat.le_of_dvd (by omega) divisor
        rw [sentStart] at trimmed sentLength
        rw [sentEnd] at sameEnd sentLength
        exact Or.inr (Or.inr (Or.inl ⟨trimmed, by omega, by omega⟩))
      · dsimp only [p3] at trimmed sameEnd sameSize
        exact Or.inr (Or.inl ⟨offset.val, packet.start.val, packet.end.val, hoff_lt, by omega,
          by omega, by omega, by omega, by omega, boundary, by omega, Or.inl ⟨by omega, by omega⟩⟩)
      · dsimp only [p4] at trimmed sameEnd sameSize
        have none : (flightGroupAt lw f offset.val).2.1 - (flightGroupAt lw f' i).2.1 = 0 := by omega
        exact Or.inl ⟨offset.val, hoff_lt, by omega, by omega, by omega,
          by rw [none]; exact Nat.dvd_zero _, Or.inr (by omega)⟩
  · rcases origin with ⟨_, stopped, cleared⟩ | ⟨_, running, same, _⟩
    · exact Or.inr ⟨cleared, stopped⟩
    · exact Or.inl ⟨same, running⟩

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
      (FlightContainsPacket lw f start.val end_.val → PacketReplacementOrigin lw f f' start.val end_.val) ∧
      (FlightContainsPacket lw f start.val end_.val → start.val < end_.val →
        RepairedCut lw f f' start.val end_.val) := by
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
      (FlightContainsPacket lw f start.val end_.val → PacketReplacementOrigin lw f f1 start.val end_.val) ∧
      (FlightContainsPacket lw f start.val end_.val → start.val < end_.val →
        RepairedCut lw f f1 start.val end_.val) := by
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
        have hpsv : pkt.start.val ≤ start.val := hps
        have hpev : end_.val ≤ pkt.end.val := hpe
        have groupOf : (group.start.val, group.end.val, group.packet_len.val) =
            flightGroupAt lw f offset.val := by simpa [flightGroupAt, f0] using hgv
        have g1 : (flightGroupAt lw f offset.val).1 = group.start.val := by rw [← groupOf]
        have g2 : (flightGroupAt lw f offset.val).2.1 = group.end.val := by rw [← groupOf]
        have g3 : (flightGroupAt lw f offset.val).2.2 = group.packet_len.val := by rw [← groupOf]
        have samePend : ∀ k, flightGroupAt lw f_pend k = flightGroupAt lw f k := fun k => by
          simp [flightGroupAt, f_pend]
        have repairedCut {f1 : flight.Flight E}
            (cut : CutOrigin lw f_pend f1 start.val end_.val)
            (mark : (f1.pending_packet_end = f_pend.pending_packet_end ∧
              f1.retry_end = f_pend.retry_end) ∨
              (f1.pending_packet_end = 0#u64 ∧ f1.retry_end = 0#u64)) :
            RepairedCut lw f f1 start.val end_.val := by
          refine ⟨?_, ?_, ?_⟩
          · intro i present
            have origin := cut i present
            simp only [samePend] at origin
            exact origin
          · rcases mark with ⟨kept, _⟩ | ⟨cleared, _⟩
            · by_cases whole : end_ = pkt.end
              · exact Or.inl (by rw [kept]; simp [f_pend, whole])
              · have differ : end_.val ≠ pkt.end.val := fun same => whole (UScalar.eq_of_val_eq same)
                refine Or.inr ⟨offset.val, pkt.start.val, pkt.end.val, hltv, ?_, by omega, by omega,
                  hpsv, by omega, by omega, ?_⟩
                · rw [kept]; simp [f_pend, whole]
                · rw [g3, g2]; exact hpkt_divr
            · exact Or.inl cleared
          · rcases mark with ⟨_, running⟩ | ⟨cleared, stopped⟩
            · exact Or.inl running
            · exact Or.inr ⟨stopped, cleared⟩
        by_cases hsh : start > pkt.start
        · obtain ⟨f1, hrep, hwf1, replaced, cutOf, markOf⟩ := flight_replace_packet_total hwf_pend hlim offset group pkt
            { start := start, «end» := end_ } una_ hroom hltv hgv_pend hpkt_ge hpkt_lt hpkt_le
            hpkt_len hpkt_divl hpkt_divr ⟨hps, hle, hpe⟩
          exact ⟨f1, .replace_shifted hlt hgrp hpkt hps hpe hsh hrep, hwf1, fun _ => replaced,
            fun _ positive => repairedCut (cutOf positive) markOf⟩
        · by_cases hltp : end_ < pkt.end
          · obtain ⟨f1, hrep, hwf1, replaced, cutOf, markOf⟩ := flight_replace_packet_total hwf_pend hlim offset group pkt
              { start := start, «end» := end_ } una_ hroom hltv hgv_pend hpkt_ge hpkt_lt hpkt_le
              hpkt_len hpkt_divl hpkt_divr ⟨hps, hle, hpe⟩
            exact ⟨f1, .replace_partial hlt hgrp hpkt hps hpe hsh hltp hrep, hwf1, fun _ => replaced,
            fun _ positive => repairedCut (cutOf positive) markOf⟩
          · obtain ⟨diff, hsub, _⟩ := Library.sub_ok end_ start hle
            have hmin := flight_smallest_mss_eq
            by_cases hsm : diff ≤ 16#u64
            · obtain ⟨f1, hrep, hwf1, replaced, cutOf, markOf⟩ := flight_replace_packet_total hwf_pend hlim offset group pkt
                { start := start, «end» := end_ } una_ hroom hltv hgv_pend hpkt_ge hpkt_lt hpkt_le
                hpkt_len hpkt_divl hpkt_divr ⟨hps, hle, hpe⟩
              exact ⟨f1, .replace_small hlt hgrp hpkt hps hpe hsh hltp hsub hmin hsm hrep, hwf1, fun _ => replaced,
            fun _ positive => repairedCut (cutOf positive) markOf⟩
            · refine ⟨f_pend, .keep_groups hlt hgrp hpkt hps hpe hsh hltp hsub hmin hsm, hwf_pend, ?_, ?_⟩
              · intro _ i pos inTable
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
              · intro _ _
                have starts : start.val = pkt.start.val := Nat.le_antisymm (Nat.le_of_not_gt hsh) hps
                have ends : end_.val = pkt.end.val := Nat.le_antisymm hpe (Nat.le_of_not_gt hltp)
                have cleared : f_pend.pending_packet_end = 0#u64 := by
                  simp [f_pend, UScalar.eq_of_val_eq ends]
                refine ⟨?_, Or.inl cleared, Or.inl rfl⟩
                intro i inTable
                rw [samePend i]
                by_cases selected : i = offset.val
                · subst i
                  exact Or.inr (Or.inr (Or.inr ⟨offset.val, hltv, rfl, by omega, by rw [cleared]; rfl⟩))
                · have none : (flightGroupAt lw f i).2.1 - (flightGroupAt lw f i).2.1 = 0 := Nat.sub_self _
                  rcases Nat.lt_or_gt_of_ne selected with prior | later
                  · have sorted := hwf.groups_sorted i offset.val prior hltv
                    exact Or.inl ⟨i, inTable, Nat.le_refl _, Nat.le_refl _, rfl,
                      by rw [none]; exact Nat.dvd_zero _, Or.inl (by omega)⟩
                  · have sorted := hwf.groups_sorted offset.val i later inTable
                    exact Or.inl ⟨i, inTable, Nat.le_refl _, Nat.le_refl _, rfl,
                      by rw [none]; exact Nat.dvd_zero _, Or.inr (by omega)⟩
      · have impossible (source : FlightContainsPacket lw f start.val end_.val)
            (strict : start.val < end_.val) : False := by
          obtain ⟨_, located⟩ := fromSource source strict
          have groupRead : (group.start.val, group.end.val, group.packet_len.val) =
              flightGroupAt lw f offset.val := by simpa [flightGroupAt, f0] using hgv
          rw [← groupRead] at located
          have contains := located
          obtain ⟨_, baseGe, _, beforeStart, _⟩ := located
          obtain ⟨baseLe, beforeEnd⟩ := packetBounds (baseGe.trans beforeStart)
          have fits := contains.packet_end_bound hpkt_ge hpkt_divl hpkt_len beforeEnd hpkt_lt
          exact hin ⟨baseLe, fits⟩
        refine ⟨f0, .outside_packet hlt hgrp hpkt hin, hwf0, ?_,
          fun source strict => (impossible source strict).elim⟩
        intro source
        by_cases strict : start.val < end_.val
        · exact (impossible source strict).elim
        · intro i pos present
          dsimp only
          intro low high
          exact Or.inr ⟨by omega, i, present, low, high, Nat.le_refl _⟩
    · refine ⟨f0, .past_end hlt, hwf0, ?_,
        fun source strict => (hlt (fromSource source strict).1).elim⟩
      intro source
      by_cases strict : start.val < end_.val
      · obtain ⟨present, _⟩ := fromSource source strict
        exact (hlt present).elim
      · intro i pos present
        dsimp only
        intro low high
        exact Or.inr ⟨by omega, i, present, low, high, Nat.le_refl _⟩
  obtain ⟨f1, hupd, hwf1, origin, cutOf⟩ := hupd_ex
  cases fin : f1.retry_fin with
  | true =>
    exact ⟨f1, (flight_repaired_effect eR eM f una_ start end_ mss f1).mpr
      (.fin hfirst hupd fin), hwf1, origin, cutOf⟩
  | false =>
    obtain ⟨o, hover, _⟩ := flight_oversized_total hwf1 hlim end_ una_ mss
    cases o with
    | none =>
      let f2 := flightCancelled f1
      exact ⟨f2, (flight_repaired_effect eR eM f una_ start end_ mss f2).mpr
        (.done hfirst hupd fin hover (flight_cancel_retry_eq f1)), hwf1.of_cancel_retry, origin,
        fun source positive => (cutOf source positive).cancelled⟩
    | some pkt =>
      exact ⟨f1, (flight_repaired_effect eR eM f una_ start end_ mss f1).mpr
        (.more hfirst hupd fin hover), hwf1, origin, cutOf⟩

theorem flight_repaired_packet_origin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {iss una maxBound textBound : Nat} {una_ start finish mss : U64}
    (wf : FlightWf law before iss una maxBound textBound) (range : maxBound < seq.LIMIT.val)
    (room : maxBound - una_.val ≤ 2147483647) (ordered : start.val ≤ finish.val)
    (selected : FlightContainsPacket law before start.val finish.val)
    (native : flight.Flight.repaired eR eM before una_ start finish mss = ok after) :
    PacketReplacementOrigin law before after start.val finish.val := by
  obtain ⟨result, actual, _, origin, _⟩ := flight_repaired_total wf range una_ start finish mss room ordered
  obtain rfl := Library.ok_inj (native.symm.trans actual)
  exact origin selected

/-- Where the groups and the pending mark come from after a path repair of
part or all of one stored packet. -/
theorem flight_repaired_cut {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {iss una maxBound textBound : Nat} {una_ start finish mss : U64}
    (wf : FlightWf law before iss una maxBound textBound) (range : maxBound < seq.LIMIT.val)
    (room : maxBound - una_.val ≤ 2147483647) (positive : start.val < finish.val)
    (selected : FlightContainsPacket law before start.val finish.val)
    (native : flight.Flight.repaired eR eM before una_ start finish mss = ok after) :
    RepairedCut law before after start.val finish.val := by
  obtain ⟨result, actual, _, _, cut⟩ :=
    flight_repaired_total wf range una_ start finish mss room positive.le
  obtain rfl := Library.ok_inj (native.symm.trans actual)
  exact cut selected positive

end TcpLayerFlight
