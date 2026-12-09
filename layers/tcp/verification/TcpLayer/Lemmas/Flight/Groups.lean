import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Flight.Mutate
import Library

/-! # Group-origin and oversized-witness lemmas for `flight.Flight`

Connects the native `Flight` query (`oversized`, `next_path_retry_hole`,
`plan_path_retry`) and mutation (`begin_retry`, `acknowledge`, `record`,
`repaired`, `retransmitted`) effects to the logical group sequence
`flightGroupAt`. The group sequence tracks the packet boundaries needed for
RFC 1191 section 6.4 delayed PMTU retry. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv
open Library (ok_inj)

set_option autoImplicit false

namespace TcpLayerFlight

/-- A range contained in one packet interval of a stored group. -/
def PacketGroupContains (group : Nat × Nat × Nat) (lo hi : Nat) : Prop :=
  ∃ packetStart, group.1 ≤ packetStart ∧ group.2.2 ∣ (packetStart - group.1) ∧
    packetStart ≤ lo ∧ hi ≤ packetStart + group.2.2

theorem PacketGroupContains.packet_end_bound {group : Nat × Nat × Nat}
    {lo hi base finish : Nat} (contains : PacketGroupContains group lo hi)
    (baseGe : group.1 ≤ base) (align : group.2.2 ∣ (base - group.1))
    (width : finish - base = group.2.2) (containsStart : lo < finish) (nonempty : base < finish) :
    hi ≤ finish := by
  obtain ⟨source, sourceGe, sourceAligned, _, ends⟩ := contains
  obtain ⟨sourceCount, sourceDistance⟩ := sourceAligned
  obtain ⟨foundCount, foundDistance⟩ := align
  have before : source ≤ base := by
    by_contra! beyond
    have order : foundCount < sourceCount := by
      by_contra! reverseOrder
      have distance := Nat.mul_le_mul_left group.2.2 reverseOrder
      omega
    have separated := Nat.mul_le_mul_left group.2.2 (Nat.succ_le_of_lt order)
    rw [Nat.mul_succ] at separated
    omega
  omega

/-- The interval selected for repair belongs to a group present in flight. -/
def FlightContainsPacket {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (stored : flight.Flight E) (start finish : Nat) : Prop :=
  ∃ i, i < stored.len.val ∧
    let group := flightGroupAt law stored i
    group.1 ≤ start ∧ finish ≤ group.2.1 ∧ PacketGroupContains group start finish

/-- An oversized packet returned by `Flight::oversized` lies within some active
group `g = flightGroupAt lw f i` that is either wider than `mss` or contains
`pending_packet_end` at or past `pkt.end`. -/
theorem flight_oversized_packet_witness {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    {from_ una_ mss : U64} {pkt : assemble.Run}
    (h : flight.Flight.oversized eR eM f from_ una_ mss = ok (some pkt)) :
    ∃ i, i < f.len.val ∧
      let g := flightGroupAt lw f i
      g.1 ≤ pkt.start.val ∧ pkt.end.val ≤ g.2.1 ∧ pkt.end.val ≤ f.retry_end.val ∧
      una_.val ≤ pkt.start.val ∧ from_.val ≤ pkt.start.val ∧ pkt.start.val < pkt.end.val ∧
      (mss.val < g.2.2 ∨
        (f.pending_packet_end.val ≠ 0 ∧
         g.1 < f.pending_packet_end.val ∧ f.pending_packet_end.val ≤ g.2.1 ∧
         pkt.end.val ≤ f.pending_packet_end.val)) ∧
      PacketGroupContains g pkt.start.val pkt.end.val := by
  have hrun := (flight_oversized_effect eR eM f from_ una_ mss (some pkt)).mp h
  match hrun with
  | .mk (cursor := cursor) (offset := off0) (cursor_ok := hcur) (first_ok := hfirst)
      (loop_run := hloop) =>
    have hcurv : cursor.val = max from_.val una_.val := by
      have h1 := max64_eq from_ una_
      rw [h1] at hcur; cases ok_inj hcur; exact greater_val from_ una_
    obtain ⟨off0', hfirst', hoff0_le, _, hoff0_gt⟩ := flight_first_after_total hwf hlim cursor
    rw [hfirst'] at hfirst; cases ok_inj hfirst
    have hinv : ∀ {off : Usize} {out : Option assemble.Run},
        Loop.LoopWhile (OversizedStep eR eM f una_ mss cursor)
          (OversizedDone eR eM f una_ mss cursor) off out →
        (∀ j, off.val ≤ j → j < f.len.val → cursor.val < (flightGroupAt lw f j).2.1) →
        ∀ p, out = some p →
        ∃ i, i < f.len.val ∧
          let g := flightGroupAt lw f i
          g.1 ≤ p.start.val ∧ p.end.val ≤ g.2.1 ∧ p.end.val ≤ f.retry_end.val ∧
          una_.val ≤ p.start.val ∧ from_.val ≤ p.start.val ∧ p.start.val < p.end.val ∧
          (mss.val < g.2.2 ∨
            (f.pending_packet_end.val ≠ 0 ∧
             g.1 < f.pending_packet_end.val ∧ f.pending_packet_end.val ≤ g.2.1 ∧
             p.end.val ≤ f.pending_packet_end.val)) ∧
          PacketGroupContains g p.start.val p.end.val := by
      intro off out hw
      induction hw with
      | done hdone =>
        intro hgt p hp
        cases hdone with
        | past_end => cases hp
        | past_retry => cases hp
        | @hit_first_oversized original originalPacket _ _ originalLen _ lt group_ok packet_ok
            end_ok start_ok gt_cursor gt_start sub_ok over out_start_ok =>
          cases hp
          have hltv : _ < f.len.val := lt
          obtain ⟨g, hgrp, hgv⟩ := flight_group_total hwf hlim _ hltv
          rw [hgrp] at group_ok
          have groupEq := (ok_inj group_ok).symm
          subst original
          have hgw := hwf.groups_wf _ hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, _, _⟩ := hgw
          have hcur_lt_g : cursor.val < g.end.val := by
            have := hgt _ (le_refl _) hltv; rw [← hgv] at this; exact this
          obtain ⟨pk, hpk, hpk_ge, hpk_lt, hpk_end, hpk_len, hpk_align, _, _⟩ :=
            packet_run_packet_total g cursor hplen_pos hplen_le hgs_lt hdiv_len (by omega) hcur_lt_g
          rw [hpk] at packet_ok
          have packetEq := (ok_inj packet_ok).symm
          subst originalPacket
          rw [min64_eq] at end_ok; cases ok_inj end_ok
          rw [max64_eq] at start_ok; cases ok_inj start_ok
          rw [max64_eq] at out_start_ok; cases ok_inj out_start_ok
          have henv := lesser_val pk.end f.retry_end
          have hstv := greater_val pk.start una_
          have hostv := greater_val (greater pk.start una_) cursor
          obtain ⟨width, widthOk, widthVal⟩ := Library.sub_ok (lesser pk.end f.retry_end)
            (greater pk.start una_) (by
              change ¬ (lesser pk.end f.retry_end).val ≤ (greater pk.start una_).val at gt_start
              omega)
          rw [widthOk] at sub_ok
          have widthEq : originalLen = width := (ok_inj sub_ok).symm
          subst originalLen
          have hoverv : mss.val < width.val := over
          have hgc : ¬ (lesser pk.end f.retry_end).val ≤ cursor.val := gt_cursor
          have hgs : ¬ (lesser pk.end f.retry_end).val ≤ (greater pk.start una_).val := gt_start
          refine ⟨_, hltv, ?_⟩
          rw [← hgv]; dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega),
            pk.start.val, hpk_ge, hpk_align, by omega, by
              change (lesser pk.end f.retry_end).val ≤ pk.start.val + g.packet_len.val
              omega⟩
        | @hit_first_pending original originalPacket _ _ _ _ lt group_ok packet_ok
            end_ok start_ok gt_cursor gt_start _ _ pending out_start_ok =>
          cases hp
          have hltv : _ < f.len.val := lt
          obtain ⟨g, hgrp, hgv⟩ := flight_group_total hwf hlim _ hltv
          rw [hgrp] at group_ok
          have groupEq := (ok_inj group_ok).symm
          subst original
          have hgw := hwf.groups_wf _ hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, _, _⟩ := hgw
          have hcur_lt_g : cursor.val < g.end.val := by
            have := hgt _ (le_refl _) hltv; rw [← hgv] at this; exact this
          obtain ⟨pk, hpk, hpk_ge, hpk_lt, hpk_end, hpk_len, hpk_align, _, _⟩ :=
            packet_run_packet_total g cursor hplen_pos hplen_le hgs_lt hdiv_len (by omega) hcur_lt_g
          rw [hpk] at packet_ok
          have packetEq := (ok_inj packet_ok).symm
          subst originalPacket
          rw [min64_eq] at end_ok; cases ok_inj end_ok
          rw [max64_eq] at start_ok; cases ok_inj start_ok
          rw [max64_eq] at out_start_ok; cases ok_inj out_start_ok
          have henv := lesser_val pk.end f.retry_end
          have hstv := greater_val pk.start una_
          have hostv := greater_val (greater pk.start una_) cursor
          have hgc : ¬ (lesser pk.end f.retry_end).val ≤ cursor.val := gt_cursor
          have hgs : ¬ (lesser pk.end f.retry_end).val ≤ (greater pk.start una_).val := gt_start
          have hpendv : pk.end.val = f.pending_packet_end.val := congrArg UScalar.val pending
          refine ⟨_, hltv, ?_⟩
          rw [← hgv]; dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            Or.inr ⟨by omega, by omega, by omega, by omega⟩,
            pk.start.val, hpk_ge, hpk_align, by omega, by
              change (lesser pk.end f.retry_end).val ≤ pk.start.val + g.packet_len.val
              omega⟩
        | @hit_next_oversized original originalPacket _ _ _ nextHi _ _ lt group_ok
            packet_ok end_ok _ gt_cursor _ _ _ _ has_next next_hi_ok next_cap_ok next_end_ok next_over =>
          cases hp
          have hltv : _ < f.len.val := lt
          obtain ⟨g, hgrp, hgv⟩ := flight_group_total hwf hlim _ hltv
          rw [hgrp] at group_ok
          have groupEq := (ok_inj group_ok).symm
          subst original
          have hgw := hwf.groups_wf _ hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, _, _⟩ := hgw
          have hcur_lt_g : cursor.val < g.end.val := by
            have := hgt _ (le_refl _) hltv; rw [← hgv] at this; exact this
          obtain ⟨pk, hpk, hpk_ge, hpk_lt, hpk_end, hpk_len, hpk_align, _, _⟩ :=
            packet_run_packet_total g cursor hplen_pos hplen_le hgs_lt hdiv_len (by omega) hcur_lt_g
          rw [hpk] at packet_ok
          have packetEq := (ok_inj packet_ok).symm
          subst originalPacket
          rw [min64_eq] at end_ok; cases ok_inj end_ok
          have henv := lesser_val pk.end f.retry_end
          have hgc : ¬ (lesser pk.end f.retry_end).val ≤ cursor.val := gt_cursor
          have hlim64 : seq.LIMIT.val + 1073741826 ≤ UScalar.max .U64 := by
            rw [seq.LIMIT_val, u64_max_eq]; omega
          obtain ⟨nhi, hnhi, hnhiv⟩ := Library.add_ok pk.end g.packet_len (by omega)
          rw [hnhi] at next_hi_ok
          have nextHiEq := (ok_inj next_hi_ok).symm
          subst nextHi
          rw [min64_eq] at next_cap_ok; cases ok_inj next_cap_ok
          rw [min64_eq] at next_end_ok; cases ok_inj next_end_ok
          have nextAligned : g.packet_len.val ∣ (pk.end.val - g.start.val) := by
            rw [show pk.end.val - g.start.val = (pk.start.val - g.start.val) + g.packet_len.val by omega]
            exact Nat.dvd_add hpk_align (Nat.dvd_refl _)
          have hncv := lesser_val nhi g.end
          have hnev := lesser_val (lesser nhi g.end) f.retry_end
          have hsatv := Library.u64_saturating_sub_val (lesser (lesser nhi g.end) f.retry_end) pk.end
          have hoverv : mss.val < (core.num.U64.saturating_sub
              (lesser (lesser nhi g.end) f.retry_end) pk.end).val := next_over
          refine ⟨_, hltv, ?_⟩
          rw [← hgv]; dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega),
            pk.end.val, by omega, nextAligned, Nat.le_refl _, by
              change (lesser (lesser nhi g.end) f.retry_end).val ≤ pk.end.val + g.packet_len.val
              omega⟩
        | @hit_next_pending original originalPacket _ _ _ nextHi _ _ lt group_ok
            packet_ok end_ok _ gt_cursor _ _ _ _ has_next next_hi_ok next_cap_ok next_end_ok _ next_gt next_pending =>
          cases hp
          have hltv : _ < f.len.val := lt
          obtain ⟨g, hgrp, hgv⟩ := flight_group_total hwf hlim _ hltv
          rw [hgrp] at group_ok
          have groupEq := (ok_inj group_ok).symm
          subst original
          have hgw := hwf.groups_wf _ hltv
          rw [← hgv] at hgw; dsimp only [PacketGroupWf] at hgw
          obtain ⟨hplen_pos, hplen_le, hgs_lt, hdiv_len, _, _⟩ := hgw
          have hcur_lt_g : cursor.val < g.end.val := by
            have := hgt _ (le_refl _) hltv; rw [← hgv] at this; exact this
          obtain ⟨pk, hpk, hpk_ge, hpk_lt, hpk_end, hpk_len, hpk_align, _, _⟩ :=
            packet_run_packet_total g cursor hplen_pos hplen_le hgs_lt hdiv_len (by omega) hcur_lt_g
          rw [hpk] at packet_ok
          have packetEq := (ok_inj packet_ok).symm
          subst originalPacket
          rw [min64_eq] at end_ok; cases ok_inj end_ok
          have henv := lesser_val pk.end f.retry_end
          have hgc : ¬ (lesser pk.end f.retry_end).val ≤ cursor.val := gt_cursor
          have hlim64 : seq.LIMIT.val + 1073741826 ≤ UScalar.max .U64 := by
            rw [seq.LIMIT_val, u64_max_eq]; omega
          obtain ⟨nhi, hnhi, hnhiv⟩ := Library.add_ok pk.end g.packet_len (by omega)
          rw [hnhi] at next_hi_ok
          have nextHiEq := (ok_inj next_hi_ok).symm
          subst nextHi
          rw [min64_eq] at next_cap_ok; cases ok_inj next_cap_ok
          rw [min64_eq] at next_end_ok; cases ok_inj next_end_ok
          have nextAligned : g.packet_len.val ∣ (pk.end.val - g.start.val) := by
            rw [show pk.end.val - g.start.val = (pk.start.val - g.start.val) + g.packet_len.val by omega]
            exact Nat.dvd_add hpk_align (Nat.dvd_refl _)
          have hncv := lesser_val nhi g.end
          have hnev := lesser_val (lesser nhi g.end) f.retry_end
          have hngtv : pk.end.val < (lesser (lesser nhi g.end) f.retry_end).val := next_gt
          have hpendv : (lesser (lesser nhi g.end) f.retry_end).val = f.pending_packet_end.val :=
            congrArg UScalar.val next_pending
          refine ⟨_, hltv, ?_⟩
          rw [← hgv]; dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            Or.inr ⟨by omega, by omega, by omega, by omega⟩,
            pk.end.val, by omega, nextAligned, Nat.le_refl _, by
              change (lesser (lesser nhi g.end) f.retry_end).val ≤ pk.end.val + g.packet_len.val
              omega⟩
      | @step offset nextOffset _ hstep _ ih =>
        intro hgt p hp
        apply ih _ p hp
        intro j hj hjl
        apply hgt j _ hjl
        cases hstep with
        | skip_last lt _ _ _ _ _ _ _ _ _ _ next_ok =>
          have hltv : _ < f.len.val := lt
          have hle_max : offset.val + (1#usize).val ≤ Usize.max := by
            have := usize_le_max f.len
            change offset.val + 1 ≤ Usize.max
            omega
          obtain ⟨next, nextOk, nextVal⟩ := Library.usize_add_ok offset 1#usize hle_max
          rw [nextOk] at next_ok
          have nextEq : next = nextOffset := ok_inj next_ok
          rw [← nextEq] at hj
          have : (1#usize).val = 1 := rfl
          omega
        | skip_next lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next_ok =>
          have hltv : _ < f.len.val := lt
          have hle_max : offset.val + (1#usize).val ≤ Usize.max := by
            have := usize_le_max f.len
            change offset.val + 1 ≤ Usize.max
            omega
          obtain ⟨next, nextOk, nextVal⟩ := Library.usize_add_ok offset 1#usize hle_max
          rw [nextOk] at next_ok
          have nextEq : next = nextOffset := ok_inj next_ok
          rw [← nextEq] at hj
          have : (1#usize).val = 1 := rfl
          omega
    exact hinv hloop hoff0_gt pkt rfl

/-- An oversized packet returned by `Flight::oversized` lies within some active
group `g = flightGroupAt lw f i` that is either wider than `mss` or contains
`pending_packet_end` at or past `pkt.end`. -/
theorem flight_oversized_witness {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    {from_ una_ mss : U64} {pkt : assemble.Run}
    (h : flight.Flight.oversized eR eM f from_ una_ mss = ok (some pkt)) :
    ∃ i, i < f.len.val ∧
      let g := flightGroupAt lw f i
      g.1 ≤ pkt.start.val ∧ pkt.end.val ≤ g.2.1 ∧ pkt.end.val ≤ f.retry_end.val ∧
      una_.val ≤ pkt.start.val ∧ from_.val ≤ pkt.start.val ∧ pkt.start.val < pkt.end.val ∧
      (mss.val < g.2.2 ∨
        (f.pending_packet_end.val ≠ 0 ∧
         g.1 < f.pending_packet_end.val ∧ f.pending_packet_end.val ≤ g.2.1 ∧
         pkt.end.val ≤ f.pending_packet_end.val)) := by
  obtain ⟨i, present, groupStart, groupEnd, retryEnd, unaBound, cursorBound, nonempty, eligible, _⟩ :=
    flight_oversized_packet_witness hwf hlim h
  exact ⟨i, present, groupStart, groupEnd, retryEnd, unaBound, cursorBound, nonempty, eligible⟩


/-- A planned data retry remains within the packet the actual oversized query selected. -/
theorem plan_path_retry_data_in_packet {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {plan : output.Plan}
    {textBound : Nat}
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    (native : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val) :
    FlightContainsPacket law row.flight plan.seq.val (plan.seq.val + plan.text.val) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, source⟩ := plan_path_retry_retry_source native positive
  obtain ⟨cursor, packet, oversized, first, last⟩ := source
  obtain ⟨i, present, lower, upper, _, _, _, _, _, packetRange⟩ :=
    flight_oversized_packet_witness wf maxInRange oversized
  obtain ⟨packetStart, startInGroup, aligned, startInPacket, endInPacket⟩ := packetRange
  exact ⟨i, present, lower.trans first, last.trans upper,
    packetStart, startInGroup, aligned, startInPacket.trans first, last.trans endInPacket⟩

/-- A hole `(start, end_)` returned by `output::next_path_retry_hole` lies
within an oversized (or pending-suffix) group of `f` and below `f.retry_end`. -/
theorem next_path_retry_hole_witness {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} {sacked : assemble.Runs E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    {una_ edge mss start end_ : U64}
    (h : output.next_path_retry_hole eR eM f sacked una_ edge mss = ok (some (start, end_))) :
    ∃ i, i < f.len.val ∧
      let g := flightGroupAt lw f i
      f.retry_end.val ≠ 0 ∧
      una_.val ≤ start.val ∧ f.retry_at.val ≤ start.val ∧
      g.1 ≤ start.val ∧ start.val < end_.val ∧
      end_.val ≤ g.2.1 ∧ end_.val ≤ f.retry_end.val ∧ end_.val ≤ edge.val ∧
      (mss.val < g.2.2 ∨
        (f.pending_packet_end.val ≠ 0 ∧
         g.1 < f.pending_packet_end.val ∧ f.pending_packet_end.val ≤ g.2.1 ∧
         end_.val ≤ f.pending_packet_end.val)) := by
  have hrun := (next_path_retry_hole_effect eR eM f sacked una_ edge mss (some (start, end_))).mp h
  match hrun with
  | .mk (cursor := cur0) (retry_at_ok := hrat) (loop_run := hloop) =>
    rw [flight_retry_at_eq] at hrat; cases ok_inj hrat
    have hinv : ∀ {st : PathRetryHoleState} {out : Option (U64 × U64)},
        Loop.LoopWhile (PathRetryHoleStep eR eM f sacked una_ edge mss) PathRetryHoleDone st out →
        f.retry_at.val ≤ st.1.val → st.2.2 = none →
        out = some (start, end_) →
        ∃ i, i < f.len.val ∧
          let g := flightGroupAt lw f i
          f.retry_end.val ≠ 0 ∧
          una_.val ≤ start.val ∧ f.retry_at.val ≤ start.val ∧
          g.1 ≤ start.val ∧ start.val < end_.val ∧
          end_.val ≤ g.2.1 ∧ end_.val ≤ f.retry_end.val ∧ end_.val ≤ edge.val ∧
          (mss.val < g.2.2 ∨
            (f.pending_packet_end.val ≠ 0 ∧
             g.1 < f.pending_packet_end.val ∧ f.pending_packet_end.val ≤ g.2.1 ∧
             end_.val ≤ f.pending_packet_end.val)) := by
      intro st out hw
      induction hw with
      | done hdone =>
        intro _ hnone hout
        cases hdone
        dsimp only at hnone
        rw [hnone] at hout; cases hout
      | @step _ _ result hstep hrest ih =>
        intro hcur_ge hnone hout
        cases hstep with
        | no_packet _ =>
          exact ih hcur_ge hnone hout
        | @hit _ _ hitStart hitEnd _ packet oversized_some min_ok hole_ok non_empty =>
          have hres : result = some (hitStart, hitEnd) := by
            cases hrest with
            | done hdone => cases hdone; rfl
            | step hstep2 _ => cases hstep2
          have hitEq := hres.symm.trans hout
          cases hitEq
          rw [min64_eq] at min_ok; cases ok_inj min_ok
          have hlimv := lesser_val packet.end edge
          dsimp only at hcur_ge
          obtain ⟨hs_ge, he_le⟩ := runs_first_hole_pure_bounds hole_ok non_empty
          obtain ⟨groupIndex, groupInRange, groupStart, groupEnd, retryEnd, afterUna,
            afterCursor, nonemptyPacket, eligible⟩ := flight_oversized_witness hwf hlim oversized_some
          have hltv : start.val < end_.val := non_empty
          refine ⟨groupIndex, groupInRange, by omega, by omega, by omega, by omega, hltv,
            by omega, by omega, by omega, ?_⟩
          rcases eligible with hm | ⟨hp0, hp1, hp2, hp3⟩
          · exact Or.inl hm
          · exact Or.inr ⟨hp0, hp1, hp2, by omega⟩
        | skip oversized_some _ _ _ =>
          have oversized := flight_oversized_witness hwf hlim oversized_some
          obtain ⟨_groupIndex, _groupInRange, _groupStart, _groupEnd, _retryEnd, _afterUna,
            afterCursor, nonemptyPacket, _eligible⟩ := oversized
          apply ih _ hnone hout
          dsimp only at hcur_ge ⊢
          omega
    exact hinv hloop (le_refl _) rfl rfl

/-- A segment planned by `Conn::plan_path_retry` lies within an oversized (or
pending-suffix) group of `c.flight` and below `c.flight.retry_end`. -/
theorem plan_path_retry_witness {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw c.flight iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    {pl : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM c = ok (some pl))
    (positive : 0 < pl.text.val) :
    ∃ i, i < c.flight.len.val ∧
      let g := flightGroupAt lw c.flight i
      c.flight.retry_end.val ≠ 0 ∧
      c.incarnation.send.una.val ≤ pl.seq.val ∧
      c.flight.retry_at.val ≤ pl.seq.val ∧
      g.1 ≤ pl.seq.val ∧ 0 < pl.text.val ∧
      pl.seq.val + pl.text.val ≤ g.2.1 ∧
      pl.seq.val + pl.text.val ≤ c.flight.retry_end.val ∧
      (c.incarnation.agreed.send_mss.val < g.2.2 ∨
        (c.flight.pending_packet_end.val ≠ 0 ∧
         g.1 < c.flight.pending_packet_end.val ∧ c.flight.pending_packet_end.val ≤ g.2.1 ∧
         pl.seq.val + pl.text.val ≤ c.flight.pending_packet_end.val)) := by
  have hrun := (plan_path_retry_effect bR bM eR eM c (some pl)).mp h
  match hrun with
  | .no_hole (fin_plan := selected) .. =>
    obtain ⟨_, _, rfl, _⟩ := path_retry_fin_only_some selected
    exact (Nat.lt_irrefl 0 positive).elim
  | .planned (span := span) (held := held) (dmss := dmss) (hole_some := hhole)
      (sub_ok := hsub) (avail_ok := hav)
      (min_ok := hmin) (text_pos := hpos) (plan_ok := hpl) .. =>
    obtain ⟨i, hi, hne0, hu, hrat, hg1, hst_lt, hg2, hre, _, hwhy⟩ :=
      next_path_retry_hole_witness hwf hlim hhole
    obtain ⟨planStart, planText⟩ := plan_again_fields bR bM eR eM hpl
    simp only [path_retry_data_seq, path_retry_data_text, planStart, planText]
    obtain ⟨sp, hsp, hspv⟩ := Library.sub_ok _ _ (Nat.le_of_lt hst_lt)
    rw [hsp] at hsub
    have spanEq := (ok_inj hsub).symm
    subst span
    rw [min64_eq] at hav; cases ok_inj hav
    rw [min64_eq] at hmin; cases ok_inj hmin
    have havv := lesser_val sp held
    have htv := lesser_val (lesser sp held) dmss
    have hposv : 0 < (lesser (lesser sp held) dmss).val := by
      by_contra h0
      apply hpos
      apply UScalar.eq_of_val_eq
      change _ = 0
      omega
    refine ⟨i, hi, hne0, hu, hrat, hg1, hposv, by omega, by omega, ?_⟩
    rcases hwhy with hm | ⟨hp0, hp1, hp2, hp3⟩
    · exact Or.inl hm
    · exact Or.inr ⟨hp0, hp1, hp2, by omega⟩

/-- Group origin for `Flight::begin_retry`. -/
theorem flight_begin_retry_origin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f f' : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    {una_ max_ mss : U64} {retryFin : Bool}
    (h : flight.Flight.begin_retry eR eM f una_ max_ mss retryFin = ok f') :
    (∀ i, i < f'.len.val → ∃ k, k < f.len.val ∧ flightGroupAt lw f' i = flightGroupAt lw f k) ∧
    ((f'.retry_end = 0#u64 ∧ f'.pending_packet_end = 0#u64) ∨
     (f'.retry_at = una_ ∧ f'.retry_end = max_ ∧ f'.pending_packet_end = f.pending_packet_end)) := by
  obtain ⟨f1, hdisc, _, _, _, _, _, hpend1, hlen1, hgrp1⟩ :=
    flight_discard_acked_groups_total hwf (Nat.le_of_lt hlim) una_
  match (flight_begin_retry_effect eR eM f una_ max_ mss retryFin f').mp h with
  | .none_oversized (discard_ok := hd) (cancel_ok := hcan) .. =>
    rw [hdisc] at hd; cases ok_inj hd
    rw [flight_cancel_retry_eq] at hcan; cases ok_inj hcan
    refine ⟨fun i hi => ⟨f.len.val - f1.len.val + i, by change i < f1.len.val at hi; omega, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa [flightGroupAt] using hgrp1 i hi
  | .active (discard_ok := hd) .. | .fin (discard_ok := hd) .. =>
    rw [hdisc] at hd; cases ok_inj hd
    refine ⟨fun i hi => ⟨f.len.val - f1.len.val + i, by change i < f1.len.val at hi; omega, ?_⟩,
      Or.inr ⟨rfl, rfl, hpend1⟩⟩
    simpa [flightGroupAt] using hgrp1 i hi

/-- The packet groups and FIN length still present after an ACK. -/
structure FlightAcknowledgeOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (una : U64) : Prop where
  groups : ∀ i, i < after.len.val → ∃ k, k < before.len.val ∧
    flightGroupAt law after i = flightGroupAt law before k
  retry :
    (after = before ∧ before.retry_end = 0#u64) ∨
    (after.retry_end = 0#u64 ∧ after.pending_packet_end = 0#u64) ∨
    (after.retry_end = before.retry_end ∧ after.retry_at.val = max before.retry_at.val una.val ∧
      (after.pending_packet_end = 0#u64 ∨
       (una.val < before.pending_packet_end.val ∧ after.pending_packet_end = before.pending_packet_end)))
  finLength : after.fin_packet_len = before.fin_packet_len

/-- Group origin for `Flight::acknowledge`. -/
theorem flight_acknowledge_origin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f f' : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound ≤ seq.LIMIT.val)
    {una_ : U64} {active : Bool}
    (h : flight.Flight.acknowledge eR eM f una_ = ok (active, f')) :
    FlightAcknowledgeOrigin lw f f' una_ := by
  match (flight_acknowledge_effect eR eM f una_ (active, f')).mp h with
  | .inactive (has_retry_ok := hhr) =>
    rw [flight_has_retry_eq] at hhr
    have h0 : f.retry_end = 0#u64 := bne_eq_false_iff_eq.mp (ok_inj hhr)
    exact ⟨fun i hi => ⟨i, hi, rfl⟩, Or.inl ⟨rfl, h0⟩, rfl⟩
  | .active (retry_ok := har) .. =>
    obtain ⟨f1, hdisc, _, _, _, hrat1, hre1, hpend1, hlen1, hgrp1⟩ :=
      flight_discard_acked_groups_total hwf hlim una_
    have finLength := flight_discard_acked_groups_fin_length hdisc
    match (flight_acknowledge_retry_effect eR eM f una_ (active, f')).mp har with
    | .empty (discard_ok := hd) (cancel_ok := hcan) .. =>
      rw [hdisc] at hd; cases ok_inj hd
      rw [flight_cancel_retry_eq] at hcan; cases ok_inj hcan
      refine ⟨fun i hi => ⟨f.len.val - f1.len.val + i, by change i < f1.len.val at hi; omega, ?_⟩,
        Or.inr (Or.inl ⟨rfl, rfl⟩), finLength⟩
      simpa [flightGroupAt] using hgrp1 i hi
    | .past_end (discard_ok := hd) (cancel_ok := hcan) .. =>
      rw [hdisc] at hd; cases ok_inj hd
      rw [flight_cancel_retry_eq] at hcan; cases ok_inj hcan
      refine ⟨fun i hi => ⟨f.len.val - f1.len.val + i, by change i < f1.len.val at hi; omega, ?_⟩,
        Or.inr (Or.inl ⟨rfl, rfl⟩), finLength⟩
      simpa [flightGroupAt] using hgrp1 i hi
    | .active_clear_pending (discard_ok := hd) (max_ok := hmax) .. =>
      rw [hdisc] at hd; cases ok_inj hd
      rw [max64_eq] at hmax; cases ok_inj hmax
      refine ⟨fun i hi => ⟨f.len.val - f1.len.val + i, by change i < f1.len.val at hi; omega, ?_⟩,
        Or.inr (Or.inr ⟨hre1, by rw [greater_val, hrat1], Or.inl rfl⟩), finLength⟩
      simpa [flightGroupAt] using hgrp1 i hi
    | .active_keep_pending (discard_ok := hd) (max_ok := hmax) (pending_live := hkp) .. =>
      rw [hdisc] at hd; cases ok_inj hd
      rw [max64_eq] at hmax; cases ok_inj hmax
      have hgt : una_.val < f.pending_packet_end.val := by
        rw [hpend1] at hkp; change ¬ f.pending_packet_end.val ≤ una_.val at hkp; omega
      refine ⟨fun i hi => ⟨f.len.val - f1.len.val + i, by change i < f1.len.val at hi; omega, ?_⟩,
        Or.inr (Or.inr ⟨hre1, by rw [greater_val, hrat1], Or.inr ⟨hgt, hpend1⟩⟩), finLength⟩
      simpa [flightGroupAt] using hgrp1 i hi

end TcpLayerFlight
