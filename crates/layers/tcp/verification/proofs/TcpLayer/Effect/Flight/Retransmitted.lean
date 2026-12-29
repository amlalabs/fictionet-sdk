import FictionetLayerTcp.Groups.flight_Flight_replace_groups
import TcpLayer.Effect.Flight.AppendGroup
import TcpLayer.Effect.Seq.Max64
import Library
import FictionetLayerTcp.Groups.flight_Flight_retransmitted

/-! # `Flight::retransmitted`, the one place proofs read it

Replaces tracked packet boundaries across `[start..end)` after a timer
retransmission, keeping unoverlapped prefix and suffix pieces on either side.

`flight_retransmitted_effect` states a run as `RetransmittedRun`. This is the
only file that unfolds `flight.Flight.retransmitted`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Prefix split step at `first` in `Flight::retransmitted`. -/
inductive RetransPrefix {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self2 : flight.Flight E) (first : Usize) (start : U64) :
    flight.PacketRun × flight.PacketRun → Prop
  | past_end (ge : ¬ first < self2.len) :
      RetransPrefix eR eM self2 first start (flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)
  | no_split {group : flight.PacketRun}
      (lt : first < self2.len)
      (group_ok : flight.Flight.group eR eM self2 first = ok group)
      (ge_start : ¬ group.start < start) :
      RetransPrefix eR eM self2 first start (flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)
  | split {group prefix_tail : flight.PacketRun} {packet : assemble.Run}
      (lt : first < self2.len)
      (group_ok : flight.Flight.group eR eM self2 first = ok group)
      (lt_start : group.start < start)
      (packet_ok : flight.PacketRun.packet group start = ok packet)
      (tail_ok : flight.PacketRun.single packet.start start = ok prefix_tail) :
      RetransPrefix eR eM self2 first start ({ group with «end» := packet.start }, prefix_tail)

/-- Suffix split step at `last` in `Flight::retransmitted`. -/
inductive RetransSuffix {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self2 : flight.Flight E) (last : Usize) («end» end1 : U64) :
    Usize × flight.PacketRun × flight.PacketRun → Prop
  | past_end (ge : ¬ last < self2.len) :
      RetransSuffix eR eM self2 last «end» end1 (last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)
  | no_split {group : flight.PacketRun}
      (lt : last < self2.len)
      (group_ok : flight.Flight.group eR eM self2 last = ok group)
      (ge_end : ¬ group.start < «end») :
      RetransSuffix eR eM self2 last «end» end1 (last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)
  | split {group suffix_head : flight.PacketRun} {packet : assemble.Run} {after_ : Usize}
      (lt : last < self2.len)
      (group_ok : flight.Flight.group eR eM self2 last = ok group)
      (lt_end : group.start < «end»)
      (packet_ok : flight.PacketRun.packet group end1 = ok packet)
      (head_ok : flight.PacketRun.single «end» packet.end = ok suffix_head)
      (after_ok : last + 1#usize = ok after_) :
      RetransSuffix eR eM self2 last «end» end1
        (after_, { group with start := packet.end }, suffix_head)

/-- Updated `pending_packet_end` when `[start, end)` is retransmitted. -/
def retransPendingEnd (pending start «end» : U64) : U64 :=
  if (pending != 0#u64) && decide (start < pending) && decide («end» ≥ pending) then 0#u64 else pending

/-- The cursor of the path repair when `[start, end)` is retransmitted: past `end` if the
resend starts at or before it. -/
def retransRetryAt (cursor start «end» : U64) : U64 :=
  if start ≤ cursor then greater cursor «end» else cursor

theorem retransRetryAt_val (cursor start «end» : U64) :
    (retransRetryAt cursor start «end»).val =
      if start ≤ cursor then max cursor.val «end».val else cursor.val := by
  unfold retransRetryAt
  split
  · exact greater_val cursor «end»
  · rfl

/-- What a run of `Flight::retransmitted` answers. -/
inductive RetransmittedRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una : U64) : flight.Flight E → Prop
  /-- Empty range (`end ≤ start`): returns `self` unchanged. -/
  | empty (le : «end» ≤ start) :
      RetransmittedRun eR eM self start «end» una self
  /-- Zero capacity after lazy initialization: clears groups and cancels retry. -/
  | zero_cap {self1 self2 out : flight.Flight E}
      (gt : ¬ «end» ≤ start)
      (cap_step : EnsureCapacity eR eM self self1)
      (cap_zero : self1.capacity = 0#usize)
      (clear_ok : flight.Flight.clear_groups self1 = ok self2)
      (cancel_ok : flight.Flight.cancel_retry self2 = ok out) :
      RetransmittedRun eR eM self start «end» una out
  /-- Active table: splits bordering groups and calls `replace_groups`. -/
  | replaced {self1 self2 out : flight.Flight E} {first last after_ : Usize}
      {end1 : U64} {sent pref pref_tail suff suff_head : flight.PacketRun}
      (gt : ¬ «end» ≤ start)
      (cap_step : EnsureCapacity eR eM self self1)
      (cap_pos : self1.capacity ≠ 0#usize)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (first_ok : flight.Flight.first_after eR eM self2 start = ok first)
      (end1_ok : «end» - 1#u64 = ok end1)
      (last_ok : flight.Flight.first_after eR eM self2 end1 = ok last)
      (sent_ok : flight.PacketRun.single start «end» = ok sent)
      (prefix_step : RetransPrefix eR eM self2 first start (pref, pref_tail))
      (suffix_step : RetransSuffix eR eM self2 last «end» end1 (after_, suff, suff_head))
      (replace_ok : flight.Flight.replace_groups eR eM
        { self2 with
          retry_at := retransRetryAt self2.retry_at start «end»
          pending_packet_end := retransPendingEnd self2.pending_packet_end start «end» }
        first after_
        (Array.to_slice (Array.make 5#usize [pref, pref_tail, sent, suff_head, suff])) =
        ok out) :
      RetransmittedRun eR eM self start «end» una out

/-- The effect lemma of `Flight::retransmitted`, the only proof that unfolds it. -/
theorem flight_retransmitted_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una : U64) (out : flight.Flight E) :
    flight.Flight.retransmitted eR eM self start «end» una = ok out ↔
      RetransmittedRun eR eM self start «end» una out := by
  have evalCursor (cursor : U64) :
      (if start ≤ cursor then seq.max64 cursor «end» else ok cursor) =
        ok (retransRetryAt cursor start «end») := by
    unfold retransRetryAt
    split
    · exact max64_eq cursor «end»
    · rfl
  constructor
  · intro h
    unfold flight.Flight.retransmitted at h
    by_cases hle : «end» ≤ start
    · simp only [hle, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .empty hle
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨self1, hcap, h⟩ := Library.bind_ok_inv h
      have hcapStep : EnsureCapacity eR eM self self1 := by
        by_cases hm : self.capacity = core.num.Usize.MAX
        · simp only [hm, ↓reduceIte] at hcap
          exact .init hm hcap
        · simp only [hm, ↓reduceIte] at hcap
          cases Library.ok_inj hcap
          exact .ready hm
      by_cases hcz : self1.capacity = 0#usize
      · simp only [hcz, ↓reduceIte] at h
        obtain ⟨self2, hcl, hcan⟩ := Library.bind_ok_inv h
        exact .zero_cap hle hcapStep hcz hcl hcan
      · simp only [hcz, ↓reduceIte] at h
        obtain ⟨self2, hdisc, h⟩ := Library.bind_ok_inv h
        obtain ⟨first, hfirst, h⟩ := Library.bind_ok_inv h
        obtain ⟨end1, hend1, h⟩ := Library.bind_ok_inv h
        obtain ⟨last, hlast, h⟩ := Library.bind_ok_inv h
        obtain ⟨sent, hsent, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨pref, pref_tail⟩, hpr, h⟩ := Library.bind_ok_inv h
        have hPref : RetransPrefix eR eM self2 first start (pref, pref_tail) := by
          by_cases hlt : first < self2.len
          · simp only [hlt, ↓reduceIte] at hpr
            obtain ⟨grp, hgrp, hpr⟩ := Library.bind_ok_inv hpr
            by_cases hgs : grp.start < start
            · simp only [hgs, ↓reduceIte] at hpr
              obtain ⟨pkt, hpkt, hpr⟩ := Library.bind_ok_inv hpr
              obtain ⟨pt, hpt, hpr⟩ := Library.bind_ok_inv hpr
              cases Library.ok_inj hpr
              exact .split hlt hgrp hgs hpkt hpt
            · simp only [hgs, ↓reduceIte] at hpr
              cases Library.ok_inj hpr
              exact .no_split hlt hgrp hgs
          · simp only [hlt, ↓reduceIte] at hpr
            cases Library.ok_inj hpr
            exact .past_end hlt
        obtain ⟨⟨after_, suff, suff_head⟩, hsu, h⟩ := Library.bind_ok_inv h
        have hSuff : RetransSuffix eR eM self2 last «end» end1 (after_, suff, suff_head) := by
          by_cases hlt : last < self2.len
          · simp only [hlt, ↓reduceIte] at hsu
            obtain ⟨grp, hgrp, hsu⟩ := Library.bind_ok_inv hsu
            by_cases hge : grp.start < «end»
            · simp only [hge, ↓reduceIte] at hsu
              obtain ⟨pkt, hpkt, hsu⟩ := Library.bind_ok_inv hsu
              obtain ⟨sh, hsh, hsu⟩ := Library.bind_ok_inv hsu
              obtain ⟨af, haf, hsu⟩ := Library.bind_ok_inv hsu
              cases Library.ok_inj hsu
              exact .split hlt hgrp hge hpkt hsh haf
            · simp only [hge, ↓reduceIte] at hsu
              cases Library.ok_inj hsu
              exact .no_split hlt hgrp hge
          · simp only [hlt, ↓reduceIte] at hsu
            cases Library.ok_inj hsu
            exact .past_end hlt
        obtain ⟨pend, hpend, h⟩ := Library.bind_ok_inv h
        have hpendEq : pend = retransPendingEnd self2.pending_packet_end start «end» := by
          unfold retransPendingEnd
          cases hnz : (self2.pending_packet_end != 0#u64) with
          | false =>
            simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hpend ⊢
            exact (Library.ok_inj hpend).symm
          | true =>
            simp only [hnz, ↓reduceIte, Bool.true_and] at hpend ⊢
            by_cases hst : start < self2.pending_packet_end
            · simp only [hst, ↓reduceIte, decide_true, Bool.true_and] at hpend ⊢
              by_cases hen : «end» ≥ self2.pending_packet_end
              · simp only [hen, ↓reduceIte] at hpend ⊢; exact (Library.ok_inj hpend).symm
              · simp only [hen, ↓reduceIte] at hpend ⊢; exact (Library.ok_inj hpend).symm
            · simp only [hst, ↓reduceIte, decide_false, Bool.false_and] at hpend ⊢
              exact (Library.ok_inj hpend).symm
        subst hpendEq
        obtain ⟨cursor, hcursor, h⟩ := Library.bind_ok_inv h
        rw [evalCursor] at hcursor
        cases Library.ok_inj hcursor
        simp only [lift, bind_ok] at h
        exact .replaced hle hcapStep hcz hdisc hfirst hend1 hlast hsent hPref hSuff h
  · intro run
    unfold flight.Flight.retransmitted
    have evalCap : ∀ {self1}, EnsureCapacity eR eM self self1 →
        (if self.capacity = core.num.Usize.MAX then
          flight.Flight.initialize_capacity eR eM self else ok self) = ok self1 := by
      intro _ hc
      match hc with
      | .init (is_max := hm) (init_ok := hi) => simp only [hm, ↓reduceIte, hi]
      | .ready (not_max := hm) => simp only [hm, ↓reduceIte]
    match run with
    | .empty (le := hle) => simp only [hle, ↓reduceIte]
    | .zero_cap (gt := hgt) (cap_step := hc) (cap_zero := hcz) (clear_ok := hcl) (cancel_ok := hcan) =>
      simp only [hgt, ↓reduceIte, evalCap hc, bind_ok, hcz, hcl, hcan]
    | .replaced (self2 := self2) (first := first) (last := last) (after_ := after_) (end1 := end1)
        (pref := pref) (pref_tail := pref_tail) (suff := suff) (suff_head := suff_head)
        (gt := hgt) (cap_step := hc) (cap_pos := hcp) (discard_ok := hdisc)
        (first_ok := hfirst) (end1_ok := hend1) (last_ok := hlast) (sent_ok := hsent)
        (prefix_step := hPref) (suffix_step := hSuff) (replace_ok := hrep) =>
      have evalPref :
          (if first < self2.len then do
            let group ← flight.Flight.group eR eM self2 first
            if group.start < start then
              let packet ← flight.PacketRun.packet group start
              let prefix_tail1 ← flight.PacketRun.single packet.start start
              ok ({ group with «end» := packet.start }, prefix_tail1)
            else ok (flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)
          else ok (flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)) = ok (pref, pref_tail) := by
        match hPref with
        | .past_end (ge := hge) => simp only [hge, ↓reduceIte]
        | .no_split (lt := hlt) (group_ok := hgrp) (ge_start := hgs) =>
          simp only [hlt, ↓reduceIte, hgrp, bind_ok, hgs]
        | .split (lt := hlt) (group_ok := hgrp) (lt_start := hgs)
            (packet_ok := hpkt) (tail_ok := hpt) =>
          simp only [hlt, ↓reduceIte, hgrp, bind_ok, hgs, hpkt, hpt]
      have evalSuff :
          (if last < self2.len then do
            let group ← flight.Flight.group eR eM self2 last
            if group.start < «end» then
              let packet ← flight.PacketRun.packet group end1
              let suffix_head1 ← flight.PacketRun.single «end» packet.end
              let after2 ← last + 1#usize
              ok (after2, { group with start := packet.end }, suffix_head1)
            else ok (last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)
          else ok (last, flight.PacketRun.EMPTY, flight.PacketRun.EMPTY)) =
            ok (after_, suff, suff_head) := by
        match hSuff with
        | .past_end (ge := hge) => simp only [hge, ↓reduceIte]
        | .no_split (lt := hlt) (group_ok := hgrp) (ge_end := hge) =>
          simp only [hlt, ↓reduceIte, hgrp, bind_ok, hge]
        | .split (lt := hlt) (group_ok := hgrp) (lt_end := hge)
            (packet_ok := hpkt) (head_ok := hsh) (after_ok := haf) =>
          simp only [hlt, ↓reduceIte, hgrp, bind_ok, hge, hpkt, hsh, haf]
      have evalPend :
          (if self2.pending_packet_end != 0#u64 then
            if start < self2.pending_packet_end then
              if «end» ≥ self2.pending_packet_end then ok 0#u64 else ok self2.pending_packet_end
            else ok self2.pending_packet_end
          else ok self2.pending_packet_end) =
            ok (retransPendingEnd self2.pending_packet_end start «end») := by
        unfold retransPendingEnd
        cases hnz : (self2.pending_packet_end != 0#u64) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        | true =>
          simp only [↓reduceIte, Bool.true_and]
          by_cases hst : start < self2.pending_packet_end
          · simp only [hst, ↓reduceIte, decide_true, Bool.true_and]
            by_cases hen : «end» ≥ self2.pending_packet_end
            · simp only [hen, ↓reduceIte, decide_true]
            · simp only [hen, ↓reduceIte, decide_false, Bool.false_eq_true]
          · simp only [hst, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
      simp only [hgt, ↓reduceIte, evalCap hc, bind_ok, hcp, hdisc, hfirst, hend1, hlast, hsent,
        evalPref, evalSuff, evalPend, evalCursor, lift]
      exact hrep

end TcpEffect
