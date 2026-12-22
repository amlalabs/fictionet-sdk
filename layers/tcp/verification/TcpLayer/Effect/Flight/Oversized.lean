import FictionetLayerTcp.Groups.flight_Flight_group
import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetLayerTcp.Groups.flight_Flight_first_after_loop
import FictionetLayerTcp.Groups.flight_Flight_oversized_loop

/-! # `Flight::oversized`, the one place proofs read it

Finds the first unacknowledged packet at or past `max(from, una)` that either
exceeds `mss` or ends at `pending_packet_end`.

`flight_oversized_effect` states a run via `Loop.LoopWhile` (`OversizedStep`
and `OversizedDone`). This is the only file that unfolds
`flight.Flight.oversized` and `flight.Flight.oversized_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One skipped group in `oversized_loop` advancing `offset` to `offset + 1`. -/
inductive OversizedStep {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una mss cursor : U64) : Usize → Usize → Prop
  /-- First packet fits and is the last packet of `group`. -/
  | skip_last {offset offset1 : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start len : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (gt_cursor : ¬ «end» ≤ cursor)
      (gt_start : ¬ «end» ≤ start)
      (sub_ok : «end» - start = ok len)
      (fits : ¬ len > mss)
      (not_pending : packet.end ≠ self.pending_packet_end)
      (at_group_end : ¬ packet.end < group.end)
      (next_ok : offset + 1#usize = ok offset1) :
      OversizedStep eR eM self una mss cursor offset offset1
  /-- Both first packet and following packet in `group` fit and are not pending. -/
  | skip_next {offset offset1 : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start len next_hi next_cap next_end : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (gt_cursor : ¬ «end» ≤ cursor)
      (gt_start : ¬ «end» ≤ start)
      (sub_ok : «end» - start = ok len)
      (fits : ¬ len > mss)
      (not_pending : packet.end ≠ self.pending_packet_end)
      (has_next : packet.end < group.end)
      (next_hi_ok : packet.end + group.packet_len = ok next_hi)
      (next_cap_ok : seq.min64 next_hi group.end = ok next_cap)
      (next_end_ok : seq.min64 next_cap self.retry_end = ok next_end)
      (next_fits : ¬ core.num.U64.saturating_sub next_end packet.end > mss)
      (next_not_pending : ¬ (next_end > packet.end ∧ next_end = self.pending_packet_end))
      (next_ok : offset + 1#usize = ok offset1) :
      OversizedStep eR eM self una mss cursor offset offset1

/-- Termination of `oversized_loop`. -/
inductive OversizedDone {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una mss cursor : U64) : Usize → Option assemble.Run → Prop
  /-- Reached end of groups: returns `none`. -/
  | past_end {offset : Usize} (ge : ¬ offset < self.len) :
      OversizedDone eR eM self una mss cursor offset none
  /-- Clamped packet end does not exceed `cursor` or `start`: returns `none`. -/
  | past_retry {offset : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (stopped : «end» ≤ cursor ∨ «end» ≤ start) :
      OversizedDone eR eM self una mss cursor offset none
  /-- First packet is oversized (`end - start > mss`). -/
  | hit_first_oversized {offset : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start len out_start : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (gt_cursor : ¬ «end» ≤ cursor)
      (gt_start : ¬ «end» ≤ start)
      (sub_ok : «end» - start = ok len)
      (over : len > mss)
      (out_start_ok : seq.max64 start cursor = ok out_start) :
      OversizedDone eR eM self una mss cursor offset (some { start := out_start, «end» })
  /-- First packet matches `pending_packet_end`. -/
  | hit_first_pending {offset : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start len out_start : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (gt_cursor : ¬ «end» ≤ cursor)
      (gt_start : ¬ «end» ≤ start)
      (sub_ok : «end» - start = ok len)
      (fits : ¬ len > mss)
      (pending : packet.end = self.pending_packet_end)
      (out_start_ok : seq.max64 start cursor = ok out_start) :
      OversizedDone eR eM self una mss cursor offset (some { start := out_start, «end» })
  /-- Next packet in `group` is oversized. -/
  | hit_next_oversized {offset : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start len next_hi next_cap next_end : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (gt_cursor : ¬ «end» ≤ cursor)
      (gt_start : ¬ «end» ≤ start)
      (sub_ok : «end» - start = ok len)
      (fits : ¬ len > mss)
      (not_pending : packet.end ≠ self.pending_packet_end)
      (has_next : packet.end < group.end)
      (next_hi_ok : packet.end + group.packet_len = ok next_hi)
      (next_cap_ok : seq.min64 next_hi group.end = ok next_cap)
      (next_end_ok : seq.min64 next_cap self.retry_end = ok next_end)
      (next_over : core.num.U64.saturating_sub next_end packet.end > mss) :
      OversizedDone eR eM self una mss cursor offset (some { start := packet.end, «end» := next_end })
  /-- Next packet in `group` matches `pending_packet_end`. -/
  | hit_next_pending {offset : Usize} {group : flight.PacketRun}
      {packet : assemble.Run} {«end» start len next_hi next_cap next_end : U64}
      (lt : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (packet_ok : flight.PacketRun.packet group cursor = ok packet)
      (end_ok : seq.min64 packet.end self.retry_end = ok «end»)
      (start_ok : seq.max64 packet.start una = ok start)
      (gt_cursor : ¬ «end» ≤ cursor)
      (gt_start : ¬ «end» ≤ start)
      (sub_ok : «end» - start = ok len)
      (fits : ¬ len > mss)
      (not_pending : packet.end ≠ self.pending_packet_end)
      (has_next : packet.end < group.end)
      (next_hi_ok : packet.end + group.packet_len = ok next_hi)
      (next_cap_ok : seq.min64 next_hi group.end = ok next_cap)
      (next_end_ok : seq.min64 next_cap self.retry_end = ok next_end)
      (next_fits : ¬ core.num.U64.saturating_sub next_end packet.end > mss)
      (next_gt : next_end > packet.end)
      (next_pending : next_end = self.pending_packet_end) :
      OversizedDone eR eM self una mss cursor offset (some { start := packet.end, «end» := next_end })

/-- What a run of `Flight::oversized` answers. -/
inductive OversizedRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) («from» una mss : U64) : Option assemble.Run → Prop
  | mk {cursor : U64} {offset : Usize} {out : Option assemble.Run}
      (cursor_ok : seq.max64 «from» una = ok cursor)
      (first_ok : flight.Flight.first_after eR eM self cursor = ok offset)
      (loop_run : Loop.LoopWhile (OversizedStep eR eM self una mss cursor)
        (OversizedDone eR eM self una mss cursor) offset out) :
      OversizedRun eR eM self «from» una mss out

private theorem oversized_loop_to_run {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una mss cursor : U64) :
    ∀ offset out,
      flight.Flight.oversized_loop eR eM self una mss cursor offset = ok out →
      Loop.LoopWhile (OversizedStep eR eM self una mss cursor)
        (OversizedDone eR eM self una mss cursor) offset out := by
  intro offset out h
  have hind : ∀ offset out,
      flight.Flight.oversized_loop eR eM self una mss cursor offset = ok out →
      Loop.LoopWhile (OversizedStep eR eM self una mss cursor)
        (OversizedDone eR eM self una mss cursor) offset out := by
    apply flight.Flight.oversized_loop.fixpoint_induct
      (motive := fun loop => ∀ offset out, loop offset = ok out →
        Loop.LoopWhile (OversizedStep eR eM self una mss cursor)
          (OversizedDone eR eM self una mss cursor) offset out)
    · exact Loop.answers_admissible1 _
    · intro loop ih offset out h
      by_cases hlt : offset < self.len
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨group, hgrp, h⟩ := Library.bind_ok_inv h
        obtain ⟨packet, hpkt, h⟩ := Library.bind_ok_inv h
        obtain ⟨e, he, h⟩ := Library.bind_ok_inv h
        obtain ⟨st, hst, h⟩ := Library.bind_ok_inv h
        by_cases hle : e ≤ cursor
        · simp only [hle, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .done (.past_retry hlt hgrp hpkt he hst (Or.inl hle))
        · simp only [hle, ↓reduceIte] at h
          by_cases hles : e ≤ st
          · simp only [hles, ↓reduceIte] at h
            cases Library.ok_inj h
            exact .done (.past_retry hlt hgrp hpkt he hst (Or.inr hles))
          · simp only [hles, ↓reduceIte] at h
            obtain ⟨len, hsub, h⟩ := Library.bind_ok_inv h
            by_cases hover : len > mss
            · simp only [hover, ↓reduceIte] at h
              obtain ⟨os, hos, h⟩ := Library.bind_ok_inv h
              cases Library.ok_inj h
              exact .done (.hit_first_oversized hlt hgrp hpkt he hst hle hles hsub hover hos)
            · simp only [hover, ↓reduceIte] at h
              by_cases hpend : packet.end = self.pending_packet_end
              · simp only [hpend, ↓reduceIte] at h
                obtain ⟨os, hos, h⟩ := Library.bind_ok_inv h
                cases Library.ok_inj h
                exact .done (.hit_first_pending hlt hgrp hpkt he hst hle hles hsub hover hpend hos)
              · simp only [hpend, ↓reduceIte] at h
                by_cases hnext : packet.end < group.end
                · simp only [hnext, ↓reduceIte] at h
                  obtain ⟨nhi, hnhi, h⟩ := Library.bind_ok_inv h
                  obtain ⟨ncap, hncap, h⟩ := Library.bind_ok_inv h
                  obtain ⟨ne, hne, h⟩ := Library.bind_ok_inv h
                  simp only [lift, bind_ok] at h
                  by_cases hnover : core.num.U64.saturating_sub ne packet.end > mss
                  · simp only [hnover, ↓reduceIte] at h
                    cases Library.ok_inj h
                    exact .done (.hit_next_oversized hlt hgrp hpkt he hst hle hles hsub hover hpend
                      hnext hnhi hncap hne hnover)
                  · simp only [hnover, ↓reduceIte] at h
                    by_cases hngt : ne > packet.end
                    · simp only [hngt, ↓reduceIte] at h
                      by_cases hnpend : ne = self.pending_packet_end
                      · simp only [hnpend, ↓reduceIte] at h
                        cases Library.ok_inj h
                        have hd := OversizedDone.hit_next_pending hlt hgrp hpkt he hst hle hles hsub
                          hover hpend hnext hnhi hncap hne hnover hngt hnpend
                        rw [hnpend] at hd
                        exact .done hd
                      · simp only [hnpend, ↓reduceIte] at h
                        obtain ⟨off1, hoff1, hrest⟩ := Library.bind_ok_inv h
                        exact .step (.skip_next hlt hgrp hpkt he hst hle hles hsub hover hpend
                          hnext hnhi hncap hne hnover (fun ⟨_, heq⟩ => hnpend heq) hoff1)
                          (ih off1 out hrest)
                    · simp only [hngt, ↓reduceIte] at h
                      obtain ⟨off1, hoff1, hrest⟩ := Library.bind_ok_inv h
                      exact .step (.skip_next hlt hgrp hpkt he hst hle hles hsub hover hpend
                        hnext hnhi hncap hne hnover (fun ⟨h1, _⟩ => hngt h1) hoff1)
                        (ih off1 out hrest)
                · simp only [hnext, ↓reduceIte] at h
                  obtain ⟨off1, hoff1, hrest⟩ := Library.bind_ok_inv h
                  exact .step (.skip_last hlt hgrp hpkt he hst hle hles hsub hover hpend hnext hoff1)
                    (ih off1 out hrest)
      · simp only [hlt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.past_end hlt)
  exact hind offset out h

private theorem oversized_loop_of_run {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una mss cursor : U64) {offset : Usize} {out : Option assemble.Run}
    (run : Loop.LoopWhile (OversizedStep eR eM self una mss cursor)
      (OversizedDone eR eM self una mss cursor) offset out) :
    flight.Flight.oversized_loop eR eM self una mss cursor offset = ok out := by
  induction run with
  | done d =>
    unfold flight.Flight.oversized_loop
    match d with
    | .past_end (ge := hge) => simp only [hge, ↓reduceIte]
    | .past_retry («end» := e) (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (end_ok := he)
        (start_ok := hst) (stopped := hstop) =>
      simp only [hlt, ↓reduceIte, hgrp, bind_ok, hpkt, he, hst]
      rcases hstop with hle | hles
      · simp only [hle, ↓reduceIte]
      · by_cases hle : e ≤ cursor
        · simp only [hle, ↓reduceIte]
        · simp only [hle, hles, ↓reduceIte]
    | .hit_first_oversized (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (end_ok := he)
        (start_ok := hst) (gt_cursor := hgt) (gt_start := hgts) (sub_ok := hsub) (over := hover)
        (out_start_ok := hos) =>
      simp only [hlt, ↓reduceIte, hgrp, bind_ok, hpkt, he, hst, hgt, hgts, hsub, hover, hos]
    | .hit_first_pending (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (end_ok := he)
        (start_ok := hst) (gt_cursor := hgt) (gt_start := hgts) (sub_ok := hsub) (fits := hfits)
        (pending := hpend) (out_start_ok := hos) =>
      rw [ite_eq_left hlt, hgrp, bind_ok, hpkt, bind_ok, he, bind_ok, hst, bind_ok, ite_eq_right hgt,
        ite_eq_right hgts, hsub, bind_ok, ite_eq_right hfits, ite_eq_left hpend, hos, bind_ok]
    | .hit_next_oversized (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (end_ok := he)
        (start_ok := hst) (gt_cursor := hgt) (gt_start := hgts) (sub_ok := hsub) (fits := hfits)
        (not_pending := hnp) (has_next := hn) (next_hi_ok := hnhi) (next_cap_ok := hncap)
        (next_end_ok := hne) (next_over := hno) =>
      simp only [hlt, ↓reduceIte, hgrp, bind_ok, hpkt, he, hst, hgt, hgts, hsub, hfits, hnp, hn,
        hnhi, hncap, hne, lift, hno]
    | .hit_next_pending (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (end_ok := he)
        (start_ok := hst) (gt_cursor := hgt) (gt_start := hgts) (sub_ok := hsub) (fits := hfits)
        (not_pending := hnp) (has_next := hn) (next_hi_ok := hnhi) (next_cap_ok := hncap)
        (next_end_ok := hne) (next_fits := hnf) (next_gt := hngt) (next_pending := hnpend) =>
      rw [ite_eq_left hlt, hgrp, bind_ok, hpkt, bind_ok, he, bind_ok, hst, bind_ok, ite_eq_right hgt,
        ite_eq_right hgts, hsub, bind_ok, ite_eq_right hfits, ite_eq_right hnp, ite_eq_left hn, hnhi,
        bind_ok, hncap, bind_ok, hne, bind_ok, lift, bind_ok, ite_eq_right hnf, ite_eq_left hngt,
        ite_eq_left hnpend]
  | step st _ ih =>
    unfold flight.Flight.oversized_loop
    match st with
    | .skip_last (lt := hlt) (group_ok := hgrp) (packet_ok := hpkt) (end_ok := he)
        (start_ok := hst) (gt_cursor := hgt) (gt_start := hgts) (sub_ok := hsub) (fits := hfits)
        (not_pending := hnp) (at_group_end := hae) (next_ok := hnext) =>
      simp only [hlt, ↓reduceIte, hgrp, bind_ok, hpkt, he, hst, hgt, hgts, hsub, hfits, hnp, hae,
        hnext]
      exact ih
    | .skip_next (packet := packet) (next_end := next_end) (lt := hlt) (group_ok := hgrp)
        (packet_ok := hpkt) (end_ok := he) (start_ok := hst) (gt_cursor := hgt) (gt_start := hgts)
        (sub_ok := hsub) (fits := hfits) (not_pending := hnp) (has_next := hn)
        (next_hi_ok := hnhi) (next_cap_ok := hncap) (next_end_ok := hne) (next_fits := hnf)
        (next_not_pending := hnnp) (next_ok := hnext) =>
      simp only [hlt, ↓reduceIte, hgrp, bind_ok, hpkt, he, hst, hgt, hgts, hsub, hfits, hnp, hn,
        hnhi, hncap, hne, lift, hnf]
      by_cases hngt : next_end > packet.end
      · have hnpend : ¬ (next_end = self.pending_packet_end) := fun heq => hnnp ⟨hngt, heq⟩
        simp only [hngt, hnpend, ↓reduceIte, hnext, bind_ok]
        exact ih
      · simp only [hngt, ↓reduceIte, hnext, bind_ok]
        exact ih

/-- The effect lemma of `Flight::oversized`, the only proof that unfolds it. -/
theorem flight_oversized_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) («from» una mss : U64) (out : Option assemble.Run) :
    flight.Flight.oversized eR eM self «from» una mss = ok out ↔
      OversizedRun eR eM self «from» una mss out := by
  constructor
  · intro h
    unfold flight.Flight.oversized at h
    obtain ⟨cursor, hcur, h⟩ := Library.bind_ok_inv h
    obtain ⟨offset, hfirst, hloop⟩ := Library.bind_ok_inv h
    exact .mk hcur hfirst (oversized_loop_to_run eR eM self una mss cursor offset out hloop)
  · intro run
    unfold flight.Flight.oversized
    match run with
    | .mk (cursor_ok := hcur) (first_ok := hfirst) (loop_run := hloop) =>
      rw [hcur, bind_ok, hfirst, bind_ok]
      exact oversized_loop_of_run eR eM self una mss _ hloop

end TcpEffect
