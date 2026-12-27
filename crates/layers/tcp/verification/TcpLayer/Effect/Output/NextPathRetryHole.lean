import FictionetLayerTcp.Groups.output_next_path_retry_hole_loop
import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `output::next_path_retry_hole`, the one place proofs read it

Scans oversized packets from `flights.retry_at` until finding the first
non-empty unsacked hole `(start, end)` within `edge`, or returning `none`.

`next_path_retry_hole_effect` states a run via `Loop.LoopWhile`
(`PathRetryHoleStep` and `PathRetryHoleDone`). This is the only file that
unfolds `output.next_path_retry_hole` and `output.next_path_retry_hole_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- State of `next_path_retry_hole_loop`: `(cursor, scanning, found)`. -/
abbrev PathRetryHoleState := U64 × Bool × Option (U64 × U64)

/-- One iteration of `next_path_retry_hole_loop` when `scanning = true`. -/
inductive PathRetryHoleStep {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (flights : flight.Flight E) (sacked : assemble.Runs E) (una edge mss : U64) :
    PathRetryHoleState → PathRetryHoleState → Prop
  /-- No oversized packet at or past `cursor`: stop scanning. -/
  | no_packet {cursor : U64} {found : Option (U64 × U64)}
      (oversized_none : flight.Flight.oversized eR eM flights cursor una mss = ok none) :
      PathRetryHoleStep eR eM flights sacked una edge mss (cursor, true, found) (cursor, false, found)
  /-- Oversized packet has a non-empty unsacked hole: record `some (start, end)` and stop. -/
  | hit {cursor lim start «end» : U64} {found : Option (U64 × U64)} {packet : assemble.Run}
      (oversized_some : flight.Flight.oversized eR eM flights cursor una mss = ok (some packet))
      (min_ok : seq.min64 packet.end edge = ok lim)
      (hole_ok : assemble.Runs.first_hole eR eM sacked packet.start lim = ok (start, «end»))
      (non_empty : start < «end») :
      PathRetryHoleStep eR eM flights sacked una edge mss
        (cursor, true, found) (cursor, false, some (start, «end»))
  /-- Oversized packet is fully sacked (or empty within `edge`): advance `cursor` to `packet.end`. -/
  | skip {cursor lim start «end» : U64} {found : Option (U64 × U64)} {packet : assemble.Run}
      (oversized_some : flight.Flight.oversized eR eM flights cursor una mss = ok (some packet))
      (min_ok : seq.min64 packet.end edge = ok lim)
      (hole_ok : assemble.Runs.first_hole eR eM sacked packet.start lim = ok (start, «end»))
      (empty : ¬ start < «end») :
      PathRetryHoleStep eR eM flights sacked una edge mss
        (cursor, true, found) (packet.end, decide (packet.end < edge), found)

/-- Termination of `next_path_retry_hole_loop` when `scanning = false`. -/
inductive PathRetryHoleDone : PathRetryHoleState → Option (U64 × U64) → Prop
  | mk {cursor : U64} {found : Option (U64 × U64)} :
      PathRetryHoleDone (cursor, false, found) found

/-- What a run of `output::next_path_retry_hole` answers. -/
inductive NextPathRetryHoleRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (flights : flight.Flight E) (sacked : assemble.Runs E) (una edge mss : U64) :
    Option (U64 × U64) → Prop
  | mk {cursor : U64} {out : Option (U64 × U64)}
      (retry_at_ok : flight.Flight.impl.retry_at flights = ok cursor)
      (loop_run : Loop.LoopWhile (PathRetryHoleStep eR eM flights sacked una edge mss)
        PathRetryHoleDone (cursor, true, none) out) :
      NextPathRetryHoleRun eR eM flights sacked una edge mss out

private theorem hole_loop_to_run {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (flights : flight.Flight E) (sacked : assemble.Runs E) (una edge mss : U64) :
    ∀ cursor scanning found out,
      output.next_path_retry_hole_loop eR eM flights sacked una edge mss cursor scanning found =
        ok out →
      Loop.LoopWhile (PathRetryHoleStep eR eM flights sacked una edge mss) PathRetryHoleDone
        (cursor, scanning, found) out := by
  intro cursor scanning found out h
  have hind : ∀ cursor scanning found out,
      output.next_path_retry_hole_loop eR eM flights sacked una edge mss cursor scanning found =
        ok out →
      Loop.LoopWhile (PathRetryHoleStep eR eM flights sacked una edge mss) PathRetryHoleDone
        (cursor, scanning, found) out := by
    apply output.next_path_retry_hole_loop.fixpoint_induct
      (motive := fun loop => ∀ cursor scanning found out, loop cursor scanning found = ok out →
        Loop.LoopWhile (PathRetryHoleStep eR eM flights sacked una edge mss) PathRetryHoleDone
          (cursor, scanning, found) out)
    · exact Loop.answers_admissible3 _
    · intro loop ih cursor scanning found out h
      cases scanning with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done .mk
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨o, hover, h⟩ := Library.bind_ok_inv h
        cases o with
        | none =>
          exact .step (.no_packet hover) (ih cursor false found out h)
        | some packet =>
          obtain ⟨lim, hmin, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨st, en⟩, hhole, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          by_cases hlt : st < en
          · rw [ite_eq_left hlt] at h
            exact .step (.hit hover hmin hhole hlt) (ih cursor false (some (st, en)) out h)
          · rw [ite_eq_right hlt] at h
            exact .step (.skip hover hmin hhole hlt)
              (ih packet.end (decide (packet.end < edge)) found out h)
  exact hind cursor scanning found out h

private theorem hole_loop_of_run {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (flights : flight.Flight E) (sacked : assemble.Runs E) (una edge mss : U64)
    {cursor : U64} {scanning : Bool} {found out : Option (U64 × U64)}
    (run : Loop.LoopWhile (PathRetryHoleStep eR eM flights sacked una edge mss) PathRetryHoleDone
      (cursor, scanning, found) out) :
    output.next_path_retry_hole_loop eR eM flights sacked una edge mss cursor scanning found =
      ok out := by
  have hind : ∀ {st : U64 × Bool × Option (U64 × U64)},
      Loop.LoopWhile (PathRetryHoleStep eR eM flights sacked una edge mss) PathRetryHoleDone
        st out →
      output.next_path_retry_hole_loop eR eM flights sacked una edge mss st.1 st.2.1 st.2.2 =
        ok out := by
    intro st hrun
    clear run
    induction hrun with
    | done d =>
      match d with
      | .mk =>
        conv_lhs => unfold output.next_path_retry_hole_loop
        simp only [Bool.false_eq_true, ↓reduceIte]
    | step st _ ih =>
      conv_lhs => unfold output.next_path_retry_hole_loop
      match st with
      | .no_packet (oversized_none := hover) =>
        simp only [↓reduceIte, hover, bind_ok]
        exact ih
      | .hit (oversized_some := hover) (min_ok := hmin) (hole_ok := hhole) (non_empty := hlt) =>
        simp only [↓reduceIte, hover, bind_ok, hmin, hhole, uncurry_apply_pair, hlt]
        exact ih
      | .skip (oversized_some := hover) (min_ok := hmin) (hole_ok := hhole) (empty := hemp) =>
        simp only [↓reduceIte, hover, bind_ok, hmin, hhole, uncurry_apply_pair, hemp]
        exact ih
  exact hind run

/-- The effect lemma of `output::next_path_retry_hole`, the only proof that unfolds it. -/
theorem next_path_retry_hole_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (flights : flight.Flight E) (sacked : assemble.Runs E) (una edge mss : U64)
    (out : Option (U64 × U64)) :
    output.next_path_retry_hole eR eM flights sacked una edge mss = ok out ↔
      NextPathRetryHoleRun eR eM flights sacked una edge mss out := by
  constructor
  · intro h
    unfold output.next_path_retry_hole at h
    obtain ⟨cursor, hret, hloop⟩ := Library.bind_ok_inv h
    exact .mk hret (hole_loop_to_run eR eM flights sacked una edge mss cursor true none out hloop)
  · intro run
    unfold output.next_path_retry_hole
    match run with
    | .mk (retry_at_ok := hret) (loop_run := hloop) =>
      rw [hret, bind_ok]
      exact hole_loop_of_run eR eM flights sacked una edge mss hloop

end TcpEffect
