import CoreProofs.Lemmas.Loop.For
import ReceiveBufferProofs
import LinkLayer.Effect.Spaced

/-! # `Link::wanted`, the one place proofs read it

`wanted` answers the place whose ARP request goes at `now`: the first that
holds an address being resolved, wants a request, has requests left and
asked last at least a second ago (RFC 1122 section 2.3.2.1). It answers the
number of places for none: when the link has no IPv4 address to ask from,
or while the period counted from `unheld_since` runs.

`wanted_effect` states a run as `WantedRun`; the scan is the search
`Loop.LoopFirst` over the places with `WantedSkip` and `WantedHit`. It is
the only proof that unfolds `Link.wanted` or names its loop. `asksNow` is
the test of one place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- Whether a request may go at `now` after one at `w`: a second has passed
since it, or none went. -/
def spacedNow (w : When) (now : U64) : Bool :=
  match w with
  | .Never => true
  | .At t => decide (t.val + 1000 ≤ now.val)

theorem spaced_eq (w : When) (now : U64) : spaced w now = ok (spacedNow w now) :=
  LinkLayerArp.spaced_spec w now

/-- Whether the request for the address of the row `n` goes at `now`: the
address is being resolved, a request is wanted, requests are left, and it is
spaced from the last. -/
def asksNow (n : Neighbour) (now : U64) : Bool :=
  (((match n.kept with | .Empty => false | .Unresolved => true | .Resolved => false) &&
      (match n.want with | .No => false | .Yes => true)) && decide (n.sent < ARP_ATTEMPTS)) &&
    spacedNow n.asked now

theorem asksNow_eq_true (n : Neighbour) (now : U64) :
    asksNow n now = true ↔ n.kept = .Unresolved ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
      spacedNow n.asked now = true := by
  have attempts : ARP_ATTEMPTS.val = 3 := by simp [ARP_ATTEMPTS]
  unfold asksNow
  cases n.kept <;> cases n.want <;> simp [UScalar.lt_equiv, attempts]

/-- The place `at_` is passed over: its row's request does not go at `now`. -/
inductive WantedSkip (s : Link M A N O N6 R6 Ow) (now : U64) (at_ : Usize) : Prop
  | skip {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) (waits : asksNow n now = false) :
      WantedSkip s now at_

/-- The place `at_` is the answer: its row's request goes at `now`. -/
inductive WantedHit (s : Link M A N O N6 R6 Ow) (now : U64) (at_ : Usize) : Usize → Prop
  | hit {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) (asks : asksNow n now = true) :
      WantedHit s now at_ at_

/-- The effect relation of `Link::wanted`, one constructor per outcome. -/
inductive WantedRun (s : Link M A N O N6 R6 Ow) (now : U64) : Usize → Prop
  /-- No IPv4 address to ask from: none. -/
  | unaddressed {count : Usize} {live : Bool}
      (len : Link.neighbours_len mem s = ok count)
      (unheld : Link.unheld_live mem s now = ok live)
      (unaddressed : s.addresses_len = 0#usize) :
      WantedRun s now count
  /-- The period counted from `unheld_since` runs: none. -/
  | heldBack {count : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (unheld : Link.unheld_live mem s now = ok true)
      (addressed : s.addresses_len ≠ 0#usize) :
      WantedRun s now count
  /-- The places are searched for the first whose request goes. -/
  | scan {count r : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (unheld : Link.unheld_live mem s now = ok false)
      (addressed : s.addresses_len ≠ 0#usize)
      (first : Loop.LoopFirst count (WantedSkip mem s now) (WantedHit mem s now) count 0#usize r) :
      WantedRun s now r

private theorem wanted_loop_done (s : Link M A N O N6 R6 Ow) (now : U64) (count at_ r : Usize)
    (past : ¬ at_.val < count.val) :
    Link.wanted_loop mem s.neighbours now count at_ = ok r ↔ r = count := by
  have ge : ¬ at_ < count := past
  rw [Link.wanted_loop.eq_1, ite_eq_right ge]
  exact ⟨fun h => (Result.ok_injective h).symm, fun h => by rw [h]⟩

/-- One place of the scan, read: its request goes and the scan answers it,
or the scan goes on from the next place. -/
private theorem wanted_loop_body (s : Link M A N O N6 R6 Ow) (now : U64) (count at_ : Usize)
    {rows : Slice Neighbour} {n : Neighbour} (below : at_.val < count.val)
    (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
    (read : Slice.index_usize rows at_ = ok n) :
    Link.wanted_loop mem s.neighbours now count at_ =
      (if asksNow n now = true then ok at_
      else do
        let at1 ← at_ + 1#usize
        Link.wanted_loop mem s.neighbours now count at1) := by
  have lt : at_ < count := below
  rw [Link.wanted_loop.eq_1, ite_eq_left lt, asRef, Std.bind_ok, read, Std.bind_ok, spaced_eq]
  unfold asksNow
  cases n.kept <;> cases n.want <;> simp

private theorem wanted_loop_step (s : Link M A N O N6 R6 Ow) (now : U64) (count at_ at1 r : Usize)
    (below : at_.val < count.val) (inc : at_ + 1#usize = ok at1) :
    Link.wanted_loop mem s.neighbours now count at_ = ok r ↔
      WantedHit mem s now at_ r ∨
        (WantedSkip mem s now at_ ∧ Link.wanted_loop mem s.neighbours now count at1 = ok r) := by
  have lt : at_ < count := below
  constructor
  · intro h
    have h0 := h
    rw [Link.wanted_loop.eq_1, ite_eq_left lt] at h0
    obtain ⟨rows, asRef, h0⟩ := ReceiveBufferProofs.bind_ok_inv h0
    obtain ⟨n, read, -⟩ := ReceiveBufferProofs.bind_ok_inv h0
    rw [wanted_loop_body mem s now count at_ below asRef read] at h
    by_cases asks : asksNow n now = true
    · rw [ite_eq_left asks] at h
      cases Result.ok_injective h
      exact Or.inl (.hit asRef read asks)
    · rw [ite_eq_right asks, inc, Std.bind_ok] at h
      exact Or.inr ⟨.skip asRef read (by simpa using asks), h⟩
  · rintro (⟨asRef, read, asks⟩ | ⟨⟨asRef, read, waits⟩, rest⟩)
    · rw [wanted_loop_body mem s now count at_ below asRef read, ite_eq_left asks]
    · rw [wanted_loop_body mem s now count at_ below asRef read, ite_eq_right (Bool.ne_true_of_eq_false waits), inc,
        Std.bind_ok]
      exact rest

theorem wanted_effect (s : Link M A N O N6 R6 Ow) (now : U64) (r : Usize) :
    Link.wanted mem s now = ok r ↔ WantedRun mem s now r := by
  have loop := fun count => Loop.loopSearch_iff
    (fun at_ => Link.wanted_loop mem s.neighbours now count at_) count
    (WantedSkip mem s now) (WantedHit mem s now) count
    (fun at_ r past => wanted_loop_done mem s now count at_ r past)
    (fun at_ at1 r below inc => wanted_loop_step mem s now count at_ at1 r below inc)
  constructor
  · intro h
    unfold Link.wanted at h
    obtain ⟨count, len, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨live, unheld, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    by_cases unaddressed : s.addresses_len = 0#usize
    · simp only [unaddressed, decide_true, Bool.true_or, ↓reduceIte] at h
      cases Result.ok_injective h
      exact .unaddressed len unheld unaddressed
    · cases live with
      | true =>
        simp only [Bool.or_true, ↓reduceIte] at h
        cases Result.ok_injective h
        exact .heldBack len unheld unaddressed
      | false =>
        simp only [unaddressed, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
        exact .scan len unheld unaddressed ((loop count 0#usize r).mp h)
  · intro run
    unfold Link.wanted
    cases run with
    | unaddressed len unheld unaddressed =>
      rw [len, Std.bind_ok, unheld, Std.bind_ok]
      simp only [unaddressed, decide_true, Bool.true_or, ↓reduceIte]
    | heldBack len unheld addressed =>
      rw [len, Std.bind_ok, unheld, Std.bind_ok]
      simp only [Bool.or_true, ↓reduceIte]
    | scan len unheld addressed first =>
      rw [len, Std.bind_ok, unheld, Std.bind_ok]
      simp only [addressed, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact (loop _ 0#usize r).mpr first

end LinkEffect
