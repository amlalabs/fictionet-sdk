import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader
import LinkLayer.Top.Deps.Wrap

/-! # What `prepare` leaves ready for `emit` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {s ready : ArrayLink} {now : U64}

/-- What `prepare` leaves ready for `emit`: a frame owed, one of Neighbor Discovery, or an ARP request. -/
theorem prepared_ready {header} (ran : linkLayer.prepare s now = ok (some header, ready)) :
    ready.now = advancedNow s.now now ∧ (ready.owed_len = 0#usize →
      discovery.Link.nd_ready_len Mem ready ready.now ≠ ok 0#usize ∨
        ∃ place count, Link.wanted Mem ready ready.now = ok place ∧ Link.neighbours_len Mem ready = ok count ∧
          place ≠ count) := by
  have clock : ready.now = advancedNow s.now now :=
    UScalar.eq_of_val_eq ((prepare_now_eq ran).trans ((advancedNow_val ..).trans (max_comm ..)).symm)
  refine ⟨clock, fun none_ => ?_⟩
  have asked {t : ArrayLink} {until_ : U64} (tail : PrepareArp Mem until_ t (some header) ready) :
      ∃ place count, Link.wanted Mem ready ready.now = ok place ∧ Link.neighbours_len Mem ready = ok count ∧
        place ≠ count := by
    cases tail with | request _ run =>
    cases (request_header_effect Mem _ _ _).mp run with | scanned _ fail scan =>
    obtain ⟨rfl, -, found⟩ := scan.ready_of_some
    rwa [show ready.now = t.now by rw [fail_due_arp_frame Mem fail]]
  cases (prepare_effect Mem s now _ _).mp ran with
  | owed _ _ owed => exact absurd none_ owed
  | nd settle _ _ _ len some_ =>
    refine .inl fun quiet => ?_
    rw [clock, ← show _ = advancedNow s.now now from
      congrArg Link.now (Library.ok_inj (settle.advance.symm.trans (advance_eq Mem s now))), len] at quiet
    rw [Library.ok_inj quiet] at some_
    exact absurd some_ (by decide)
  | due _ _ _ _ _ _ _ tail => exact .inr (asked tail)
  | idle _ _ _ _ tail => exact .inr (asked tail)

/-- A frame `prepare` gives is whole: it asks for no padding. -/
theorem prepared_least_zero {header} (ran : linkLayer.prepare s now = ok (some header, ready)) :
    header.least = 0#usize := by
  have asked {t : ArrayLink} {until_ : U64} (tail : PrepareArp Mem until_ t (some header) ready) :
      header.least = 0#usize := by
    cases tail with | request _ run =>
    cases (request_header_effect Mem _ _ _).mp run with | scanned _ _ scan =>
    rw [scan.ready_of_some.2.1]
  cases (prepare_effect Mem s now _ _).mp ran with
  | owed | nd => rfl
  | due _ _ _ _ _ _ _ tail => exact asked tail
  | idle _ _ _ _ tail => exact asked tail

end LinkLayerTop
