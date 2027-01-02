import LinkLayer.Effect.AskGoes
import LinkLayer.Effect.RequestHeader
import LinkLayer.Top.Deps.Wrap

/-! # What `prepare` leaves ready for `emit` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s ready : lm.State} {now : U64}

/-- What `prepare` leaves ready for `emit`: a frame owed, one of Neighbor Discovery, or an ARP request. -/
theorem prepared_ready {header} {out : Slice U8} (ran : lm.layer.prepare s now = ok (some header, ready)) :
    ready.now = advancedNow s.now now ∧ (ready.owed_len = 0#usize → NdIdle lm.mem ready out → ¬ ArpIdle lm.mem ready out) := by
  refine ⟨UScalar.eq_of_val_eq ((prepare_now_eq ran).trans ((advancedNow_val ..).trans (max_comm ..)).symm),
    fun none_ nd => ?_⟩
  cases (prepare_effect lm.mem s now _ _).mp ran with
  | owed _ _ _ owed => exact absurd none_ owed
  | asks _ _ ask => exact ask.goes nd

/-- A frame `prepare` gives is whole: it asks for no padding. -/
theorem prepared_least_zero {header} (ran : lm.layer.prepare s now = ok (some header, ready)) :
    header.least = 0#usize := by
  have asked {t : lm.State} {until_ : U64} (tail : PrepareArp lm.mem until_ t (some header) ready) :
      header.least = 0#usize := by
    cases tail with | request _ run =>
    cases (request_header_effect lm.mem _ _ _).mp run with | scanned _ _ scan =>
    rw [scan.ready_of_some.2.1]
  cases (prepare_effect lm.mem s now _ _).mp ran with
  | owed => rfl
  | asks _ _ ask =>
    cases ask with
    | nd => rfl
    | due _ _ _ _ tail | idle _ tail => exact asked tail

end LinkLayerTop
