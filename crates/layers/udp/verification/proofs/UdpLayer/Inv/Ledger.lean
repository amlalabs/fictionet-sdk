import RfcFormUdp.ResolutionForm
import RfcFormUdp.ResolutionReading
import UdpLayer.Lemmas.Bridge

/-! # What a run of UDP's own steps does to the history

The steps of the layer are the same whatever else a run holds: the calls of a user alone (`udp_meets_rfc`), or other
queues for a socket among them (`udp_meets_rfc_refits`). A `Ledger` says which logs, histories and states of `rfc/udp`
belong together in such a run, and that a step of `rfc/udp` that takes and gives what crossed carries on with it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

/-- A run goes on from where it is. -/
theorem runs_append {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {l es : List E} {q q' : Q}
    (first : Rfc.Runs init step l q) (next : Rfc.Runs (· = q) step es q') : Rfc.Runs init step (l ++ es) q' := by
  induction next with
  | nil same => rwa [List.append_nil, same]
  | snoc _ step before => rw [← List.append_assoc]; exact .snoc before step

/-- One step from `q`. -/
theorem runs_one {Q E : Type} {step : Q → E → Q → Prop} {e : E} {q q' : Q} (moves : step q e q') :
    Rfc.Runs (· = q) step [e] q' := .snoc (log := []) (.nil rfl) moves

/-- The logs, histories and states that belong together. -/
structure Ledger (facts : Facts) where
  Holds : List (ResolutionEvent Msg) → UdpHistory → RunWithResolution → Prop
  extend : ∀ {l h q es q'} (xs : UdpHistory), Holds l h q → Rfc.Runs (· = q) (ResolutionEvent.step facts) es q' →
    es.flatMap ResolutionEvent.below = tookBelow udpResolutionReading h xs →
    es.flatMap ResolutionEvent.above = tookAbove udpResolutionReading h xs →
    List.Forall₂ udpResolutionReading.up (ups xs) (es.flatMap ResolutionEvent.up) →
    List.Forall₂ udpResolutionReading.down (downs xs) (es.flatMap ResolutionEvent.down) →
    Holds (l ++ es) (h ++ xs) q'

/-- The ledger of a host from its start: the log runs from the empty host and is kept against the history. -/
def Ledger.new (facts : Facts) : Ledger facts where
  Holds l h q := Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] }, sockets := facts.sockets } })
      (ResolutionEvent.step facts) l q ∧ Kept (formWithResolution Msg facts) udpResolutionReading l h
  extend _ held steps below above up down :=
    have run := runs_append held.1 steps
    ⟨run, extend_kept held.2 ⟨_, run⟩ below above up down⟩

end UdpLayerTop
