import UdpLayer.Inv.CallRel
import UdpLayer.Inv.CrossedAs

/-! # Forms that hold UDP's own steps

A form may have events, calls and answers beside those of `rfc/udp`. `Carries` says that UDP's own steps are steps of
it: from a related state they lead to related states, whichever they are. So the proof about those steps is made once
(`udp_meets_rfc_carried`), for every such form. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {E B U W Q A : Type}

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) (c : Cfg) (facts : Facts)

/-- The form `r`, read by `rd`, has UDP's event `e` as `event e`, and its calls and answers as `ask` and `told` have
them. `Rel` relates the states of the layer to its logs and histories. -/
structure Carries (r : Rfc E B U W ToIp)
    (rd : Reading B U W ToIp (Took Bl Nr) (Told Ab A Nr) (Asked fictionet_core.layer.NoUnit Ur Q) (Item Rd Rf))
    (event : ResolutionEvent Msg → E) (ask : Qy → Q) (told : An → A)
    (Rel : Udp X M P R AD → List E → List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A Nr) → Prop) : Prop where
  kept : ∀ {s l h}, Rel s l h → Kept r rd l h
  /-- A related state simulates one of `rfc/udp`, UDP's own steps from it lead to related states, and the log is finished
  when such steps leave nothing to send or to report. -/
  steps : ∀ {s log history}, Rel s log history → ∃ (ledger : Ledger facts) (n : Usize) (l : _) (h : _) (q : _) (tagged : _),
    (ResolutionCallRel mem c ledger n s l h q tagged ∧ q.ReportSlotSound) ∧
    (∀ {s' es xs q' tagged'}, ResolutionCallRel mem c ledger n s' (l ++ es) (h ++ xs) q' tagged' → q'.ReportSlotSound →
      Rel s' (log ++ es.map event) (history ++ xs.map (crossedAs ask told))) ∧
    ∀ es q', Rfc.Runs (· = q) (ResolutionEvent.step facts) es q' → q'.pending = [] → q'.udp.errors = [] →
      r.Finished (log ++ es.map event)
  own : ∀ {e}, e.below = [] ∧ e.above = [] → r.Own (event e)
  untimed : ∀ e, r.time e = none
  notDue : ∀ l t, ¬ r.Due l t
  notDefers : ∀ e, ¬ r.Defers e

/-- The form of `rfc/udp` itself, with the relation from the start of the host. -/
theorem Carries.new {n : Usize} : Carries mem c facts (formWithResolution Msg facts) udpResolutionReading id id id
    (fun s l h => ∃ q tagged, StableCallRel mem c facts n s l h q tagged) where
  kept := fun ⟨_, _, rel, _⟩ => rel.kept
  steps := fun {_ l h} ⟨q, tagged, rel⟩ => by
    simp only [crossedAs_id, List.map_id]
    exact ⟨.new facts, n, l, h, q, tagged, rel, fun after sound => ⟨_, _, after, sound⟩,
      fun _ q' run empty errors => ⟨q', runs_append rel.1.held.1 run, empty, errors⟩⟩
  own alone := alone
  untimed _ := rfl
  notDue _ _ due := due
  notDefers _ defers := defers

end UdpLayerTop
