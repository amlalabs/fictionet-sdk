import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Top.Join.RoomMade

/-! The drops of the stale messages at the head of a full ring, as events of an evolved IP history:
nothing is seen of them at the two layer boundaries, and each stands at the clock of the call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The drops `drops` at `t` are events `es` of the evolved history. -/
theorem evolved_drops
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {st : IpEvolvedState} {q' : Whole.State}
    {t : Nat} {drops : List StackBoundary.Frame}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (runs : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (drops.map (Whole.Ev.outTooBig t)) q') :
    ∃ es, Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es { st with q := q' } ∧
      es.flatMap (ipEvolvedBelow c₀) = [] ∧ es.flatMap (ipEvolvedAbove c₀) = [] ∧
      es.flatMap (ipEvolvedUp c₀) = [] ∧ es.flatMap (ipEvolvedDown c₀) = [] ∧
      ∀ e ∈ es, ipEvolvedTime c₀ e = some t := by
  have shape : ∀ e ∈ (drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal, ∃ f, e = .normal (.outTooBig t f) := by
    intro e inside
    obtain ⟨_, dropped, is⟩ := List.mem_map.mp inside
    obtain ⟨f, _, was⟩ := List.mem_map.mp dropped
    exact ⟨f, by rw [← is, ← was]⟩
  refine ⟨_, runs_normal_of_whole host ?_ ?_ runs ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e inside no
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    cases no
  · intro e inside no
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    cases no
  · intro e inside
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    rfl
  · intro e inside _ _
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    rfl
  all_goals try refine List.flatMap_eq_nil_iff.mpr ?_
  all_goals
    intro e inside
    obtain ⟨f, rfl⟩ := shape e inside
    rfl

end StackGlue.Poll
