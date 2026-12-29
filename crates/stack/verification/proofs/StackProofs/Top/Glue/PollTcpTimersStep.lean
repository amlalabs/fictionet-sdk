import LayerJoin.Pair.Merge
import TcpLayer.Top.Join.TimersRun

/-! # TCP's timers, as a step of a layer relation

Poll runs them itself when the device takes no frame. No unit crosses a layer: the relation of TCP goes on with
the events of its timers, and what the layers told each other stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O E V : Type} {mem : memory.Memory TM B G C O}

/-- `Tcp.run_timers` answers at any time, and keeps `Rel` with events of TCP alone. -/
def TcpTimersStep (mem : memory.Memory TM B G C O) (Rel : Tcp TM B G C O → List E → List V → Prop) : Prop :=
  ∀ {s l h} (now : U64), Rel s l h → ∃ s' es, Tcp.run_timers mem s now = ok s' ∧ Rel s' (l ++ es) h

theorem TcpTimersStep.ran {Rel : Tcp TM B G C O → List E → List V → Prop} (step : TcpTimersStep mem Rel)
    {s after : Tcp TM B G C O} {h : List V} {now : U64} (run : Tcp.run_timers mem s now = ok after)
    (live : ∃ l, Rel s l h) : ∃ l, Rel after l h := by
  obtain ⟨l, rel⟩ := live
  obtain ⟨_, es, again, kept⟩ := step now rel
  cases Library.ok_inj (again.symm.trans run)
  exact ⟨_, kept⟩

/-- TCP's public relation has the step. -/
theorem tcpTimersStep_settle {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} :
    TcpTimersStep mem (TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu) := by
  intro _ _ _ now rel
  obtain ⟨after, es, run, kept, _⟩ := TcpLayerTopJoin.run_timers_keeps_settle now rel
  exact ⟨after, es, run, kept⟩

/-- Replace the first part of a pair by one with the same history. -/
theorem pairInv_replace_first {A A' Bl Ab₁ Ab₂ Rf Ur₁ Ur₂ Rq₁ Rq₂ Rd N KA KB Q₁ Q₂ X₁ X₂ : Type}
    {num : layer.Routed Bl} {I₁ : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
    {I₂ : A' → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}
    {s : layer.Pair A A' Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂} {first : A}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (inv : PairInv num I₁ I₂ s H) (keep : ∀ h, I₁ s.first h → I₁ first h) :
    PairInv (KA := KA) (KB := KB) num I₁ I₂ { s with first } H := by
  obtain ⟨h₁, h₂, one, two, merged⟩ := inv
  exact ⟨h₁, h₂, keep h₁ one, two, merged⟩

end StackGlue.Poll
