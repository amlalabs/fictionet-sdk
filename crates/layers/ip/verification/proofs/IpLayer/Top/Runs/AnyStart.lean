import IpLayer.Lemmas.Id4.DrawsRun
import IpLayer.Top.Form.EvolvedStep

/-! # A run from the start the constructor made is a run from any start the configuration allows -/

open fictionet_layer_ip
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {six₀ : StartSix}
  {ctor ctor' : Whole.State → Prop}

theorem ipEvolvedStart_imp (imp : ∀ q, ctor q → ctor' q) {st : IpEvolvedState} (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st) :
    ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor' st := by
  obtain ⟨settings, addrs, routes4, default4, routes6, default6, initial, hosts, made⟩ := start
  exact ⟨settings, addrs, routes4, default4, routes6, default6, initial, hosts, imp _ made⟩

theorem ipEvolvedStart_any {st : IpEvolvedState} (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st) :
    ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st :=
  ipEvolvedStart_imp (fun _ _ => trivial) start

theorem runs_any_start {Ev : Type} {Step : IpEvolvedState → Ev → IpEvolvedState → Prop} {log : List Ev} {st : IpEvolvedState}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) Step log st) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) Step log st :=
  runs_start_imp (fun _ => ipEvolvedStart_any) runs

end IpLayerTop
