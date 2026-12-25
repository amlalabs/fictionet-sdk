import IpLayer.Top.Runs.TakenStep
import IpLayer.Top.Runs.TakenState
import StackProofs.Top.Glue.PollEntryIpEvolvedState

/-! A step of the RFC host with no time of its own keeps the open reassemblies, whatever their timeout. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {wide cfg : HostConfig} {ch : Whole.Choices}

/-- A step with no time of its own, or one that comes before `r` is due, keeps `r` when `r`
is unfinished and sound. -/
theorem takenStep_untimed_keeps {q q' : Whole.State} {e : Whole.Ev} {k : Key} {r : Reassembly}
    (hinv : IpLayerRuns.SpecInv q) (hs : TakenStep wide cfg ch q e q') (hmem : (k, r) ∈ q.reasm)
    (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (untimed : (Whole.whole (.fixed wide) ch).time e = none) : (k, r) ∈ q'.reasm :=
  takenStep_keeps_entry (t := r.deadline + 1) hinv hs hmem hun hsound
    (Nat.lt_succ_self _) (fun _ some' => by rw [untimed] at some'; cases some')
    (fun _ some' => by rw [untimed] at some'; cases some')

#print axioms takenStep_untimed_keeps

end StackGlue.Poll
