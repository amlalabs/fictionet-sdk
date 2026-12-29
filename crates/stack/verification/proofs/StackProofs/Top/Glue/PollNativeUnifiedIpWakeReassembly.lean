import IpLayer.Top.Runs.Routed
import IpLayer.Top.WakeReassembly
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! IP's wake comes at or before the deadline of every open reassembly, also of one whose deadline has
passed. The reassemblies are those of any state the rules reach over IP's log: the log decides them
(`ipNativeRoutedRuns_det`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- What IP answers for all it has to do (`Ip.wake`). -/
theorem ipNativeUnifiedRel_wake_by_reassembly
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ w, (ipTakes im).LayerInst.wake s = ok w ∧
      ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st →
        ∀ k r, (k, r) ∈ st.q.reasm → w.val ≠ U64.max ∧ w.val ≤ r.deadline := by
  obtain ⟨c, e4, e6, r4, r6, own, atSt⟩ := rel
  obtain ⟨w, run, before⟩ := IpLayerTop.wake_le_reassembly atSt.inv.routed
  refine ⟨w, run, fun st runs k r inside => ?_⟩
  rw [(ipNativeRoutedRuns_det runs atSt.runsInit).2.2.2.2.1] at inside
  exact before k r inside

end StackGlue.Poll
