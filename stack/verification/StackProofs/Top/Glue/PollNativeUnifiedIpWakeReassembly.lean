import IpLayer.Top.Runs.Routed
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! IP's wake, and the wake of its reassemblies alone, come at or before the deadline of every open
reassembly, also of one whose deadline has passed. The reassemblies are those of any state the rules
reach over IP's log: the log decides them (`ipNativeRoutedRuns_det`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerHost IpLayerQueue IpLayerReassemble IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- What IP answers for its reassemblies alone (`Reassembly.wake`). -/
theorem ipNativeUnifiedRel_reassembly_wake
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ w, reasm.Reassembly.wake (ipMem R MB) s.reasm = ok w ∧
      ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st →
        ∀ k r, (k, r) ∈ st.q.reasm → w.val ≠ U64.max ∧ w.val ≤ r.deadline := by
  obtain ⟨c, e4, e6, r4, r6, own, atSt⟩ := rel
  have inv := atSt.inv.shadowRouted.toEvolvedCleared
  obtain ⟨cfg, held⟩ := inv.reasm
  refine ⟨_, (reasm_wake_spec (ipMem R MB) cfg _ _ held).1, fun st runs k r inside => ?_⟩
  rw [(ipNativeRoutedRuns_det runs atSt.runsInit).2.2.2.2.1] at inside
  obtain ⟨due, finite⟩ := ipNativeEvolvedInv_earliest_le_first_timeout inv (k, r) inside
  exact ⟨finite.ne, due⟩

/-- What IP answers for all it has to do (`Ip.wake`). -/
theorem ipNativeUnifiedRel_wake_by_reassembly
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st →
        ∀ k r, (k, r) ∈ st.q.reasm → w.val ≠ U64.max ∧ w.val ≤ r.deadline := by
  obtain ⟨due, asked, before⟩ := ipNativeUnifiedRel_reassembly_wake rel
  obtain ⟨c, e4, e6, r4, r6, own, atSt⟩ := rel
  obtain ⟨w, run, wakes⟩ := IpEffect.ip_wake_effect (ipMem R MB) s (Or.inr ⟨⟨_, rfl⟩, _, rfl⟩)
    (let ⟨o, read, _⟩ := front_spec (ipMem R MB) s.host.icmp own.q.owed atSt.inv.shadowRouted.owed
     ⟨o, read⟩)
  refine ⟨w, run, fun st runs k r inside => ?_⟩
  obtain ⟨finite, early⟩ := before st runs k r inside
  have first := wakes.le_reassembly_wake asked
  have most : due.val ≤ U64.max := by scalar_tac
  exact ⟨by omega, by omega⟩

end StackGlue.Poll
