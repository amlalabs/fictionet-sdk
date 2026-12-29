import IpLayer.Top.Runs.FinishWitness
import StackProofs.Top.Glue.PollNativeUnifiedIpWakeReassembly

/-! What `ipNativeUnifiedRel_wake_by_reassembly` says of a host whose log is the first fragment of a
datagram, due at 60000 ms. Refused are a wake one millisecond after that deadline and no wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop IpLayerTop.FinishWitness
open FictionetSpec.Ip.Host
open Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {ctor : Whole.State → Prop} {s : StackDriven.IpState im} {h : List IpEv}

theorem fragment_wakes_by_deadline
    (rel : IpNativeUnifiedRel settings addresses [] [] noAddress6 ctor s [arrival] h) :
    ∃ w, (ipTakes im).LayerInst.wake s = ok w ∧ w.val ≤ 60000 := by
  obtain ⟨w, run, before⟩ := ipNativeUnifiedRel_wake_by_reassembly rel
  exact ⟨w, run, (before half half_reached.runsAny _ waiting (List.mem_singleton_self _)).2⟩

/-- Wrong: the wake is one millisecond late. -/
theorem fragment_wake_not_late (late : (ipTakes im).LayerInst.wake s = ok 60001#u64) :
    ¬ IpNativeUnifiedRel settings addresses [] [] noAddress6 ctor s [arrival] h := fun rel => by
  obtain ⟨w, run, before⟩ := fragment_wakes_by_deadline rel
  rw [← Library.ok_inj (late.symm.trans run)] at before
  exact absurd before (by decide)

/-- Wrong: IP asks for no wake while the reassembly is open. -/
theorem fragment_wake_not_never (never : (ipTakes im).LayerInst.wake s = ok core.num.U64.MAX) :
    ¬ IpNativeUnifiedRel settings addresses [] [] noAddress6 ctor s [arrival] h := fun rel => by
  obtain ⟨w, run, before⟩ := ipNativeUnifiedRel_wake_by_reassembly rel
  rw [← Library.ok_inj (never.symm.trans run)] at before
  exact (before half half_reached.runsAny _ waiting (List.mem_singleton_self _)).1
    (by simp [U64.rMax, U64.max, U64.numBits])

end StackGlue.Poll
