import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import IpWork.ReadV6Helpers

/-! # Work of expiry reads from their fixed costs

The report call still has an independent cost. -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

theorem v6.timed_out.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (gathered : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («at» : Std.Usize) (now : Std.U64) (N W : Nat)
  (hSize : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bytes → bytes.length ≤ N)
  (hReport : ∀ host t cast invoking report,
    Bounded (v6.report memoryMemoryInst host t cast invoking report) W) :
    Bounded (v6.timed_out memoryMemoryInst host gathered «at» now) (20000 + 20 * N + W) := by
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst gathered «at» N hSize
  unfold v6.timed_out
  bound_done_split

end fictionet_layer_ip.Counted
