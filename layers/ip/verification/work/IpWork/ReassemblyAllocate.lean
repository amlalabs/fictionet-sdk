import IpWork.ReassemblyScans
import IpWork.ScanCalls
import IpWork.ExpiryFrame
import FictionetLayerIpCounted.reasm_Reassembly_first_free_loop
import FictionetLayerIpCounted.reasm_Reassembly_open
import FictionetLayerIpCounted.v4_slot_for

/-! # Work of storage lookup and allocation -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.reasm.Reassembly.open
namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.open_count
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (now timeout : U64)
    (out : Usize × reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
    (run : (reasm.Reassembly.open mem self key now timeout).run = ok (out, c)) :
    out.2.count = self.count := by
  unfold reasm.Reassembly.open at run
  run_walk run
  all_goals rw [(Counted.run_pure_value_ok run).1]

/-- The work of `v4.slot_for`: a lookup and an opening. -/
theorem v4.slot_for.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (gathered : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (key : reasm.Key) (now timeout_ms : Std.U64) :
    Bounded (v4.slot_for memoryMemoryInst gathered key now timeout_ms)
      (15 + 3 * gathered.count.val) := by
  unfold v4.slot_for
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (reasm.Reassembly.find.work memoryMemoryInst gathered key)
    · intro found _ _
      apply Bounded.ite_same
      · intro _; bound_done
      · intro _
        apply Bounded.mono (reasm.Reassembly.open.work memoryMemoryInst gathered key now timeout_ms)
        bound_le
    · bound_le
  · bound_le

end fictionet_layer_ip.Counted
