import FictionetLayerIpCounted.Host_sends_from4
import IpWork.QueueDropCalls
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerIpCounted.Host_owed_hop4
import FictionetLayerIpCounted.Host_revalidate_owed_loop
import FictionetLayerIpCounted.Host_revalidated_owed_hop

/-! # What the recheck of the owed messages changes

`Host::revalidate_owed` changes the ICMP queue alone, and the queue it leaves
is no longer than the one it found (`revalidate_owed_shape`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace StackWork.RevalidateShape

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem move_message_len (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (src dst : Usize)
    (run : icmp.Icmp.move_message mem q src dst = ok q') : q'.len = q.len := by
  obtain ⟨c, counted⟩ := (Counted.icmp.Icmp.move_message.erase mem q src dst q').mp run
  exact (Counted.icmp.Icmp.move_message_sizes mem q q' src dst c counted).1

/-- The walk keeps at most one message a round. -/
theorem revalidate_owed_loop_kept
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (t : A4) (i : Usize)
    (t1 : A6) (i1 : Usize) (p : (U32 × (Option U32))) (t2 : (U128 × U128 × (Option U128)))
    (l l1 : icmp.Limit) (i2 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p1 : (U32 × U32))
    (i3 i4 default4 default6 : Usize) (i5 i6 i7 : U64) (t3 : R4) (t4 : R6) (i8 : U64) (i9 i10 : U32) (i11 : U8)
    (b : Bool) (i12 router : U32) (i13 i14 : Usize) (a : Array U32 8#usize) (a1 : Array U128 8#usize)
    (gr : reports.GroupReports) (t5 : P6) (p2 : (Usize × Usize)) (b1 b2 : Bool) (i15 : id4.Identifications) (i16 : id6.Identifications)
    (i17 : U32) (c1 : Configured6) (a2 : Acquiring) (t6 : P4) (p3 p4 : (Usize × Usize))
    (family : reasm.Version) (now : U64) (kept index : Usize)
    (r : Ms × Mb × Usize × Usize × Usize × Usize × Usize)
    (run : Host.revalidate_owed_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9
      i10 i11 b i12 router i13 i14 a a1 gr t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 family now kept index = ok r) :
    r.2.2.2.2.2.2.val ≤ kept.val + (i2.len.val - index.val) := by
  generalize hk : i2.len.val - index.val = k
  induction k using Nat.strong_induction_on generalizing i2 kept index with
  | _ k ih =>
    subst hk
    rw [Host.revalidate_owed_loop] at run
    split at run
    · rename_i more
      obtain ⟨next, hnext, nextVal⟩ := Loop.loopIndex_next index i2.len (by scalar_tac)
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨hop, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨index1, add, run⟩ := Library.bind_ok_inv run
        rw [hnext] at add
        obtain rfl := Library.ok_inj add
        have := ih _ (by scalar_tac) i2 kept next run rfl
        scalar_tac
      · obtain ⟨dst, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨moved, hmove, run⟩ := Library.bind_ok_inv run
        have len : moved.len = i2.len := by
          split at hmove
          · exact move_message_len mem i2 moved _ _ hmove
          · exact congrArg _ (Library.ok_inj hmove).symm
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨kept1, addKept, run⟩ := Library.bind_ok_inv run
        obtain ⟨index1, add, run⟩ := Library.bind_ok_inv run
        rw [hnext] at add
        obtain rfl := Library.ok_inj add
        have keptVal : kept1.val = kept.val + 1 := by
          have spec := UScalar.add_equiv kept 1#usize
          rw [addKept] at spec
          simpa using spec.2.1
        have := ih _ (by simp only [len]; scalar_tac) _ kept1 next run rfl
        simp only [len] at this
        scalar_tac
    · obtain rfl := Library.ok_inj run
      exact Nat.le_add_right _ _

/-- **The recheck changes the ICMP queue alone, and never makes it longer.** -/
theorem revalidate_owed_shape
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (family : reasm.Version)
    (run : Host.revalidate_owed mem host now family = ok host') :
    host' = { host with icmp := host'.icmp } ∧ host'.icmp.len.val ≤ host.icmp.len.val := by
  unfold Host.revalidate_owed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨r, loop, run⟩ := Library.bind_ok_inv run
  have short := revalidate_owed_loop_kept (run := loop)
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, by simpa using short⟩

end StackWork.RevalidateShape
