import FictionetLayerIpCounted.Host_sends_from4
import IpWork.Waits
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerIpCounted.Host_owed_hop4
import FictionetLayerIpCounted.Host_revalidate_owed_loop
import FictionetLayerIpCounted.Host_revalidated_owed_hop

/-! # What the recheck of the owed messages changes

`Host::revalidate_owed` changes the ICMP queue alone, and the queue it leaves
is no longer than the one it found, with every message as short
(`revalidate_owed_shape`). -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_ip

set_option autoImplicit false

namespace StackWork.RevalidateShape

variable {M : Type} {A4 : Type} {A6 : Type} {R4 : Type} {R6 : Type}
  {Sl : Type} {Re : Type} {Ms : Type} {Mb : Type} {P4 : Type} {P6 : Type}

/-- The walk keeps at most one message a round, and the ring's fields but the storage. -/
private theorem revalidate_owed_loop_keeps
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (t : A4) (i : Usize)
    (t1 : A6) (i1 : Usize) (p : (U32 × (Option U32))) (t2 : (U128 × U128 × (Option U128)))
    (l l1 : icmp.Limit) (i2 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p1 : (U32 × U32))
    (i3 i4 default4 default6 : Usize) (i5 i6 i7 : U64) (t3 : R4) (t4 : R6) (i8 : U64) (i9 i10 : U32) (i11 : U8)
    (b : Bool) (i12 router : U32) (i13 i14 : Usize) (a : Array U32 8#usize) (a1 : Array U128 8#usize)
    (gr : reports.GroupReports) (t5 : P6) (p2 : (Usize × Usize)) (b1 b2 : Bool) (i15 : id4.Identifications) (i16 : id6.Identifications)
    (i17 : U32) (c1 : Configured6) (a2 : Acquiring) (t6 : P4) (p3 p4 : (Usize × Usize))
    (family : reasm.Version) (now : U64) (last kept index : Usize)
    (out) (cost : Nat)
    (run : (Counted.Host.revalidate_owed_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 default4 default6 i5 i6 i7 t3 t4 i8 i9
      i10 i11 b i12 router i13 i14 a a1 gr t5 p2 b1 b2 i15 i16 i17 c1 a2 t6 p3 p4 family now last kept index).run =
        ok (out, cost)) : ∃ queue bytes end_ left,
      out = (queue, bytes, i2.count, i2.most, i2.kept, i2.limit, i2.start, i2.len, i2.tail, end_, left) ∧
        left.val ≤ kept.val + (i2.len.val - index.val) ∧
        (Counted.icmp.Icmp.Waits mem i2 → Counted.icmp.Icmp.Waits mem { i2 with queue, bytes }) := by
  generalize hk : i2.len.val - index.val = k
  induction k using Nat.strong_induction_on generalizing i2 last kept index cost with
  | _ k ih =>
    subst hk
    rw [Counted.Host.revalidate_owed_loop] at run
    split at run
    · have more : index.val < i2.len.val := by scalar_tac
      have next {i after : Usize} (on : i + 1#usize = ok after) : after.val = i.val + 1 := _root_.Counted.uscalar_add_ok on
      run_walk run
      · have on := next (by assumption : index + 1#usize = ok _)
        obtain ⟨queue, bytes, end_, left, rfl, few, still⟩ := ih _ (by omega) _ _ _ _ _ run rfl
        exact ⟨queue, bytes, end_, left, rfl, by omega, still⟩
      · have on := next (by assumption : index + 1#usize = ok _)
        have grew := next (by assumption : kept + 1#usize = ok _)
        obtain ⟨same, moved⟩ := Counted.icmp.Icmp.move_message_keeps (by assumption)
        have len := congrArg (·.len.val) same
        obtain ⟨queue, bytes, end_, left, rfl, few, still⟩ := ih _ (by dsimp only at len ⊢; omega) _ _ _ _ _ run rfl
        refine ⟨queue, bytes, end_, left, by rw [same], by dsimp only at len few; omega, fun waits => ?_⟩
        have next := still ((moved waits).rewrite (by assumption) (by assumption) (by rfl))
        rw [same] at next
        exact next
    · exact ⟨_, _, _, _, (_root_.Counted.run_pure_value_ok run).1, Nat.le_add_right _ _, id⟩

/-- **The recheck changes the ICMP queue alone, and never makes it longer.** -/
theorem revalidate_owed_shape
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (family : reasm.Version)
    (run : Host.revalidate_owed mem host now family = ok host') :
    host' = { host with icmp := host'.icmp } ∧ host'.icmp.len.val ≤ host.icmp.len.val ∧
      Counted.icmp.Icmp.Kept mem host.icmp host'.icmp := by
  obtain ⟨_, run⟩ := (Counted.Host.revalidate_owed.erase mem host now family host').mp run
  unfold Counted.Host.revalidate_owed at run
  run_walk run
  obtain ⟨queue, bytes, end_, left, same, few, still⟩ := revalidate_owed_loop_keeps (run := by assumption)
  cases same
  run_walk run
  have short : left.val ≤ host.icmp.len.val := by simpa using few
  have kept := Counted.icmp.Icmp.keep_keeps (by assumption)
  rw [(_root_.Counted.run_pure_value_ok run).1, kept]
  exact ⟨rfl, short, rfl, fun waits => ⟨waits.law, short.trans waits.fits, (still waits).short⟩⟩

end StackWork.RevalidateShape
