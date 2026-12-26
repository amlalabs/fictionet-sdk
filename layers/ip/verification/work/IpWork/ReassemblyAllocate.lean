import IpWork.ReassemblyScans
import IpWork.ScanCalls
import IpWork.ExpiryFrame
import IpWork.FreeWork
import FictionetLayerIpCounted.reasm_Reassembly_first_free_loop
import FictionetLayerIpCounted.reasm_put_last_in_loop
import FictionetLayerIpCounted.reasm_Reassembly_put_last
import FictionetLayerIpCounted.reasm_Reassembly_open
import FictionetLayerIpCounted.reasm_Reassembly_oldest_loop
import FictionetLayerIpCounted.reasm_Reassembly_open_oldest
import FictionetLayerIpCounted.v4_slot_for

/-! # Work of storage lookup and allocation -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.put_last_in_loop_rounds_le (slots : Slice reasm.Slot) (count turn other : Usize) :
    Bounded (reasm.put_last_in_loop slots count turn other) (count.val - other.val) := by
  generalize hk : count.val - other.val = k
  induction k using Nat.strong_induction_on generalizing slots other with
  | _ k ih =>
    subst hk
    rw [reasm.put_last_in_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next other count (by scalar_tac)
      have IH : ∀ s, Bounded (reasm.put_last_in_loop s count turn nxt) (count.val - nxt.val) :=
        fun s => ih _ (by scalar_tac) s nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.put_last_in.work (slots : Slice reasm.Slot) (count «at» turn : Usize) :
    Bounded (reasm.put_last_in slots count «at» turn) (1 + count.val) := by
  have hLoop := reasm.put_last_in_loop_rounds_le slots count turn 0#usize
  unfold reasm.put_last_in
  bound_walk
  all_goals
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem reasm.Reassembly.put_last.work
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize) :
    Bounded (reasm.Reassembly.put_last mem self «at») (4 + self.count.val) := by
  unfold reasm.Reassembly.put_last
  bound_done

theorem reasm.Reassembly.put_last_count
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize)
  (out : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
  (run : (reasm.Reassembly.put_last mem self «at»).run = ok (out, c)) :
    out.count = self.count := by
  unfold reasm.Reassembly.put_last at run
  run_walk run
  rw [(Counted.run_pure_value_ok run).1]

theorem reasm.Reassembly.oldest_loop_rounds_le (count : Usize) (slots : Slice reasm.Slot)
    (best turn j : Usize) :
    Bounded (reasm.Reassembly.oldest_loop count slots best turn j) (count.val - j.val) := by
  generalize hk : count.val - j.val = k
  induction k using Nat.strong_induction_on generalizing best turn j with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.oldest_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j count (by scalar_tac)
      have IH : ∀ b t, Bounded (reasm.Reassembly.oldest_loop count slots b t nxt) (count.val - nxt.val) :=
        fun b t => ih _ (by scalar_tac) b t nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.Reassembly.oldest.work
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Bounded (reasm.Reassembly.oldest mem self) (2 + self.count.val) := by
  have hLoop := reasm.Reassembly.oldest_loop_rounds_le self.count
  unfold reasm.Reassembly.oldest
  bound_done

theorem reasm.Reassembly.open.work
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (key : reasm.Key) (now timeout : U64) :
    Bounded (reasm.Reassembly.open mem self key now timeout) (10 + 2 * self.count.val) := by
  unfold reasm.Reassembly.open
  bound_done

theorem reasm.Reassembly.open_count
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (key : reasm.Key) (now timeout : U64)
  (out : Usize × reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
  (run : (reasm.Reassembly.open mem self key now timeout).run = ok (out, c)) :
    out.2.count = self.count := by
  unfold reasm.Reassembly.open at run
  run_walk run
  all_goals
    first
    | exact (Counted.run_pure_value_ok run).1 ▸ rfl
    | (rw [(Counted.run_pure_value_ok run).1]; dsimp only
       exact reasm.Reassembly.put_last_count mem self _ _ _ (by assumption))

theorem reasm.Reassembly.open_oldest_count
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (key : reasm.Key) (now timeout : U64)
  (out : Usize × reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
  (run : (reasm.Reassembly.open_oldest mem self key now timeout).run = ok (out, c)) :
    out.2.count = self.count := by
  unfold reasm.Reassembly.open_oldest at run
  run_walk run
  all_goals
    first
    | exact (Counted.run_pure_value_ok run).1 ▸ rfl
    | (have hopen := reasm.Reassembly.open_count mem _ key now timeout _ _ run
       have hfree := reasm.Reassembly.free_count mem self _ (by assumption)
       exact hopen.trans hfree)

theorem reasm.Reassembly.open_oldest.work
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (key : reasm.Key) (now timeout : U64) {N : Nat}
  (hSize : ∀ s back,
    mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut self.memory = ok (s, back) →
      s.length ≤ N) :
    Bounded (reasm.Reassembly.open_oldest mem self key now timeout)
      (45 + N + 4 * self.count.val) := by
  unfold reasm.Reassembly.open_oldest
  apply Bounded.bind_tick_sub
  · apply Bounded.ite_same
    · intro _; exact Bounded.pure_le _ _
    · intro _
      apply Bounded.bind_sub (reasm.Reassembly.oldest.work mem self) _ (by bound_le)
      intro oldest _ _
      apply Bounded.ite_same
      · intro _; exact Bounded.pure_le _ _
      · intro _
        apply Bounded.bind_sub (reasm.Reassembly.free.work mem self oldest hSize) _ (by bound_le)
        intro self1 _ hFree
        have hc := reasm.Reassembly.free_count mem self oldest hFree
        apply Bounded.mono (reasm.Reassembly.open.work mem self1 key now timeout)
        rw [hc]; bound_le
  · bound_le

/-- The work of `v4.slot_for`: lookup, opening a free slot, or freeing and opening the oldest. -/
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
  (key : reasm.Key) (now timeout_ms : Std.U64) (N : Nat)
  (hMut : ∀ a s back,
    memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (s, back) →
      s.length ≤ N) :
    Bounded (v4.slot_for memoryMemoryInst gathered key now timeout_ms)
      (70 + N + 9 * gathered.count.val) := by
  unfold v4.slot_for
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (reasm.Reassembly.find.work memoryMemoryInst gathered key) _ (by bound_le)
    intro found _ _
    apply Bounded.ite_same
    · intro _; bound_done
    · intro _
      apply Bounded.bind_sub (reasm.Reassembly.open.work memoryMemoryInst gathered key now timeout_ms) _ (by bound_le)
      rintro ⟨at_, gathered1⟩ _ hOpen
      have hc := reasm.Reassembly.open_count memoryMemoryInst gathered key now timeout_ms (at_, gathered1) _ hOpen
      dsimp only at hc ⊢
      apply Bounded.ite_same
      · intro _; exact Bounded.pure_le _ _
      · intro _
        apply Bounded.mono (reasm.Reassembly.open_oldest.work memoryMemoryInst gathered1 key now timeout_ms (hMut gathered1.memory))
        rw [hc]; bound_le
  · bound_le

end fictionet_layer_ip.Counted
