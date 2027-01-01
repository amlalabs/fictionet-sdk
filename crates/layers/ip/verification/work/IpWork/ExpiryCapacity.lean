import IpWork.FreeWork
import IpWork.ExpiryFrame

/-! # Cost of one slot maintenance call from the storage capacity

The optional report operations keep their explicit independent cost. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.end_slot_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) («at» : Std.Usize)
  (now : Std.U64) (N T : Nat)
    (hSize : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut
      self.reasm.memory = ok (s, back) → s.length ≤ N)
    (h4 : ∀ host r j, Bounded (v4.timed_out memoryMemoryInst host r j) T)
    (h6 : ∀ host r j t, Bounded (v6.timed_out memoryMemoryInst host r j t) T) :
    Bounded (Ip.end_slot memoryMemoryInst self «at» now) (40 + N + self.reasm.count.val + T) := by
  unfold Ip.end_slot
  bound_done_split

theorem Ip.expire_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) (N T : Nat)
    (hSize : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (s, back) → s.length ≤ N)
    (h4 : ∀ host r j, Bounded (v4.timed_out memoryMemoryInst host r j) T)
    (h6 : ∀ host r j t, Bounded (v6.timed_out memoryMemoryInst host r j t) T) :
    Bounded (Ip.expire memoryMemoryInst self now)
      (1 + fictionet_core.Counted.layer.call_time.cost +
        self.reasm.count.val * (1 + reasm.Reassembly.expired.cost + (40 + N + self.reasm.count.val + T))) := by
  unfold Ip.expire
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now)
    · intro _ c h
      refine Bounded.bind_lift fun t _ => ?_
      apply Bounded.bind_sub (Ip.expire_loop_rounds_le memoryMemoryInst self t 0#usize
        self.reasm.count.val (40 + N + self.reasm.count.val + T) rfl
        (fun st i hc => by
          apply Bounded.mono (Ip.end_slot_capacity_work memoryMemoryInst st i t N T
            (hSize st.reasm.memory) h4 h6)
          rw [hc])
        (fun st i _ _ h => Ip.end_slot_count memoryMemoryInst st i t h))
      · intro x c hx
        bound_done
      · simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
        omega
    · omega
  · omega

end fictionet_layer_ip.Counted
