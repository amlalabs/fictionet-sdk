import IpWork.Loops.Expiry

/-! # Composition of expiry work

The end-slot cost and preservation of the slot count are explicit
premises of this composition theorem. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.expire.work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) (E : Nat)
    (hEnd : ∀ st i t, Bounded (Ip.end_slot memoryMemoryInst st i t) E)
    (hFrame : ∀ st i t st' c, (Ip.end_slot memoryMemoryInst st i t).run = ok (st', c) →
      st'.reasm.count = st.reasm.count) :
    Bounded (Ip.expire memoryMemoryInst self now)
      (1 + fictionet_core.Counted.layer.call_time.cost +
        self.reasm.count.val * (1 + reasm.Reassembly.expired.cost + E)) := by
  unfold Ip.expire
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now)
    · intro t c h
      apply Bounded.bind_sub (Ip.expire_loop_rounds_le memoryMemoryInst self t 0#usize
        self.reasm.count.val E rfl (fun st i => hEnd st i t)
        (fun st i st' c => hFrame st i t st' c))
      · intro x c hx
        bound_done
      · simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
        omega
    · omega
  · omega

end fictionet_layer_ip.Counted
