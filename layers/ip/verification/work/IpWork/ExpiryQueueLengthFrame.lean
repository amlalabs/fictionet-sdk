import IpWork.ReportQueueLengthFrame
import IpWork.ExpiryFrame

/-! # Queue length frame for abstract slot maintenance -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.end_slot_queue_len_le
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
  (now : Std.U64)
    {s' : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6} {c : Nat}
    (h : (Ip.end_slot memoryMemoryInst self «at» now).run = ok (s', c)) :
    s'.host.icmp.len.val ≤ self.host.icmp.len.val + 1 := by
  unfold Ip.end_slot at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  split at h <;> simp only [Counted.c_pure_bind_value] at h
  all_goals simp only [Counted.c_bind_ite] at h
  all_goals split at h
  all_goals obtain ⟨host', _, _, hHost, h, -⟩ := Counted.run_bind_inv_explicit h
  all_goals run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  all_goals
    first
    | rw [(Counted.run_pure_value_ok hHost).1]
      try dsimp only
      omega

    | split at hHost
      all_goals
        first
        | have hf := v4.timed_out_queue_len_le memoryMemoryInst _ _ _ _ _ _ hHost
          exact hf
        | have hf := v6.timed_out_queue_len_le memoryMemoryInst _ _ _ _ _ _ hHost
          exact hf

end fictionet_layer_ip.Counted
