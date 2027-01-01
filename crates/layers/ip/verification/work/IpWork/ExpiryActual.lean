import IpWork.V4TimeoutCapacity
import IpWork.V6ReportCallers
import IpWork.ExpiryCapacity
import IpWork.ExpiryTableFrame
import IpWork.ExpiryQueueBound
import IpWork.ExpiryInvariantLoop

/-! # Maintenance work from actual storage capacities and table dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

def maintenanceHostBound (n size v4 r4 g4 v6 r6 : Nat) : Nat :=
  (100000 + 2000 * n + 1000 * size + 200 * v4 + 100 * r4 + v4 * (44 + 16 * v4 + 9 * r4) + v4 * (40 + 4 * r4 + 2 * g4 + 2 * v4) + (40 + 4 * r4 + 2 * g4 + 2 * v4)) +
  (20000 + 20 * n + fictionet_layer_ip.Counted.v6.reportBound size v6 r6)

theorem Ip.end_slot_actual_work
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
  (now : Std.U64) (N : Nat)
    (hRead : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref self.reasm.memory =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut self.reasm.memory =
      ok (bytes, back) → bytes.length ≤ N)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (Ip.end_slot memoryMemoryInst self «at» now)
      (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) := by
  have room := roomForAnswerBound_mono fits
  have h4 : ∀ clock j,
      Bounded (v4.timed_out memoryMemoryInst { self.host with now := clock } self.reasm j)
        (maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) := by
    intro clock j
    apply Bounded.mono (v4.timed_out_capacity_work memoryMemoryInst
      { self.host with now := clock } self.reasm j N hRead)
    dsimp only
    unfold maintenanceHostBound
    omega
  have h6 : ∀ clock j t,
      Bounded (v6.timed_out memoryMemoryInst { self.host with now := clock } self.reasm j t)
        (maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) := by
    intro clock j t
    apply Bounded.mono (v6.timed_out_capacity_work memoryMemoryInst
      { self.host with now := clock } self.reasm j t N hRead)
    dsimp only
    unfold maintenanceHostBound
    omega
  unfold Ip.end_slot
  bound_done_split

/-- `Room` is what is known of the reassembly octets, such as how many they are; ending a slot must keep it. -/
theorem Ip.expire_actual_work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) (N : Nat)
    (Room : Clause0_Reassembly → Prop)
    (hRead : ∀ a, Room a → ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a, Room a → ∀ bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (kept : ∀ st i t out cost, Room st.reasm.memory →
      (Ip.end_slot memoryMemoryInst st i t).run = ok (out, cost) → Room out.reasm.memory)
    (starts : Room self.reasm.memory)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (Ip.expire memoryMemoryInst self now)
      (1 + fictionet_core.Counted.layer.call_time.cost +
        self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
          (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val))) := by
  let P := fun st : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6
      Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6 =>
    maintenanceHostBound N st.host.icmp.size.val st.host.v4_len.val st.host.routes4_len.val st.host.groups4_len.val st.host.v6_len.val st.host.routes6_len.val = maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val ∧
      st.host.icmp.count = self.host.icmp.count ∧ st.host.icmp.len.val ≤ st.host.icmp.count.val ∧
        Room st.reasm.memory
  unfold Ip.expire
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now)
    · intro _ c h
      refine Bounded.bind_lift fun t _ => ?_
      apply Bounded.bind_sub (Ip.expire_loop_invariant_work memoryMemoryInst self t 0#usize
        self.reasm.count.val (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.icmp.size.val self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) P rfl ⟨rfl, rfl, fits, starts⟩
        (fun st i hc hp => by
          obtain ⟨work, slots, bounded, room⟩ := hp
          have hw := Ip.end_slot_actual_work memoryMemoryInst st i t N (hRead _ room) (hMut _ room) bounded
          rw [hc, work, slots] at hw
          exact hw)
        (fun st i _ _ hr => Ip.end_slot_count memoryMemoryInst st i t hr)
        (fun st i st' cost hp hr => by
          obtain ⟨h4, h6, hr4, hr6, hg4, _⟩ := Ip.end_slot_table_sizes memoryMemoryInst st i t hr
          have hs := Ip.end_slot_queue_size memoryMemoryInst st i t hr
          obtain ⟨work, slots, bounded, room⟩ := hp
          have queue := Ip.end_slot_keeps_queue_capacity bounded hr
          refine ⟨?_, queue.1.trans slots, ?_, kept _ _ _ _ _ room hr⟩
          · rw [h4, h6, hr4, hr6, hg4, hs]
            exact work
          · rw [queue.1]
            exact queue.2))
      · intro x c hx
        bound_done
      · simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
        omega
    · omega
  · omega

end fictionet_layer_ip.Counted
