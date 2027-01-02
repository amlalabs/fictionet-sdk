import IpWork.ExpiryCapacity
import IpWork.ExpiryInvariantLoop
import IpWork.ExpiryKept
import IpWork.V4TimeoutCapacity
import IpWork.V6ReportCallers

/-! # Maintenance work from actual storage capacities and table dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

def maintenanceHostBound (n v4 r4 g4 v6 r6 : Nat) : Nat :=
  (100000 + 3000 * n + 200 * v4 + 100 * r4 + v4 * (44 + 16 * v4 + 9 * r4) + v4 * (40 + 4 * r4 + 2 * g4 + 2 * v4) + (40 + 4 * r4 + 2 * g4 + 2 * v4)) +
  (20000 + 20 * n + fictionet_layer_ip.Counted.v6.reportBound v6 r6)

theorem Ip.end_slot_actual_work (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize) (now : U64) (N : Nat)
    (hRead : ∀ bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref self.reasm.memory = ok bytes → bytes.length ≤ N)
    (hMut : ∀ bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut self.reasm.memory = ok (bytes, back) →
      bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.end_slot mem self «at» now)
      (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.v4_len.val self.host.routes4_len.val
        self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) := by
  have room := roomForAnswerBound_mono waits.fits
  have h4 (clock j) : Bounded (v4.timed_out mem { self.host with now := clock } self.reasm j)
      (maintenanceHostBound N self.host.v4_len.val self.host.routes4_len.val
        self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) :=
    (v4.timed_out_capacity_work (host := { self.host with now := clock }) waits self.reasm j N hRead).mono (by
      unfold maintenanceHostBound; dsimp only; omega)
  have h6 (clock j t) : Bounded (v6.timed_out mem { self.host with now := clock } self.reasm j t)
      (maintenanceHostBound N self.host.v4_len.val self.host.routes4_len.val
        self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val) :=
    (v6.timed_out_capacity_work (host := { self.host with now := clock }) waits self.reasm j t N hRead).mono (by
      unfold maintenanceHostBound; dsimp only; omega)
  unfold Ip.end_slot
  bound_done_split

/-- `Room` is what is known of the reassembly octets, such as how many they are; ending a slot must keep it. -/
theorem Ip.expire_actual_work
  (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64) (N : Nat)
    (Room : Re → Prop)
    (hRead : ∀ a, Room a → ∀ bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a, Room a → ∀ bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (kept : ∀ st i t out cost, Room st.reasm.memory →
      (Ip.end_slot mem st i t).run = ok (out, cost) → Room out.reasm.memory)
    (starts : Room self.reasm.memory)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.expire mem self now)
      (1 + fictionet_core.Counted.layer.call_time.cost +
        self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
          (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.v4_len.val
            self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val +
            roomForAnswerBound self.host.icmp.count.val))) := by
  let P := fun st : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 =>
    (∃ n, HostKept mem n self.host st.host) ∧ icmp.Icmp.Waits mem st.host.icmp ∧ Room st.reasm.memory
  unfold Ip.expire
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now)
    · intro _ c h
      refine Bounded.bind_lift fun t _ => ?_
      apply Bounded.bind_sub (Ip.expire_loop_invariant_work mem self t 0#usize
        self.reasm.count.val (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val self.host.routes6_len.val +
          roomForAnswerBound self.host.icmp.count.val) P rfl ⟨⟨0, .refl⟩, waits, starts⟩
        (fun st i hc hp => by
          obtain ⟨⟨_, kept⟩, waits, room⟩ := hp
          have hw := Ip.end_slot_actual_work mem st i t N (hRead _ room) (hMut _ room) waits
          rw [hc, kept.v4, kept.routes4, kept.groups4, kept.v6, kept.routes6, kept.queue.count] at hw
          exact hw)
        (fun st i _ _ hr => Ip.end_slot_count mem st i t hr)
        (fun st i st' cost hp hr => by
          obtain ⟨⟨_, sizes⟩, waits, room⟩ := hp
          have ended := (Ip.end_slot_kept hr).host
          exact ⟨⟨_, sizes.trans ended⟩, ended.waits waits, kept _ _ _ _ _ room hr⟩))
      · intro x c hx
        bound_done
      · simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
        omega
    · omega
  · omega

end fictionet_layer_ip.Counted
