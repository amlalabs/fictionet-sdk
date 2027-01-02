import IpWork.ExpiryActual
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_prepare

/-! # Preparation work from actual queue and slot dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- `Room` is what is known of the reassembly octets, such as how many they are; ending a slot must keep it. -/
theorem Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare_actual_work
  (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64) (N : Nat)
    (Room : Re → Prop)
    (hRead : ∀ a, Room a → ∀ bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a, Room a → ∀ bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (rooms : ∀ st i t out cost, Room st.reasm.memory →
      (Ip.end_slot mem st i t).run = ok (out, cost) → Room out.reasm.memory)
    (starts : Room self.reasm.memory)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem self now)
      (1000 + self.host.icmp.len.val * icmp.Icmp.dropRound +
        (1 + fictionet_core.Counted.layer.call_time.cost +
          self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
            (40 + N + self.reasm.count.val + maintenanceHostBound N
              self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val
              self.host.v6_len.val self.host.routes6_len.val +
              roomForAnswerBound self.host.icmp.count.val)))) := by
  let Q := self.host.icmp.len.val * icmp.Icmp.dropRound
  let E := 1 + fictionet_core.Counted.layer.call_time.cost +
    self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
      (40 + N + self.reasm.count.val + maintenanceHostBound N
        self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val
        self.host.v6_len.val self.host.routes6_len.val + roomForAnswerBound self.host.icmp.count.val))
  change Bounded _ (1000 + Q + E)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (fictionet_core.Counted.layer.call_time.bounded now)
    · intro time _ _
      apply Bounded.bind_sub (K₁ := 0)
      · bound_done_split
      · intro wake _ _
        apply Bounded.bind_lift
        intro bits _
        apply Bounded.bind_sub (K₁ := Host.set_now.cost)
        · apply Bounded.ite_same
          · intro _
            exact Host.set_now.bounded _ _ _
          · intro _
            exact Bounded.pure_le _ _
        · intro host _ hRun
          have set : Clocked mem self.host host := by
            split at hRun
            · have set := Host.set_now_clocked hRun
              exact ⟨by same_sizes set.toHostKept, set.icmp⟩
            · rw [(Counted.run_pure_value_ok hRun).1]
              exact ⟨⟨.refl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          apply Bounded.bind_sub (Host.path_mtu_clock.bounded mem _ time)
          · intro clocked _ hClock
            have clock := set.trans (Host.path_mtu_clock_clocked hClock)
            apply Bounded.bind_sub (K₁ := 100 + Q)
            · apply Bounded.ite_same
              · intro _
                have hSettle := Host.settle_owed.work (mem := mem) clocked time
                rw [clock.len] at hSettle
                exact hSettle
              · intro _
                exact Bounded.pure_le _ _
            · intro settled _ hSettled
              have kept : HostKept mem 0 self.host settled := by
                split at hSettled
                · exact clock.toHostKept.trans (Host.settle_owed_kept hSettled)
                · rw [(Counted.run_pure_value_ok hSettled).1]
                  exact clock.toHostKept
              have hExpire (t) : Bounded (Ip.expire mem { self with host := settled } t) E := by
                have work := Ip.expire_actual_work mem { self with host := settled } t N Room hRead hMut rooms starts (kept.waits waits)
                dsimp only at work
                rw [kept.v4, kept.routes4, kept.groups4, kept.v6, kept.routes6, kept.queue.count] at work
                exact work
              apply Bounded.bind_sub (K₁ := 50 + E)
              · bound_done_split
              · intro final _ _
                bound_done_split
              · try cost_norm
                omega
            · try cost_norm
              omega
          · try cost_norm
            omega
        · try cost_norm
          omega
      · omega
    · try cost_norm
      omega
  · omega

end fictionet_layer_ip.Counted
