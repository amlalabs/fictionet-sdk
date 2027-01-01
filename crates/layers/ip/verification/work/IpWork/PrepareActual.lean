import IpWork.ExpiryActual
import IpWork.QueueFrontCalls
import IpWork.ClockCapacityFrame
import IpWork.SettlementCapacityFrame
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_prepare

/-! # Preparation work from actual queue and slot dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- `Room` is what is known of the reassembly octets, such as how many they are; ending a slot must keep it. -/
theorem Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare_actual_work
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
    Bounded (Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare memoryMemoryInst self now)
      (1000 + self.host.icmp.len.val * icmp.Icmp.dropRound +
        (1 + fictionet_core.Counted.layer.call_time.cost +
          self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
            (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.icmp.size.val
              self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val
              self.host.v6_len.val self.host.routes6_len.val +
              roomForAnswerBound self.host.icmp.count.val)))) := by
  let Q := self.host.icmp.len.val * icmp.Icmp.dropRound
  let E := 1 + fictionet_core.Counted.layer.call_time.cost +
    self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
      (40 + N + self.reasm.count.val + maintenanceHostBound N self.host.icmp.size.val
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
        · intro host c hRun
          have hHost : host.icmp.len = self.host.icmp.len ∧
              host.icmp.size = self.host.icmp.size ∧ host.v4_len = self.host.v4_len ∧
              host.routes4_len = self.host.routes4_len ∧ host.groups4_len = self.host.groups4_len ∧
              host.v6_len = self.host.v6_len ∧ host.routes6_len = self.host.routes6_len ∧
              host.groups6_len = self.host.groups6_len := by
            split at hRun
            · exact Host.set_now_capacity_sizes memoryMemoryInst
                { self.host with want_wake := wake } time hRun
            · rw [(Counted.run_pure_value_ok hRun).1]
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hostCount : host.icmp.count = self.host.icmp.count := by
            split at hRun
            · exact Host.set_now_queue_count (host := { self.host with want_wake := wake }) hRun
            · rw [(Counted.run_pure_value_ok hRun).1]
          obtain ⟨hl, hs, hv4, hr4, hg4, hv6, hr6, hg6⟩ := hHost
          apply Bounded.bind_sub (Host.path_mtu_clock.bounded memoryMemoryInst _ time)
          · intro clocked _ hClock
            have hFrame : clocked.icmp.len = host.icmp.len ∧
                clocked.icmp.size = host.icmp.size ∧ clocked.v4_len = host.v4_len ∧
                clocked.routes4_len = host.routes4_len ∧ clocked.groups4_len = host.groups4_len ∧
                clocked.v6_len = host.v6_len ∧ clocked.routes6_len = host.routes6_len ∧
                clocked.groups6_len = host.groups6_len :=
              Host.path_mtu_clock_capacity_sizes memoryMemoryInst _ time hClock
            obtain ⟨hl', hs', hv4', hr4', hg4', hv6', hr6', hg6'⟩ := hFrame
            have clockCount := (Host.path_mtu_clock_queue_count hClock).trans hostCount
            have clockFits : clocked.icmp.len.val ≤ clocked.icmp.count.val := by
              rw [hl', hl, clockCount]
              exact fits
            apply Bounded.bind_sub (K₁ := 100 + Q)
            · apply Bounded.ite_same
              · intro _
                have hSettle := Host.settle_owed.work memoryMemoryInst clocked time
                rw [hl', hl] at hSettle
                exact hSettle
              · intro _
                exact Bounded.pure_le _ _
            · intro settled _ hSettled
              have hSet : settled.icmp.size = clocked.icmp.size ∧
                  settled.v4_len = clocked.v4_len ∧ settled.routes4_len = clocked.routes4_len ∧
                  settled.groups4_len = clocked.groups4_len ∧ settled.v6_len = clocked.v6_len ∧
                  settled.routes6_len = clocked.routes6_len ∧ settled.groups6_len = clocked.groups6_len := by
                split at hSettled
                · exact Host.settle_owed_capacity_sizes memoryMemoryInst _ _ hSettled
                · rw [(Counted.run_pure_value_ok hSettled).1]
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨hs'', hv4'', hr4'', hg4'', hv6'', hr6'', hg6''⟩ := hSet
              have capacity : settled.icmp.count = clocked.icmp.count ∧
                  settled.icmp.len.val ≤ clocked.icmp.count.val := by
                split at hSettled
                · exact Host.settle_owed_keeps_capacity clockFits hSettled
                · rw [(Counted.run_pure_value_ok hSettled).1]
                  exact ⟨rfl, clockFits⟩
              have settledFits : settled.icmp.len.val ≤ settled.icmp.count.val := by
                rw [capacity.1]
                exact capacity.2
              have hExpire : ∀ t, Bounded
                  (Ip.expire memoryMemoryInst { self with host := settled } t) E := by
                intro t
                have hw := Ip.expire_actual_work memoryMemoryInst
                  { self with host := settled } t N Room hRead hMut kept starts settledFits
                dsimp only at hw
                rw [hs'', hs', hs, hv4'', hv4', hv4, hr4'', hr4', hr4,
                  hg4'', hg4', hg4, hv6'', hv6', hv6, hr6'', hr6', hr6, capacity.1, clockCount] at hw
                exact hw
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
