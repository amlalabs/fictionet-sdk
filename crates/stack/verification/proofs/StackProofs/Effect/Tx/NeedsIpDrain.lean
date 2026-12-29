import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.tx_Stack_needs_ip_drain
import IpLayer.Effect.Ip.Wake
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Prepare
import LinkLayer.Lemmas.U64
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Tx.PrepareIp

open Aeneas Aeneas.Std Result
open fictionet_stack
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {R MB : Usize}

/-- `needs_ip_drain` reads the reassembly wake, then compares the queue and the clocks. -/
theorem needs_ip_drain_eq (self : stackOn! lm R MB) :
    tx.Stack.needs_ip_drain lm.mem self = (do
  let i ←
    fictionet_layer_ip.reasm.Reassembly.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      self.ip.reasm
  let queued := (self.ip.host.icmp.len ||| self.ip.host.routes4_len) ||| self.ip.host.routes6_len
  ok ((queued != 0#usize || (i <= self.last_now)) || (self.ip.host.want_wake <= self.last_now))) := by
  unfold tx.Stack.needs_ip_drain
  simp only [lift, Std.bind_ok]

end StackEffect.Tx

namespace StackDifftest

variable {R MB : Usize}

/-- Whenever `Ip.wake s.ip ≤ s.last_now` (whether from queued ICMP replies,
    expired reassembly slots, or a send retry),
    `tx.Stack.needs_ip_drain s` returns `ok true`. With no queued ICMP
    or expiring reassembly or routes, preparation clears a due send retry
    and leaves no IP deadline. -/
theorem needs_ip_drain_complete_rfc {m : LinkMemory} (s : stackOn! m R MB) :
    (∀ w,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_ip_drain m.mem s = ok true) ∧
    (0 < s.ip.host.want_wake.val →
      s.ip.host.want_wake.val ≤ s.last_now.val →
      s.ip.host.icmp.len = 0#usize →
      s.ip.host.routes4_len = 0#usize →
      s.ip.host.routes6_len = 0#usize →
      s.ip.reasm.earliest = core.num.U64.MAX →
      FictionetSpec.Ip.ipv6MinMtu ≤ s.ip.host.config.mtu.val →
      ∃ s', tx.Stack.prepare_ip m.mem s = ok (none, s') ∧
        s'.ip.host.want_wake = core.num.U64.MAX ∧
        FictionetSpec.Ip.ipv6MinMtu ≤ s'.ip.host.config.mtu.val ∧
        ∃ deadline,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            s'.ip = ok deadline ∧
          deadline = core.num.U64.MAX) := by
  let mem := StackEffect.stackMem R MB
  constructor
  · intro w hwake hdue
    rw [StackEffect.Tx.needs_ip_drain_eq]
    unfold fictionet_layer_ip.reasm.Reassembly.wake
    rw [Std.bind_ok]
    by_cases queued : ((s.ip.host.icmp.len ||| s.ip.host.routes4_len) ||| s.ip.host.routes6_len) = 0#usize
    · have noIcmp : s.ip.host.icmp.len.val = 0 := by
        have bits := congrArg UScalar.val queued
        simp only [UScalar.val_or] at bits
        exact (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp bits).1).1
      have noRoutes : s.ip.host.routes4_len = 0#usize ∧ s.ip.host.routes6_len = 0#usize := by
        have bits := congrArg UScalar.val queued
        simp only [UScalar.val_or] at bits
        obtain ⟨some4, none6⟩ := Nat.or_eq_zero_iff.mp bits
        exact ⟨UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp some4).2, UScalar.eq_of_val_eq none6⟩
      obtain ⟨w', wakeRun, atWake⟩ := IpEffect.ip_wake_quiet mem s.ip noRoutes noIcmp
      rw [hwake, Result.ok.injEq] at wakeRun
      subst w'
      by_cases want : s.ip.host.want_wake ≤ s.last_now
      · simp [want]
      · have dueReassembly : s.ip.reasm.earliest ≤ s.last_now := by
          change s.ip.reasm.earliest.val ≤ s.last_now.val
          change ¬ s.ip.host.want_wake.val ≤ s.last_now.val at want
          omega
        simp [dueReassembly, queued]
    · simp [queued]
  · intro hpos hle hicmp hr4 hr6 hreasm hmtu
    have hwant_step :
        (if s.ip.host.want_wake != core.num.U64.MAX then do
            let eff ← if IpLayerHost.callNow s.last_now > s.ip.host.now then ok (IpLayerHost.callNow s.last_now)
              else ok s.ip.host.now
            if s.ip.host.want_wake = 0#u64 then
              let i1 ← core.num.U64.MAX - 1#u64
              if eff < i1 then eff + 1#u64 else ok i1
            else if s.ip.host.want_wake <= eff then ok core.num.U64.MAX else ok s.ip.host.want_wake
          else ok s.ip.host.want_wake) = ok core.num.U64.MAX := by
      by_cases hmax : s.ip.host.want_wake = core.num.U64.MAX
      · simp [hmax]
      · have hne_max : (s.ip.host.want_wake != core.num.U64.MAX) = true := by
          simp [hmax]
        have hne0 : ¬ (s.ip.host.want_wake = 0#u64) := by
          intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
        simp only [hne_max, ↓reduceIte]
        have hle_c : s.ip.host.want_wake.val ≤ (IpLayerHost.callNow s.last_now).val := by
          rw [IpLayerHost.callNow_val]
          have hne : s.ip.host.want_wake.val ≠ U64.max := fun h =>
            hmax (UScalar.eq_of_val_eq (by rw [h, LinkLayerState.u64_max_val]))
          have hb : s.ip.host.want_wake.val ≤ U64.max := by scalar_tac
          omega
        by_cases hgt : IpLayerHost.callNow s.last_now > s.ip.host.now
        · have hle' : s.ip.host.want_wake <= IpLayerHost.callNow s.last_now := hle_c
          simp only [hgt, ↓reduceIte, Std.bind_ok, hne0, hle']
        · have hnow_ge : (IpLayerHost.callNow s.last_now).val ≤ s.ip.host.now.val := by
            have : ¬ (s.ip.host.now.val < (IpLayerHost.callNow s.last_now).val) := hgt; omega
          have hle' : s.ip.host.want_wake <= s.ip.host.now := by
            show s.ip.host.want_wake.val ≤ s.ip.host.now.val; omega
          simp only [hgt, ↓reduceIte, Std.bind_ok, hne0, hle']
    let h0 := { s.ip.host with want_wake := core.num.U64.MAX }
    let memInst := (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    have hclk : ∃ h1, fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now) = ok h1 ∧
        h1 = { h0 with now := h1.now } := by
      rw [IpLayerPmtu.path_mtu_clock_eq]
      by_cases hact : h0.has_pmtu4 || h0.has_pmtu6
      · obtain ⟨eff, h1, htick⟩ := IpLayerHost.host_tick_val memInst h0 (Machines.callNow s.last_now)
        exact ⟨h1, by simp [hact, htick.run], by rw [htick.host_eq]⟩
      · exact ⟨h0, by simp [hact], rfl⟩
    obtain ⟨h1, hclk_run, hclk_frame⟩ := hclk
    have hicmp1 : h1.icmp.len = 0#usize := by rw [hclk_frame]; exact hicmp
    have hwant1 : h1.want_wake = core.num.U64.MAX := by rw [hclk_frame]
    let ip1 := { s.ip with host := h1 }
    have hprep :
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          memInst s.ip s.last_now = ok (none, ip1) := by
      unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      rw [IpLayerHost.call_time_eq, Std.bind_ok, hwant_step]
      have hor0 : (0#usize ||| 0#usize) = 0#usize := by
        apply UScalar.eq_of_val_eq; simp [UScalar.val_or]
      have hne0 : ((s.ip.host.routes4_len ||| s.ip.host.routes6_len) != 0#usize) = false := by
        rw [hr4, hr6, hor0]; decide
      simp only [Std.bind_ok, lift, hne0, hreasm,
        show (core.num.U64.MAX != core.num.U64.MAX) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      rw [show { s.ip.host with want_wake := core.num.U64.MAX } = h0 from rfl]
      change (fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now) >>= _) = _
      simp [hclk_run, hicmp1, ip1, fictionet_layer_ip.icmp.Icmp.front]
    let s' : stackOn! m R MB := { s with ip := ip1 }
    have hstack_prep : tx.Stack.prepare_ip m.mem s = ok (none, s') :=
      StackEffect.Tx.prepare_ip_empty s ip1 hprep
    refine ⟨s', hstack_prep, by change h1.want_wake = _; exact hwant1,
      by change _ ≤ h1.config.mtu.val; rw [hclk_frame]; exact hmtu, ?_⟩
    have empty : s'.ip.host.icmp.len.val = 0 := congrArg UScalar.val hicmp1
    have noRoutes : s'.ip.host.routes4_len = 0#usize ∧ s'.ip.host.routes6_len = 0#usize := by
      change h1.routes4_len = _ ∧ h1.routes6_len = _
      rw [hclk_frame]
      exact ⟨hr4, hr6⟩
    obtain ⟨deadline, run, hw⟩ := IpEffect.ip_wake_quiet mem s'.ip noRoutes empty
    refine ⟨deadline, run, UScalar.eq_of_val_eq ?_⟩
    change deadline.val = min h1.want_wake.val s.ip.reasm.earliest.val at hw
    rw [hw, hwant1, hreasm, Nat.min_self]

end StackDifftest
