import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.tx_Stack_needs_ip_drain
import IpLayer.Effect.Ip.Wake
import IpLayer.Top.PrepareIdle
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Tx.PrepareIp

open Aeneas Aeneas.Std Result
open fictionet_stack
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory}

/-- `needs_ip_drain` reads the reassembly wake, then compares the queue and the clocks. -/
theorem needs_ip_drain_eq (self : stackOn! lm im) :
    tx.Stack.needs_ip_drain lm.mem im.mem self = (do
  let i ←
    fictionet_layer_ip.reasm.Reassembly.wake
      (im.mem)
      self.ip.reasm
  let queued := ((self.ip.host.reports.len ||| self.ip.host.icmp.len) ||| self.ip.host.routes4_len) ||| self.ip.host.routes6_len
  ok ((queued != 0#usize || (i <= self.last_now)) || (self.ip.host.want_wake <= self.last_now))) := by
  unfold tx.Stack.needs_ip_drain
  simp only [lift, Std.bind_ok]

end StackEffect.Tx

namespace StackDifftest

variable {im : IpMemory}

/-- Whenever `Ip.wake s.ip ≤ s.last_now` (whether from queued ICMP replies,
    expired reassembly slots, or a send retry),
    `tx.Stack.needs_ip_drain s` returns `ok true`. With no queued ICMP
    or expiring reassembly or routes, preparation clears a due send retry
    and leaves no IP deadline. -/
theorem needs_ip_drain_complete_rfc {m : LinkMemory} (s : stackOn! m im) :
    (∀ w,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake
        (im.mem)
        s.ip = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_ip_drain m.mem im.mem s = ok true) ∧
    (0 < s.ip.host.want_wake.val →
      s.ip.host.want_wake.val ≤ s.last_now.val →
      s.ip.host.reports.len = 0#usize ∧ s.ip.host.icmp.len = 0#usize →
      s.ip.host.routes4_len = 0#usize →
      s.ip.host.routes6_len = 0#usize →
      s.ip.reasm.earliest = core.num.U64.MAX →
      FictionetSpec.Ip.ipv6MinMtu ≤ s.ip.host.config.mtu.val →
      ∃ s', tx.Stack.prepare_ip m.mem im.mem s = ok (none, s') ∧
        s'.ip.host.want_wake = core.num.U64.MAX ∧
        FictionetSpec.Ip.ipv6MinMtu ≤ s'.ip.host.config.mtu.val ∧
        ∃ deadline,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake
            (im.mem)
            s'.ip = ok deadline ∧
          deadline = core.num.U64.MAX) := by
  let mem := StackEffect.stackMem im
  constructor
  · intro w hwake hdue
    rw [StackEffect.Tx.needs_ip_drain_eq]
    unfold fictionet_layer_ip.reasm.Reassembly.wake
    rw [Std.bind_ok]
    by_cases queued : (((s.ip.host.reports.len ||| s.ip.host.icmp.len) ||| s.ip.host.routes4_len) ||| s.ip.host.routes6_len) = 0#usize
    · have owes : IpEffect.OwesNone s.ip.host := by
        have bits := congrArg UScalar.val queued
        simp only [UScalar.val_or] at bits
        exact IpEffect.owes_none_val.mpr (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp bits).1).1)
      have noRoutes : s.ip.host.routes4_len = 0#usize ∧ s.ip.host.routes6_len = 0#usize := by
        have bits := congrArg UScalar.val queued
        simp only [UScalar.val_or] at bits
        obtain ⟨some4, none6⟩ := Nat.or_eq_zero_iff.mp bits
        exact ⟨UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp some4).2, UScalar.eq_of_val_eq none6⟩
      obtain ⟨w', wakeRun, atWake⟩ := IpEffect.ip_wake_quiet mem s.ip noRoutes owes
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
  · intro hpos hle howes hr4 hr6 hreasm hmtu
    obtain ⟨clock, _, -, prepared, -, over⟩ := IpLayerTop.prepare_idle (mem := im.mem) (now := s.last_now) howes hr4 hr6 (.inl hreasm)
    obtain rfl := over hpos hle
    let ip := { s.ip with host := { s.ip.host with now := clock, want_wake := core.num.U64.MAX } }
    obtain ⟨deadline, run, hw⟩ := IpEffect.ip_wake_quiet mem ip ⟨hr4, hr6⟩ howes
    refine ⟨_, StackEffect.Tx.prepare_ip_empty s ip prepared, rfl, hmtu, deadline, run, UScalar.eq_of_val_eq ?_⟩
    rw [hw, show ip.reasm.earliest = core.num.U64.MAX from hreasm, Nat.min_self]

end StackDifftest
