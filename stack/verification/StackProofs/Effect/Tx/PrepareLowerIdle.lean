import StackProofs.Effect.Tx.LinkIpChain
import FictionetStack.Groups.tx_LinkPlan
import FictionetStack.Groups.tx_Stack_needs_ip_drain
import FictionetStack.Groups.tx_Stack_needs_link_drain
import FictionetStack.Groups.tx_LinkPlan_Insts_CoreCloneClone_clone
import LinkLayer.Effect.Advance
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Host.IsDirect4Loop
import Library
import FictionetStack.Groups.tx_Stack_prepare_lower

/-! # Idle lower preparation on the Stack fast path and in the Link/IP `Chain` -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

variable {R MB : Usize}

/-- Another preparation at the same settled clock cannot change an idle lower stack. -/
theorem prepare_lower_idle (s : Stack R MB)
    (linkIdle : tx.Stack.needs_link_drain s = ok false)
    (ipIdle : tx.Stack.needs_ip_drain s = ok false)
    (linkClock : Machines.callNow s.last_now ≤ s.link.now)
    (ipClock : Machines.callNow s.last_now ≤ s.ip.host.now) :
    tx.Stack.prepare_lower s = ok (none, s) := by
  have link : fictionet_layer_link.Link.advance linkMem s.link s.last_now = ok s.link := by
    rw [LinkEffect.advance_eq]
    simp [LinkEffect.advancedLink, LinkEffect.advancedNow, not_lt.mpr linkClock]
  have ip : fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now =
      ok s.ip.host := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    split
    · obtain ⟨time, host, step⟩ := IpLayerHost.host_tick_val (ipMem R MB) s.ip.host s.last_now
      have clock : time = s.ip.host.now := by
        apply UScalar.eq_of_val_eq
        rw [step.eff_val, ← Machines.callNow_val, Nat.max_eq_left ipClock]
      rw [step.run, Std.bind_ok, uncurry_apply_pair, step.host_eq, clock]
    · rfl
  unfold tx.Stack.prepare_lower
  rw [linkIdle, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change fictionet_layer_link.Link.advance linkMem s.link s.last_now >>= _ = _
  simp only [link, bind_tc_eq, Std.bind_ok]
  change tx.Stack.needs_ip_drain s >>= _ = _
  simp only [ipIdle, bind_tc_eq, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now >>= _ = _
  simp only [ip, bind_tc_eq, Std.bind_ok]

/-- When nothing is owed and the advanced clock precedes both deadlines,
the generated Link preparation only advances the clock. -/
theorem link_prepare_before_deadlines (s : Stack R MB)
    (empty : s.link.owed_len = 0#usize)
    (nd : LinkEffect.advancedNow s.link.now s.last_now < s.link.due)
    (arp : LinkEffect.advancedNow s.link.now s.last_now < s.link.arp_due) :
    linkTakes.LayerInst.prepare s.link s.last_now =
      ok (none, LinkEffect.advancedLink s.link s.last_now) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    linkMem s.link s.last_now = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [LinkEffect.advance_eq, bind_ok]
  have ndWait : ¬ s.link.due ≤ LinkEffect.advancedNow s.link.now s.last_now := not_le.mpr nd
  have noOwed : ¬ 0#usize < 0#usize := by decide
  simp only [LinkEffect.advancedLink, ndWait, empty, noOwed, ↓reduceIte, bind_ok, arp]

/-- A quiet cached Link and a clock no later than the caller let the
specialized Stack skip the first Link preparation without changing its
observable state. -/
theorem link_prepare_when_stack_skips (s : Stack R MB)
    (idle : tx.Stack.needs_link_drain s = ok false)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (clock : s.link.now.val ≤ s.last_now.val) :
    linkTakes.LayerInst.prepare s.link s.last_now =
      ok (none, LinkEffect.advancedLink s.link s.last_now) := by
  unfold tx.Stack.needs_link_drain at idle
  have inactive := Library.ok_inj idle
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inactive
  obtain ⟨noOwed, beforeDue⟩ := inactive
  have fits : (LinkEffect.advancedNow s.link.now s.last_now).val ≤ s.last_now.val := by
    rw [LinkEffect.advancedNow_val]
    exact max_le (Nat.min_le_left _ _) clock
  have advanceBefore : (LinkEffect.advancedNow s.link.now s.last_now).val < s.link_due.val := by
    change ¬ s.link_due.val ≤ s.last_now.val at beforeDue
    omega
  apply link_prepare_before_deadlines
  · apply UScalar.eq_of_val_eq
    change ¬ 0 < s.link.owed_len.val at noOwed
    change s.link.owed_len.val = 0
    omega
  · change (LinkEffect.advancedNow s.link.now s.last_now).val < s.link.due.val
    exact Nat.lt_of_lt_of_le advanceBefore (cache ▸ Nat.min_le_left _ _)
  · change (LinkEffect.advancedNow s.link.now s.last_now).val < s.link.arp_due.val
    exact Nat.lt_of_lt_of_le advanceBefore (cache ▸ Nat.min_le_right _ _)

/-- With no IP work and a settled clock, the full IP prepare has the same
empty result as the specialized path's clock update. -/
theorem ip_prepare_before_timers (s : Stack R MB)
    (want : s.ip.host.want_wake = core.num.U64.MAX ∨ s.ip.host.now < s.ip.host.want_wake)
    (identification : s.ip.host.ident4_wake = 0#u64 ∨ s.ip.host.now < s.ip.host.ident4_wake)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (queued : s.ip.host.icmp.len = 0#usize)
    (fragments : s.ip.reasm.earliest = core.num.U64.MAX)
    (clock : Machines.callNow s.last_now ≤ s.ip.host.now) :
    (ipLayer R MB).prepare s.ip s.last_now = ok (none, s.ip) := by
  have pathClock :
      fictionet_layer_ip.Host.path_mtu_clock (ipMem R MB) s.ip.host (Machines.callNow s.last_now) =
        ok s.ip.host := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    split
    · obtain ⟨time, next, step⟩ :=
        IpLayerHost.host_tick_val (ipMem R MB) s.ip.host (Machines.callNow s.last_now)
      have timeEq : time = s.ip.host.now := by
        apply UScalar.eq_of_val_eq
        rw [step.eff_val, Nat.max_eq_left]
        exact Nat.le_trans (Nat.min_le_left _ _) clock
      rw [step.run, bind_ok, uncurry_apply_pair, step.host_eq, timeEq]
    · rfl
  have noMessage : fictionet_layer_ip.icmp.Icmp.front (ipMem R MB) s.ip.host.icmp = ok none := by
    simp [fictionet_layer_ip.icmp.Icmp.front, queued]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s.ip s.last_now = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, bind_ok]
  have routes : s.ip.host.routes4_len ||| s.ip.host.routes6_len = 0#usize := by
    rw [routes4, routes6]
    decide
  have effective : ¬ s.ip.host.now < Machines.callNow s.last_now := not_lt.mpr clock
  have wantResult :
      (if s.ip.host.want_wake != core.num.U64.MAX then do
        let eff ← if Machines.callNow s.last_now > s.ip.host.now then ok (Machines.callNow s.last_now)
          else ok s.ip.host.now
        if s.ip.host.want_wake = 0#u64 then
          let limit ← core.num.U64.MAX - 1#u64
          if eff < limit then eff + 1#u64 else ok limit
        else if s.ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok s.ip.host.want_wake
      else ok s.ip.host.want_wake) = ok s.ip.host.want_wake := by
    rcases want with maxed | ahead
    · simp [maxed]
    · have nonzero : s.ip.host.want_wake ≠ 0#u64 := by scalar_tac
      have before : ¬ s.ip.host.want_wake.val ≤ s.ip.host.now.val := not_le.mpr ahead
      by_cases maxed : s.ip.host.want_wake = core.num.U64.MAX <;>
        simp [maxed, effective, nonzero, before, bind_ok]
  rw [wantResult, bind_ok]
  rcases identification with idZero | idAhead
  · simp [idZero, routes, fragments, lift]
    simp only [← idZero]
    simp [pathClock, queued, noMessage]
  · have idTime : ¬ s.ip.host.ident4_wake.val ≤ (Machines.callNow s.last_now).val :=
      not_le.mpr (Nat.lt_of_le_of_lt clock idAhead)
    have idBefore : ¬ s.ip.host.ident4_wake.val ≤ s.ip.host.now.val := not_le.mpr idAhead
    have idNZ : s.ip.host.ident4_wake.val ≠ 0 := by scalar_tac
    simp [routes, fragments, lift, idNZ, idTime, idBefore]
    simp [pathClock, queued, noMessage]


/-- At a settled clock and with no pending Link or IP work, the specialized
Stack and its Link/IP Chain agree on the complete idle writeback. -/
theorem prepare_lower_before_ip_timers (s : Stack R MB) (pending : _)
    (linkIdle : tx.Stack.needs_link_drain s = ok false)
    (ipIdle : tx.Stack.needs_ip_drain s = ok false)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : Machines.callNow s.last_now ≤ s.link.now)
    (linkBefore : s.link.now.val ≤ s.last_now.val)
    (ipClock : Machines.callNow s.last_now ≤ s.ip.host.now)
    (want : s.ip.host.want_wake = core.num.U64.MAX ∨ s.ip.host.now < s.ip.host.want_wake)
    (identification : s.ip.host.ident4_wake = 0#u64 ∨ s.ip.host.now < s.ip.host.ident4_wake)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (queued : s.ip.host.icmp.len = 0#usize)
    (fragments : s.ip.reasm.earliest = core.num.U64.MAX) :
    tx.Stack.prepare_lower s = ok (none, s) ∧
      chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now = ok (none, ⟨s.link, s.ip, .Nothing⟩) := by
  refine ⟨prepare_lower_idle s linkIdle ipIdle linkClock ipClock, ?_⟩
  have link := link_prepare_when_stack_skips s linkIdle cache linkBefore
  have ip := ip_prepare_before_timers s want identification routes4 routes6 queued fragments ipClock
  have linkEq : LinkEffect.advancedLink s.link s.last_now = s.link := by
    simp [LinkEffect.advancedLink, LinkEffect.advancedNow, not_lt.mpr linkClock]
  rw [linkEq] at link
  unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [link, bind_ok, uncurry_apply_pair]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) s.ip s.last_now = _ at ip
  simp [ip]

/-- With no IP work and a settled clock, the full IP prepare has the same
empty result as the specialized path's clock update. -/
theorem ip_prepare_without_pending (s : Stack R MB)
    (want : s.ip.host.want_wake = core.num.U64.MAX)
    (identification : s.ip.host.ident4_wake = 0#u64)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (queued : s.ip.host.icmp.len = 0#usize)
    (fragments : s.ip.reasm.earliest = core.num.U64.MAX)
    (clock : Machines.callNow s.last_now ≤ s.ip.host.now) :
    (ipLayer R MB).prepare s.ip s.last_now = ok (none, s.ip) :=
  ip_prepare_before_timers s (Or.inl want) (Or.inl identification) routes4 routes6 queued fragments clock

/-- At a settled clock and with no pending Link or IP work, the specialized
Stack and its Link/IP Chain agree on the complete idle writeback. -/
theorem prepare_lower_quiet_chain (s : Stack R MB) (pending : _)
    (linkIdle : tx.Stack.needs_link_drain s = ok false)
    (ipIdle : tx.Stack.needs_ip_drain s = ok false)
    (cache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (linkClock : Machines.callNow s.last_now ≤ s.link.now)
    (linkBefore : s.link.now.val ≤ s.last_now.val)
    (ipClock : Machines.callNow s.last_now ≤ s.ip.host.now)
    (want : s.ip.host.want_wake = core.num.U64.MAX)
    (identification : s.ip.host.ident4_wake = 0#u64)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (queued : s.ip.host.icmp.len = 0#usize)
    (fragments : s.ip.reasm.earliest = core.num.U64.MAX) :
    tx.Stack.prepare_lower s = ok (none, s) ∧
      chainPrepare R MB ⟨s.link, s.ip, pending⟩ s.last_now = ok (none, ⟨s.link, s.ip, .Nothing⟩) :=
  prepare_lower_before_ip_timers s pending linkIdle ipIdle cache linkClock linkBefore ipClock (Or.inl want)
    (Or.inl identification) routes4 routes6 queued fragments

end StackDriven.Prepare

#print axioms StackDriven.Prepare.prepare_lower_idle
#print axioms StackDriven.Prepare.link_prepare_before_deadlines
#print axioms StackDriven.Prepare.link_prepare_when_stack_skips
#print axioms StackDriven.Prepare.ip_prepare_without_pending
#print axioms StackDriven.Prepare.prepare_lower_quiet_chain
