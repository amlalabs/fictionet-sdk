import StackProofs.Top.Glue.PollEntryIpNativePrepareCache
import StackProofs.Top.Glue.PollRankLowerIp

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- With a static route installed IP is at the poll clock, so a header reads the
routes as they are then; the IPv6 cache is fresh at that clock. -/
def IpLast6FreshAtPollClock (s : Stack R MB) : Prop :=
  (HasRoutes s.ip → s.ip.host.now.val = callTime s.last_now) ∧
    IpSendLast6Fresh (liveRoutes6 s.ip) s.ip

private theorem ip_deferred_for_keeps_host
    {s next : StackDriven.IpState R MB} {tick : U64} {retry : layer.Retry}
    (run : (ipLayer R MB).deferred_for s tick retry = ok next) :
    next.host = s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (ipMem R MB) s tick retry = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at run
  obtain ⟨deferred, hDeferred, run⟩ := Library.bind_ok_inv run
  have hHost : deferred.host = s.host := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at hDeferred
    obtain ⟨_, _, hDeferred⟩ := Library.bind_ok_inv hDeferred
    split at hDeferred <;> (cases Library.ok_inj hDeferred; rfl)
  obtain ⟨answer, _, run⟩ := Library.bind_ok_inv run
  cases answer <;> (cases Library.ok_inj run; exact hHost)

private theorem prepare_ip_last6_fresh {s next : Stack R MB} {offered : Option tx.IpStep}
    (hClock : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.prepare_ip s = ok (offered, next)) :
    next.last_now = s.last_now ∧ IpLast6FreshAtPollClock next := by
  unfold tx.Stack.prepare_ip at run
  obtain ⟨⟨header, ip⟩, hPrep, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, hSetClock, hFresh⟩ := ipNative_prepare_last6Fresh hClock hPrep
  cases header with
  | none =>
      cases Library.ok_inj run
      exact ⟨rfl, hSetClock, hFresh⟩
  | some unit =>
      obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨link, ipAfter, result⟩, hBranch, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨next', hSync, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      obtain ⟨_, hIp, hNow⟩ := sync_link_due_frame hSync
      have hClockAfter : ipAfter.host.now = ip.host.now ∧
          (HasRoutes ipAfter → HasRoutes ip) ∧ IpSendLast6Fresh (liveRoutes6 ipAfter) ipAfter := by
        cases answer with
        | Now _ =>
            obtain ⟨_, _, hBranch⟩ := Library.bind_ok_inv hBranch
            obtain ⟨_, _, hBranch⟩ := Library.bind_ok_inv hBranch
            obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hBranch)).2).1
            exact ⟨rfl, id, hFresh⟩
        | Later =>
            obtain ⟨⟨_, _⟩, _, hBranch⟩ := Library.bind_ok_inv hBranch
            simp only [uncurry_apply_pair] at hBranch
            obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hBranch)).2).1
            exact ⟨rfl, id, hFresh⟩
        | Never _ =>
            obtain ⟨unsent, hUnsent, hBranch⟩ := Library.bind_ok_inv hBranch
            obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hBranch)).2).1
            unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at hUnsent
            obtain ⟨_, _, hUnsent⟩ := Library.bind_ok_inv hUnsent
            cases Library.ok_inj hUnsent
            exact ⟨rfl, id, hFresh⟩
      obtain ⟨hHostClock, hRoutes, hCache⟩ := hClockAfter
      refine ⟨hNow, ?_⟩
      unfold IpLast6FreshAtPollClock
      rw [hIp, hNow]
      exact ⟨fun live => hHostClock ▸ hSetClock (hRoutes live), hCache⟩

private theorem prepare_lower_ip_last6_fresh {s next : Stack R MB}
    {offered : Option tx.LowerStep}
    (hClock : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.prepare_lower_ip s = ok (offered, next)) :
    next.last_now = s.last_now ∧ IpLast6FreshAtPollClock next := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨answer, afterIp⟩, hPrep, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨hNow, hFresh⟩ := prepare_ip_last6_fresh hClock hPrep
  cases answer with
  | none => cases Library.ok_inj run; exact ⟨hNow, hFresh⟩
  | some step =>
      cases step with
      | Emit _ => cases Library.ok_inj run; exact ⟨hNow, hFresh⟩
      | DrainLink retry =>
          obtain ⟨⟨offer, afterLink⟩, hLink, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨hLinkNow, hLinkIp, _⟩ := prepare_link_spec hLink
          obtain ⟨afterRetry, hRetry, run⟩ := Library.bind_ok_inv run
          have hRetryFields : afterRetry.last_now = afterLink.last_now ∧
              afterRetry.ip.host = afterLink.ip.host := by
            cases retry with
            | none => cases Library.ok_inj hRetry; exact ⟨rfl, rfl⟩
            | some choice =>
                obtain ⟨⟨waited, retry'⟩, hWait, hRetry⟩ := Library.bind_ok_inv hRetry
                simp only [uncurry_apply_pair] at hRetry
                have hWaitSame : waited = afterLink := by
                  cases offer <;> cases choice <;>
                    simp only [core.option.Option.is_none, bind_ok, ↓reduceIte, Bool.false_eq_true] at hWait
                  all_goals first
                    | exact (Library.ok_pair_inj hWait).1.symm
                    | obtain ⟨_, _, hWait⟩ := Library.bind_ok_inv hWait
                      obtain ⟨_, _, hWait⟩ := Library.bind_ok_inv hWait
                      exact (Library.ok_pair_inj hWait).1.symm
                subst waited
                obtain ⟨_, hDeferred, hRetry⟩ := Library.bind_ok_inv hRetry
                cases Library.ok_inj hRetry
                exact ⟨rfl, ip_deferred_for_keeps_host hDeferred⟩
          have hFinal : next = afterRetry := by cases offer <;> exact (Library.ok_pair_inj run).2.symm
          subst next
          refine ⟨hRetryFields.1.trans (hLinkNow.trans hNow), ?_⟩
          unfold IpLast6FreshAtPollClock HasRoutes IpSendLast6Fresh liveRoutes6 at hFresh ⊢
          rwa [hRetryFields.1, hRetryFields.2, hLinkNow, hLinkIp]

private theorem prepare_lower_skip_last6_fresh {s : Stack R MB} {host : StackIpHost R MB}
    (hSkip : tx.Stack.needs_ip_drain s = ok false)
    (hClock : s.ip.host.now.val ≤ callTime s.last_now)
    (run : Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now = ok host) :
    IpLast6FreshAtPollClock { s with ip := { s.ip with host } } := by
  have hRawClock : s.ip.host.now.val ≤ s.last_now.val :=
    hClock.trans (Nat.min_le_left _ _)
  have hPrep := ip_prepare_when_stack_skips s hSkip hRawClock
  rw [run, bind_ok] at hPrep
  have result := ipNative_prepare_skip_last6Fresh hSkip hRawClock hPrep
  exact ⟨fun live => (result.2.1 live).elim, result.2.2⟩

/-- A quiet native lower prepare leaves the IP cache ready for the transport
header, including after an IP refusal or deferral followed by a quiet link. -/
theorem prepare_lower_none_last6_fresh {s next : Stack R MB}
    (hClock : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.prepare_lower s = ok (none, next)) :
    next.last_now = s.last_now ∧ IpLast6FreshAtPollClock next := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨drainLink, _, run⟩ := Library.bind_ok_inv run
  cases drainLink with
  | true =>
      simp only [↓reduceIte] at run
      unfold tx.Stack.prepare_lower_link at run
      obtain ⟨⟨offer, afterLink⟩, hLink, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨hNow, hIp, _⟩ := prepare_link_spec hLink
      cases offer with
      | some _ => cases (Library.ok_pair_inj run).1
      | none =>
          obtain ⟨drainIp, hNeeds, run⟩ := Library.bind_ok_inv run
          have hAfterClock : afterLink.ip.host.now.val ≤ callTime afterLink.last_now := by
            rwa [hIp, hNow]
          cases drainIp with
          | true =>
              obtain ⟨hNextNow, hFresh⟩ := prepare_lower_ip_last6_fresh hAfterClock run
              exact ⟨hNextNow.trans hNow, hFresh⟩
          | false =>
              obtain ⟨host, hPath, run⟩ := Library.bind_ok_inv run
              cases Library.ok_inj run
              exact ⟨hNow, prepare_lower_skip_last6_fresh hNeeds hAfterClock hPath⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨link, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨drainIp, hNeeds, run⟩ := Library.bind_ok_inv run
      cases drainIp with
      | true => exact prepare_lower_ip_last6_fresh (s := { s with link }) hClock run
      | false =>
          obtain ⟨host, hPath, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run
          exact ⟨rfl, prepare_lower_skip_last6_fresh hNeeds hClock hPath⟩

/-- A native lower step returning Nothing hands a fresh IPv6 cache to the
next transport turn. -/
theorem lower_step_nothing_last6_fresh {D : Type}
    {driver : device.Device D} {s next : Stack R MB} {now : time.Instant} {dev dev' : D}
    (hClock : s.ip.host.now.val ≤ callTime s.last_now)
    (run : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, dev')) :
    next.last_now = s.last_now ∧ IpLast6FreshAtPollClock next := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨offer, after⟩, hPrepare, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases offer with
  | none =>
      cases Library.ok_inj run
      exact prepare_lower_none_last6_fresh hClock hPrepare
  | some step =>
      unfold iface.egress.InterfaceOf.lower_send at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨buffer, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases buffer with
      | none => cases (Library.ok_pair_inj run).1
      | some _ =>
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1

#print axioms prepare_lower_none_last6_fresh
#print axioms lower_step_nothing_last6_fresh

end StackGlue.Poll
