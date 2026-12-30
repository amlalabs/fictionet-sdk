import IpLayer.Top.Join.Retries
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollEntryIpNativePrepareCache
import StackProofs.Top.Glue.PollRankLowerIp

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem ipPrepare ipUnsent)
open Machines

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- With a static route installed IP is at the poll clock, so a header reads the
routes as they are then; the IPv6 cache is fresh at that clock. -/
def IpLast6FreshAtPollClock (s : stackOn! lm im) : Prop :=
  (HasRoutes s.ip → s.ip.host.now.val = callTime s.last_now) ∧
    IpSendLast6Fresh (triedRoutes6 s.ip) s.ip

private theorem prepare_lower_ip_ends {P : StackDriven.IpState im → Prop} {s next : stackOn! lm im} {offered : Option tx.LowerStep}
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (offered, next))
    (prepared : ∀ {offered ip}, ipPrepare im s.ip s.last_now = ok (offered, ip) → P ip)
    (unsent : ∀ {ip why after}, P ip → ipUnsent im ip s.last_now why = ok after → P after) :
    next.last_now = s.last_now ∧ ∃ ip, P ip ∧ next.ip.host = ip.host := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨answer, afterIp⟩, prep, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨-, clock⟩ := StackEffect.Tx.prepare_ip_link (P := fun _ => True) prep trivial (fun _ => trivial) fun _ _ => trivial
  have ended := StackEffect.Tx.prepare_ip_ip prep prepared unsent
  cases answer with
  | none => cases Library.ok_inj run; exact ⟨clock, _, ended, rfl⟩
  | some step =>
    cases step with
    | Emit _ => cases Library.ok_inj run; exact ⟨clock, _, ended, rfl⟩
    | DrainLink retry =>
      obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨linkClock, linkIp, _⟩ := prepare_link_spec link
      obtain ⟨afterRetry, retried, run⟩ := Library.bind_ok_inv run
      have kept : afterRetry.last_now = afterLink.last_now ∧ afterRetry.ip.host = afterLink.ip.host := by
        cases retry with
        | none => cases Library.ok_inj retried; exact ⟨rfl, rfl⟩
        | some choice =>
          obtain ⟨⟨waited, retry'⟩, wait, retried⟩ := Library.bind_ok_inv retried
          simp only [uncurry_apply_pair] at retried
          have same : waited = afterLink := by
            cases offer <;> cases choice <;>
              simp only [core.option.Option.is_none, bind_ok, ↓reduceIte, Bool.false_eq_true] at wait
            all_goals first
              | exact (Library.ok_pair_inj wait).1.symm
              | obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                exact (Library.ok_pair_inj wait).1.symm
          subst waited
          obtain ⟨_, deferred, retried⟩ := Library.bind_ok_inv retried
          cases Library.ok_inj retried
          exact ⟨rfl, (congrArg (fun ip : StackDriven.IpState im => ip.host)
            (IpLayerTop.deferred_for_shape (mem := ipMem im) deferred) :)⟩
      obtain rfl : next = afterRetry := by cases offer <;> exact (Library.ok_pair_inj run).2.symm
      exact ⟨kept.1.trans (linkClock.trans clock), _, ended, by rw [kept.2, linkIp]⟩

/-- Where a step of Link and IP leaves IP when neither has anything to send: as `prepare` left it, or as it was after it then gave
up its first message. -/
theorem prepare_lower_none_ip {P : StackDriven.IpState im → Prop} {s next : stackOn! lm im}
    (behind : s.ip.host.now.val ≤ s.last_now.val)
    (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (none, next))
    (prepared : ∀ {offered ip}, ipPrepare im s.ip s.last_now = ok (offered, ip) → P ip)
    (unsent : ∀ {ip why after}, P ip → ipUnsent im ip s.last_now why = ok after → P after) :
    next.last_now = s.last_now ∧ ∃ ip, P ip ∧ next.ip.host = ip.host := by
  have skips {mid : stackOn! lm im} {host} (clock : mid.last_now = s.last_now) (same : mid.ip = s.ip)
      (skip : tx.Stack.needs_ip_drain lm.mem im.mem mid = ok false)
      (aged : Host.path_mtu_clock (ipMem im) mid.ip.host mid.last_now = ok host) : P { mid.ip with host } := by
    refine prepared (offered := none) ?_
    rw [← same, ← clock] at behind ⊢
    exact (ip_prepare_when_stack_skips mid skip behind).trans (by rw [aged, bind_ok])
  unfold tx.Stack.prepare_lower at run
  obtain ⟨drainLink, _, run⟩ := Library.bind_ok_inv run
  cases drainLink with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨clock, same, _⟩ := prepare_link_spec link
    cases offer with
    | some _ => cases (Library.ok_pair_inj run).1
    | none =>
      obtain ⟨drainIp, needs, run⟩ := Library.bind_ok_inv run
      cases drainIp with
      | true =>
        obtain ⟨clock', ended⟩ := prepare_lower_ip_ends run (by rw [same, clock]; exact prepared) (by rw [clock]; exact unsent)
        exact ⟨clock'.trans clock, ended⟩
      | false =>
        obtain ⟨host, aged, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨clock, _, skips clock same needs aged, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨link, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨drainIp, needs, run⟩ := Library.bind_ok_inv run
    cases drainIp with
    | true => exact prepare_lower_ip_ends (s := { s with link }) run prepared unsent
    | false =>
      obtain ⟨host, aged, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨rfl, _, skips (mid := { s with link }) rfl rfl needs aged, rfl⟩

/-- A native lower step returning Nothing hands a fresh IPv6 cache to the
next transport turn. -/
theorem lower_step_nothing_last6_fresh {D : Type}
    {driver : device.Device D} {s next : stackOn! lm im} {now : time.Instant} {dev dev' : D}
    (hClock : s.ip.host.now.val ≤ callTime s.last_now)
    (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (.Nothing, next, dev')) :
    next.last_now = s.last_now ∧ IpLast6FreshAtPollClock next := by
  obtain ⟨now, ip, fresh, same⟩ := prepare_lower_none_ip
    (P := fun ip => (HasRoutes ip → ip.host.now.val = callTime s.last_now) ∧ IpSendLast6Fresh (triedRoutes6 ip) ip)
    (hClock.trans (Nat.min_le_left _ _)) (lower_step_nothing_prepared run)
    (fun prepared => (ipNative_prepare_last6Fresh hClock prepared).2) fun {_ _ _} kept unsent => by
      unfold StackEffect.Tx.ipUnsent Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at unsent
      obtain ⟨_, _, unsent⟩ := Library.bind_ok_inv unsent
      cases Library.ok_inj unsent
      exact kept
  refine ⟨now, ?_⟩
  unfold IpLast6FreshAtPollClock HasRoutes IpSendLast6Fresh triedRoutes6 liveRoutes6 at *
  rwa [now, same]

#print axioms prepare_lower_none_ip
#print axioms lower_step_nothing_last6_fresh

end StackGlue.Poll
