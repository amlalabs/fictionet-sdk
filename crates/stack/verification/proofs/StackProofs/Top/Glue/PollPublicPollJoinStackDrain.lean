import LinkLayer.Top.Deps.Wrap
import StackProofs.Top.Glue.PollPublicPollJoinSettled
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # What a lower drain that goes on leaves

Its last step found nothing to send. That step brought Link to the time of the call and
read IP's route cache at that time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section LinkClock

variable {im : IpMemory}

/-- Link is at least at the time of the stack's calls. -/
def LinkAtCall (s : stackOn! lm im) : Prop := (Machines.callNow s.last_now).val ≤ s.link.now.val

/-- Link was asked for its next frame. -/
theorem prepare_link_at_call {s mid : stackOn! lm im} {o : Option tx.LinkPlan}
    (run : tx.Stack.prepare_link lm.mem im.mem s = ok (o, mid)) : LinkAtCall mid ∧ mid.last_now = s.last_now := by
  obtain ⟨clock, _, _, prepared, _⟩ := prepare_link_spec run
  refine ⟨?_, clock⟩
  unfold LinkAtCall
  rw [clock, Machines.callNow_val]
  exact LinkLayerTop.prepare_now_ge prepared

/-- Link was brought to the time of the call. -/
theorem advance_at_call {s : stackOn! lm im} {link}
    (advanced : fictionet_layer_link.Link.advance lm.mem s.link s.last_now = ok link) :
    LinkAtCall { s with link } := by
  rw [LinkEffect.advance_eq] at advanced
  cases Library.ok_inj advanced
  change (Machines.callNow s.last_now).val ≤ (LinkEffect.advancedNow s.link.now s.last_now).val
  rw [LinkEffect.advancedNow_val, Machines.callNow_val]
  omega

private theorem prepare_lower_ip_at_call {s next : stackOn! lm im} (caught : LinkAtCall s)
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (none, next)) : LinkAtCall next := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨answer, afterIp⟩, prep, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases answer with
  | none =>
    cases Library.ok_inj run
    rw [StackEffect.Tx.prepare_ip_eq] at prep
    obtain ⟨⟨header, _⟩, _, prep⟩ := Library.bind_ok_inv prep
    cases header with
    | none => cases Library.ok_inj prep; exact caught
    | some _ =>
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := Library.bind_ok_inv prep
      cases (Library.ok_pair_inj prep).1
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj run).1
    | DrainLink retry =>
      obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨now, _⟩ := prepare_link_at_call link
      obtain ⟨afterRetry, retried, run⟩ := Library.bind_ok_inv run
      have kept : afterRetry.last_now = afterLink.last_now ∧ afterRetry.link = afterLink.link := by
        cases retry with
        | none => cases Library.ok_inj retried; exact ⟨rfl, rfl⟩
        | some choice =>
          obtain ⟨⟨waited, _⟩, wait, retried⟩ := Library.bind_ok_inv retried
          simp only [uncurry_apply_pair] at retried
          obtain ⟨_, _, retried⟩ := Library.bind_ok_inv retried
          cases Library.ok_inj retried
          have same : waited = afterLink := by
            cases offer <;> cases choice <;>
              simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte, Bool.false_eq_true, Std.bind_ok] at wait
            all_goals first
              | exact (Library.ok_pair_inj wait).1.symm
              | (obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                 obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                 exact (Library.ok_pair_inj wait).1.symm)
          rw [same]; exact ⟨rfl, rfl⟩
      cases offer with
      | none =>
        cases Library.ok_inj run
        unfold LinkAtCall
        rw [kept.1, kept.2]
        exact now
      | some _ => cases (Library.ok_pair_inj run).1

/-- A preparation that offers nothing brought Link to the time of the call. -/
theorem prepare_lower_none_at_call {s next : stackOn! lm im}
    (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (none, next)) : LinkAtCall next := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨drainLink, _, run⟩ := Library.bind_ok_inv run
  cases drainLink with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨now, _⟩ := prepare_link_at_call link
    cases offer with
    | some _ => cases (Library.ok_pair_inj run).1
    | none =>
      obtain ⟨drainIp, _, run⟩ := Library.bind_ok_inv run
      cases drainIp with
      | true => exact prepare_lower_ip_at_call now run
      | false =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact now
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨link, advanced, run⟩ := Library.bind_ok_inv run
    have now := advance_at_call advanced
    obtain ⟨drainIp, _, run⟩ := Library.bind_ok_inv run
    cases drainIp with
    | true => exact prepare_lower_ip_at_call now run
    | false =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact now

end LinkClock

/-- What the last step of a drain leaves IP ready for: a report finds its place without a drop. -/
private theorem ColdWildcardLowerPrepared.head_ready {im : IpMemory} {s mid : stackOn! lm im} {plan linkCrossed ipCrossed} {c₀ h st}
    (prepared : ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) (none_ : plan = none)
    (at_ : IpLayerTop.RoutedAt (ipMem im) c₀ h s.ip st) (clock : s.ip.host.now.val ≤ callTime s.last_now) (same : mid.last_now = s.last_now)
    (eased : Eased mid) : IpLayerTop.HeadReady (ipMem im) (callTime s.last_now) mid.ip.host := by
  obtain ⟨_, _, _, _, ran, ready⟩ := at_.prepares (now := s.last_now) (call := callNow s.last_now)
    (max_eq_left (clock.trans_eq (callNow_val _).symm)).symm
  have head {o ip} (again : (ipTakes im).LayerInst.prepare s.ip s.last_now = ok (o, ip)) :
      IpLayerTop.HeadReady (ipMem im) (callTime s.last_now) ip.host ∧ ip.host.now.val ≤ (callNow s.last_now).val := by
    have time : (callNow s.last_now).val = callTime s.last_now := callNow_val _
    rw [← (Library.ok_pair_inj (ran.symm.trans again)).2, ← time]
    exact ⟨ready.head, ready.clock.elim (fun same => same ▸ clock.trans_eq time.symm) fun same => same ▸ le_rfl⟩
  cases prepared with
  | idle _ ran => exact (head ran).1
  | link | ip => cases none_
  | @refused _ _ _ _ why _ _ offered _ given =>
    unfold Eased at eased
    rw [same] at eased
    exact (head offered).1.unsent (why := why) (head offered).2 offered given eased
  | deferred _ offered _ _ _ kept => rw [IpLayerTop.deferred_for_shape kept]; exact (head offered).1

variable {p : PublicProfile} (laws : PublicPollStepLaws p) {now : fictionet_core.Time} {marked changed : Bool}

include laws

/-- The last step of a drain that goes on starts at a state that the steps before it reached. -/
theorem PublicPollStepLaws.drain_last {i : p.Iface} {set : p.Sockets} {s stack : stackOn! p.link p.ip} {d dev : p.D}
    {continues : Bool} (run : LowerDrain p.driver now s d marked stack dev continues changed) (goes : continues = true)
    {m : PublicModel p}
    (at_ : PublicPollAt p ⟨{ i with stack := s }, d, set⟩ m) (settled : InsideSettled s) :
    ∃ mid midDev last, PublicPollAt p ⟨{ i with stack := mid }, midDev, set⟩ last ∧ InsideSettled mid ∧
      iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver mid now midDev = ok (.Nothing, stack, dev) ∧
      Eased stack := by
  induction run generalizing m with
  | idle step eased => exact ⟨_, _, _, at_, settled, step, eased⟩
  | retry step => exact absurd rfl (lower_step_ne_retry step)
  | blocked => cases goes
  | @sent s _ _ d _ _ _ _ _ step _ ih | @dropped s _ _ d _ _ _ _ _ step _ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep (before := ⟨{ i with stack := s }, d, set⟩)
      step settled _ at_
    exact ih goes there (laws.lower_settled (before := ⟨{ i with stack := s }, d, set⟩) step at_ settled)

/-- **A drain that goes on leaves the state ready for a transport's turn**, whatever the sockets then are. -/
theorem PublicPollStepLaws.drain_ready {before : p.State} {set : p.Sockets} {stack : stackOn! p.link p.ip} {dev : p.D}
    (run : LowerDrain p.driver now before.ifaceState.stack before.dev marked stack dev true changed) {start m : PublicModel p}
    (from_ : PublicPollAt p before start) (settled : InsideSettled before.ifaceState.stack)
    (at_ : PublicPollAt p ⟨{ before.ifaceState with stack }, dev, set⟩ m) :
    PublicTurnReady p ⟨{ before.ifaceState with stack }, dev, set⟩ m := by
  obtain ⟨mid, midDev, _, there, settled, last, eased⟩ := laws.drain_last (i := before.ifaceState) (set := before.sockets)
    run rfl from_ settled
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, clock⟩ := there.ipRel
  have quiet := lower_step_nothing_prepared last
  obtain ⟨same, routes, fresh⟩ := lower_step_nothing_last6_fresh clock last
  obtain ⟨⟨_, _, prepared⟩, -⟩ := coldWildcardLowerPrepared_of_run there.lower.ready quiet
  have lower : ColdWildcardIngressLower m.base.link m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart (unlimitedStack stack)
      m.linkLog m.linkEvents m.ipLog m.ipEvents := by
    rcases at_.lower.lower with staged | aligned
    · have caught := prepare_lower_none_at_call quiet
      have late := m.base.linkClock.clock_le staged.link
      exact ⟨m.base.linkClock.to_rel staged.link (UScalar.eq_of_val_eq (Nat.le_antisymm late (staged.targetTime.trans
          (caught.trans_eq (congrArg UScalar.val (LinkReceiveLimit.limited_now ..).symm))))),
        staged.ip, staged.clock⟩
    · exact aligned
  exact ⟨⟨⟨lower.clock, routes, fresh⟩, by rw [same]; exact prepared.head_ready rfl atSt.routedAt clock same eased⟩, lower,
    laws.lower_settled (before := ⟨{ before.ifaceState with stack := mid }, midDev, before.sockets⟩) last there settled⟩

#print axioms PublicPollStepLaws.drain_ready

end StackGlue.Poll
