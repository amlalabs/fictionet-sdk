import LinkLayer.Top.PreparedReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerState
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollLowerPrepare
import LinkLayer.Top.WakeRuns
import LinkLayer.Top.StationKept
import LinkLayer.Top.WantRetry

/-! # The native branch of one lower preparation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- `prepare_link` is Link's own preparation and the cached deadline. -/
theorem prepare_link_native {s mid : stackOn! lm im} {plan : Option tx.LinkPlan}
    (run : tx.Stack.prepare_link lm.mem im.mem s = ok (plan, mid)) :
    ∃ next, lm.takes.LayerInst.prepare s.link s.last_now = ok (next, mid.link) ∧
      plan = next.map (fun hd => { len := hd.len, frame_len := hd.len }) ∧
      mid = { s with link := mid.link, link_due := mid.link_due } := by
  unfold tx.Stack.prepare_link at run
  obtain ⟨⟨next, link⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨settled, sync, run⟩ := Library.bind_ok_inv run
  have fields : settled.link = link ∧ settled = { s with link := settled.link, link_due := settled.link_due } := by
    rw [StackEffect.sync_link_due_eq] at sync
    split at sync <;> (cases Library.ok_inj sync; exact ⟨rfl, rfl⟩)
  cases next with
  | none =>
    cases Library.ok_inj run
    exact ⟨none, by rw [fields.1]; exact prepared, rfl, fields.2⟩
  | some hd =>
    have least := LinkLayerTop.prepared_least_zero prepared
    have fits : ¬ hd.len < hd.least := by rw [least]; exact Nat.not_lt_zero _
    simp only [fits, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨some hd, by rw [fields.1]; exact prepared, rfl, fields.2⟩

/-- The time at which Link asks for a waiting frame again is after the clock. -/
private theorem want_retry_after {before link headed waiting : lm.State} {now target : U64}
    {request : fictionet_interface_packets.Frame U32}
    (idle : lm.takes.LayerInst.prepare before now = ok (none, link))
    (header : lm.takes.LayerInst.header link request = ok (.Later, headed))
    (wanted : lm.takes.LayerInst.want_retry headed now request = ok (some (.At target), waiting)) :
    now.val < target.val := by
  obtain ⟨wake, wakes⟩ := LinkLayerTop.wake_runs waiting
  have answer := (Library.ok_pair_inj ((LinkLayerTop.want_retry_of_want _
    (LinkLayerTop.want_of_want_retry _ wanted) wakes).symm.trans wanted)).1
  have prepared := LinkLayerTop.prepare_now_ge idle
  have kept := (LinkLayerTop.StationLater.want_retry wanted).2
  rw [LinkLayerTop.ClockBound.header header] at kept
  unfold LinkLayerTop.retryAt at answer
  split at answer
  · cases answer; scalar_tac
  · cases answer

/-- The IP half, once Link's own preparation had nothing. -/
private theorem prepare_lower_ip_native {s from_ mid : stackOn! lm im} {plan : Option tx.LowerStep}
    (idle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, from_.link))
    (start : from_ = { s with link := from_.link, link_due := from_.link_due })
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem from_ = ok (plan, mid)) :
    (∃ linkCrossed ipCrossed, ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) ∧
      mid = { s with
        link := mid.link, ip := mid.ip, link_due := mid.link_due, lookups := mid.lookups } := by
  have ipEq : from_.ip = s.ip := by rw [start]
  have nowEq : from_.last_now = s.last_now := by rw [start]
  have settle : ∀ {link ip lookups} {after : stackOn! lm im},
      Stack.sync_link_due lm.mem im.mem { from_ with link, ip, lookups } = ok after →
      after.link = link ∧ after.ip = ip ∧ after.lookups = lookups ∧ after = { s with
        link := after.link, ip := after.ip, link_due := after.link_due, lookups := after.lookups } := by
    intro link ip lookups after sync
    rw [StackEffect.sync_link_due_run] at sync
    cases Library.ok_inj sync
    rw [start]
    exact ⟨rfl, rfl, rfl, rfl⟩
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨step, after⟩, prepareIp, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  rw [StackEffect.Tx.prepare_ip_eq] at prepareIp
  obtain ⟨⟨unit, ip⟩, ipRun, prepareIp⟩ := Library.bind_ok_inv prepareIp
  simp only [uncurry_apply_pair] at prepareIp
  change (ipTakes im).LayerInst.prepare from_.ip from_.last_now = _ at ipRun
  rw [ipEq, nowEq] at ipRun
  cases unit with
  | none =>
    cases Library.ok_inj prepareIp
    cases Library.ok_inj run
    exact ⟨⟨_, _, .idle idle ipRun⟩, congrArg (fun x : stackOn! lm im => { x with ip, lookups := from_.lookups }) start⟩
  | some unit =>
    obtain ⟨⟨sending, headed⟩, header, prepareIp⟩ := Library.bind_ok_inv prepareIp
    simp only [uncurry_apply_pair] at prepareIp
    change lm.takes.LayerInst.header from_.link unit.requested = _ at header
    obtain ⟨⟨left, result⟩, branch, prepareIp⟩ := Library.bind_ok_inv prepareIp
    simp only [uncurry_apply_pair] at prepareIp
    obtain ⟨settled, sync, prepareIp⟩ := Library.bind_ok_inv prepareIp
    cases Library.ok_inj prepareIp
    cases sending with
    | Now hd =>
      obtain ⟨total, added, branch⟩ := Library.bind_ok_inv branch
      obtain ⟨frameLen, chosen, branch⟩ := Library.bind_ok_inv branch
      cases Library.ok_inj branch
      cases Library.ok_inj run
      obtain ⟨linkEq, ipEq', -, afterShape⟩ := settle sync
      have size : total.val = hd.len.val + unit.len.val := by
        have sum := UScalar.add_equiv hd.len unit.len
        rw [added] at sum
        exact sum.2.1
      have frameLenIs : (if total < hd.least then hd.least else total) = frameLen := by
        split at chosen <;> rename_i h <;> simp only [h, ↓reduceIte] <;> exact Library.ok_inj chosen
      subst frameLenIs
      refine ⟨⟨_, _, .ip idle (by rw [ipEq']; exact ipRun) (by rw [linkEq]; exact header) size⟩, afterShape⟩
    | Never why =>
      obtain ⟨dropped, unsent, branch⟩ := Library.bind_ok_inv branch
      cases Library.ok_inj branch
      obtain ⟨linkEq, ipEq', -, afterShape⟩ := settle sync
      have afterNow : after.last_now = s.last_now := by rw [afterShape]
      change (ipTakes im).LayerInst.unsent ip from_.last_now why = _ at unsent
      rw [nowEq] at unsent
      dsimp only at run
      obtain ⟨⟨linkPlan, last⟩, again, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, bind_ok] at run
      obtain ⟨next, second, planEq, lastShape⟩ := prepare_link_native again
      rw [linkEq, afterNow] at second
      have lastIp : last.ip = dropped := (congrArg (·.ip) lastShape).trans ipEq'
      have whole := lastShape.trans
        (congrArg (fun x : stackOn! lm im => { x with link := last.link, link_due := last.link_due }) afterShape)
      have done : mid = last ∧ plan = next.map (fun hd => .Link { len := hd.len, frame_len := hd.len }) := by
        subst planEq
        cases next <;> (cases Library.ok_inj run; exact ⟨rfl, rfl⟩)
      obtain ⟨rfl, rfl⟩ := done
      refine ⟨⟨_, _, .refused idle ipRun header (by rw [lastIp]; exact unsent) second⟩, whole.trans ?_⟩
      rw [congrArg (·.ip) lastShape, congrArg (·.lookups) lastShape]
    | Later =>
      obtain ⟨⟨asked, wait⟩, asks, branch⟩ := Library.bind_ok_inv branch
      cases Library.ok_inj branch
      have spares := StackEffect.Tx.askRetry_unknown asks
      obtain ⟨waiting, first, turn, rfl, rfl, wanted, first_after⟩ : ∃ waiting first turn, wait = some first ∧
          left = { from_ with link := waiting, ip, lookups := turn } ∧
          (lm.takes.LayerInst.want_retry headed s.last_now unit.requested = ok (some first, waiting) ∨
            waiting = headed ∧ first = .OnLowerProgress ∧ StackEffect.Tx.putOff turn = true) ∧
          ∀ target, first = .At target → s.last_now.val < target.val := by
        rcases StackEffect.Tx.askRetry_ran asks with ⟨waiting, wanted, rfl⟩ | ⟨⟨_, rfl⟩, rfl⟩
        · change lm.takes.LayerInst.want_retry headed from_.last_now unit.requested = _ at wanted
          obtain ⟨first, rfl⟩ := StackDriven.Prepare.link_retry_some { from_ with link := headed } unit.requested wanted
          rw [nowEq] at wanted
          exact ⟨_, _, _, rfl, rfl, .inl wanted, fun _ at_ => want_retry_after idle header (at_ ▸ wanted)⟩
        · exact ⟨_, _, _, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩, nofun⟩
      obtain ⟨linkEq, ipEq', turnEq, afterShape⟩ := settle sync
      have afterNow : after.last_now = s.last_now := by rw [afterShape]
      dsimp only at run
      obtain ⟨⟨linkPlan, last⟩, again, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨next, second, planEq, lastShape⟩ := prepare_link_native again
      rw [linkEq, afterNow] at second
      have lastIp : last.ip = ip := (congrArg (·.ip) lastShape).trans ipEq'
      have lastNow : last.last_now = s.last_now := (congrArg (·.last_now) lastShape).trans afterNow
      have whole := lastShape.trans
        (congrArg (fun x : stackOn! lm im => { x with link := last.link, link_due := last.link_due }) afterShape)
      obtain ⟨held, keep, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨same, retry⟩, choose, hold⟩ := Library.bind_ok_inv keep
      clear keep
      simp only [uncurry_apply_pair] at hold
      obtain ⟨sameEq, retry_after, chosen⟩ : same = last ∧ (∀ target, retry = .At target → s.last_now.val < target.val) ∧
          (retry = first ∨ first = .OnLowerProgress ∧
            ∃ wake, lm.takes.LayerInst.wake last.link = ok wake ∧ retry = .At wake) := by
        split at choose
        · obtain ⟨b, untimed, choose⟩ := Library.bind_ok_inv choose
          cases b with
          | true =>
            simp only [↓reduceIte] at choose
            have progress : first = .OnLowerProgress := by
              cases first with
              | At _ => cases Library.ok_inj untimed
              | OnLowerProgress => rfl
            obtain ⟨wake, wakes, choose⟩ := Library.bind_ok_inv choose
            obtain ⟨_, chosen, choose⟩ := Library.bind_ok_inv choose
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj choose
            split_ifs at chosen with later <;> obtain rfl := Library.ok_inj chosen
            · refine ⟨rfl, fun target at_ => ?_, .inr ⟨progress, wake, wakes, rfl⟩⟩
              cases at_
              rw [← lastNow]; exact later
            all_goals exact ⟨rfl, first_after, .inl rfl⟩
          | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj choose; exact ⟨rfl, first_after, .inl rfl⟩
        · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj choose; exact ⟨rfl, first_after, .inl rfl⟩
      subst sameEq
      obtain ⟨ip₂, kept, hold⟩ := Library.bind_ok_inv hold
      cases Library.ok_inj hold
      change (ipTakes im).LayerInst.deferred_for same.ip same.last_now retry = _ at kept
      rw [lastIp, lastNow] at kept
      have done : mid = { same with ip := ip₂ } ∧
          plan = next.map (fun hd => .Link { len := hd.len, frame_len := hd.len }) := by
        subst planEq
        cases next <;> (cases Library.ok_inj run; exact ⟨rfl, rfl⟩)
      obtain ⟨rfl, rfl⟩ := done
      replace turnEq : same.lookups = turn := (congrArg (·.lookups) lastShape).trans turnEq
      exact ⟨⟨_, _, .deferred idle ipRun header (wanted.imp_right fun off => ⟨off.1, off.2.1, turnEq ▸ off.2.2⟩)
          second kept retry_after chosen (congrArg (·.lookups) start ▸ spares)⟩,
        congrArg (fun x : stackOn! lm im => { x with ip := ip₂, lookups := same.lookups }) whole⟩

/-- Link's preparation had nothing, and IP is asked or only its clock moves. -/
private theorem prepare_after_link_native {s from_ mid : stackOn! lm im} {plan : Option tx.LowerStep}
    (ready : LowerStackReady s)
    (idle : lm.takes.LayerInst.prepare s.link s.last_now = ok (none, from_.link))
    (start : from_ = { s with link := from_.link, link_due := from_.link_due })
    (run : (do
      let b ← tx.Stack.needs_ip_drain lm.mem im.mem from_
      if b then tx.Stack.prepare_lower_ip lm.mem im.mem from_
      else
        let h ← fictionet_layer_ip.Host.path_mtu_clock (StackEffect.Tx.ipMem im) from_.ip.host from_.last_now
        ok (none, { from_ with ip := { from_.ip with host := h } })) = ok (plan, mid)) :
    (∃ linkCrossed ipCrossed, ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) ∧
      mid = { s with
        link := mid.link, ip := mid.ip, link_due := mid.link_due, lookups := mid.lookups } := by
  obtain ⟨b, needs, run⟩ := Library.bind_ok_inv run
  cases b with
  | true => exact prepare_lower_ip_native idle start run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    have ipEq : from_.ip = s.ip := by rw [start]
    have nowEq : from_.last_now = s.last_now := by rw [start]
    have skips := ip_prepare_when_stack_skips from_ needs (by rw [ipEq, nowEq]; exact ready.ipClock)
    obtain ⟨host, clock, run⟩ := Library.bind_ok_inv run
    rw [clock, bind_ok] at skips
    rw [ipEq, nowEq] at skips
    cases Library.ok_inj run
    refine ⟨⟨_, _, .idle idle ?_⟩, ?_⟩
    · rw [← ipEq] at skips ⊢
      exact skips
    · exact congrArg (fun x : stackOn! lm im => { x with ip := { from_.ip with host }, lookups := from_.lookups }) start

/-- Every returned `prepare_lower` took one of the branches, and changed only
Link, IP and the cached Link deadline. -/
theorem coldWildcardLowerPrepared_of_run {s mid : stackOn! lm im} {plan : Option tx.LowerStep}
    (ready : LowerStackReady s) (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (plan, mid)) :
    (∃ linkCrossed ipCrossed, ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) ∧
      mid = { s with
        link := mid.link, ip := mid.ip, link_due := mid.link_due, lookups := mid.lookups } := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨b, needs, run⟩ := Library.bind_ok_inv run
  cases b with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨linkPlan, from_⟩, first, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨next, prepared, rfl, start⟩ := prepare_link_native first
    cases next with
    | none => exact prepare_after_link_native ready prepared start run
    | some hd =>
      cases Library.ok_inj run
      have ipEq : mid.ip = s.ip := congrArg (·.ip) start
      exact ⟨⟨_, _, .link prepared ipEq⟩, by
        rw [ipEq]; exact congrArg (fun x : stackOn! lm im => { x with lookups := mid.lookups }) start⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    have skips := StackDriven.Prepare.link_prepare_when_stack_skips s needs ready.linkDue ready.linkClock
    rw [LinkEffect.advance_eq, bind_ok] at run
    exact prepare_after_link_native (from_ := { s with link := LinkEffect.advancedLink s.link s.last_now })
      ready skips rfl run

#print axioms coldWildcardLowerPrepared_of_run

end StackGlue.Poll
