import StackProofs.Top.Glue.PollPublicPollJoinLowerSent
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollPublicPollJoinStackLowerLimit
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerHistory
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollEgressIpClockLeaves

/-! # The message a lower step sends is the unit IP handed down in it

The native step and the crossings read off it are functions of the same state, so the plan,
the room and the octets are the same in both. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

/-- One state has one preparation. -/
theorem ColdWildcardLowerPrepared.once {s mid mid' : stackOn! lm im} {plan plan' : Option tx.LowerStep}
    {lhe lhe' : List PollLinkEv} {ihe ihe' : List IpEv} (a : ColdWildcardLowerPrepared s mid plan lhe ihe)
    (b : ColdWildcardLowerPrepared s mid' plan' lhe' ihe') (own : ∃ p, plan = some (.Ip p)) :
    mid'.ip = mid.ip ∧ plan' = plan := by
  obtain ⟨p, rfl⟩ := own
  have link : ∀ (next : Option (layer.Header fictionet_interface_frames.Device)),
      some (tx.LowerStep.Ip p) ≠ next.map fun hd => tx.LowerStep.Link { len := hd.len, frame_len := hd.len } := by
    intro next same; cases next <;> cases same
  generalize is : some (tx.LowerStep.Ip p) = planned at a
  cases a with
  | idle | link => cases is
  | refused | deferred => exact (link _ is).elim
  | ip idle ready resolved size =>
    cases b with
    | idle _ ready' => cases (Library.ok_pair_inj (ready.symm.trans ready')).1
    | link idle' => cases (Library.ok_pair_inj (idle.symm.trans idle')).1
    | ip idle' ready' resolved' size' =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj (idle.symm.trans idle')
      obtain ⟨one, same⟩ := Library.ok_pair_inj (ready.symm.trans ready')
      obtain rfl := Option.some.inj one
      obtain ⟨head, -⟩ := Library.ok_pair_inj (resolved.symm.trans resolved')
      obtain rfl := layer.Sending.Now.inj head
      obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
      exact ⟨same.symm, rfl⟩
    | refused idle' ready' never =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj (idle.symm.trans idle')
      obtain ⟨one, -⟩ := Library.ok_pair_inj (ready.symm.trans ready')
      obtain rfl := Option.some.inj one
      cases (Library.ok_pair_inj (resolved.symm.trans never)).1
    | deferred idle' ready' later =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj (idle.symm.trans idle')
      obtain ⟨one, -⟩ := Library.ok_pair_inj (ready.symm.trans ready')
      obtain rfl := Option.some.inj one
      cases (Library.ok_pair_inj (resolved.symm.trans later)).1

/-- The ring offered the plan's request. -/
theorem ColdWildcardLowerPrepared.front {s mid : stackOn! lm im} {plan : tx.IpOnlyPlan} {lhe : List PollLinkEv}
    {ihe : List IpEv} (prepared : ColdWildcardLowerPrepared s mid (some (.Ip plan)) lhe ihe) :
    ∃ found, fictionet_layer_ip.Host.front (StackEffect.Tx.ipMem im) mid.ip.host = ok (some found) ∧
      found.requested = plan.request := by
  generalize is : some (tx.LowerStep.Ip plan) = planned at prepared
  cases prepared with
  | idle | link => cases is
  | @refused _ _ _ _ _ next | @deferred _ _ _ _ _ _ _ next => cases next <;> cases is
  | ip _ ready => cases is; exact ⟨_, (Offered.of_prepare ready).front StackDriven.ipMem_laws, rfl⟩

theorem ColdWildcardLowerPrepared.silent {s mid : stackOn! lm im} {plan : Option tx.LowerStep} {lhe : List PollLinkEv}
    {ihe : List IpEv} (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) :
    (downs ihe).filterMap ipUnitFrame = [] := by
  cases prepared <;> rfl

/-- The preparation of the stack with no limit on Link, from that of the native one. -/
private theorem prepare_unlimited {s ready : stackOn! lm im} {plan : Option tx.LowerStep}
    (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (plan, ready)) :
    tx.Stack.prepare_lower lm.mem im.mem (unlimitedStack s) = ok (plan, unlimitedStack ready) := by
  have same := LowerLimit.prepare_lower_free s core.num.Usize.MAX
  rw [run, bind_tc_eq, Std.bind_ok] at same
  exact same

/-- **The messages read off the native lower step are the units IP handed down in it**, at
IP's clock after the step. -/
theorem ColdWildcardLowerCrossed.sent {driver : device.Device D} {now : fictionet_core.Time} {s out : stackOn! lm im}
    {dev dev' : D} {went : iface.Went} {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed driver now (unlimitedStack s) out dev dev' went lhe ihe frames)
    (ready : LowerStackReady (unlimitedStack s)) {sent : List (Nat × StackBoundary.Frame)}
    (read : lowerStepSent driver now s dev = ok sent) :
    sent = ((downs ihe).filterMap ipUnitFrame).map (out.ip.host.now.val, ·) := by
  unfold lowerStepSent at read
  obtain ⟨⟨plan, mid⟩, prepare, read⟩ := Library.bind_ok_inv read
  simp only [uncurry_apply_pair] at read
  obtain ⟨⟨_, _, native⟩, shape⟩ := coldWildcardLowerPrepared_of_run ready (prepare_unlimited prepare)
  have clock : mid.last_now = s.last_now := congrArg (·.last_now) shape
  cases crossed with
  | nothing prepared =>
    rw [prepared.silent]
    rcases plan with _ | _ | plan
    · exact (Library.ok_inj read).symm
    · exact (Library.ok_inj read).symm
    · cases (native.once prepared ⟨_, rfl⟩).2
  | full prepared length transmit unavailable =>
    rw [prepared.silent]
    rcases plan with _ | _ | plan
    · exact (Library.ok_inj read).symm
    · exact (Library.ok_inj read).symm
    · obtain ⟨-, same⟩ := native.once prepared ⟨_, rfl⟩
      obtain rfl := Option.some.inj same
      obtain ⟨size, sized, read⟩ := Library.bind_ok_inv read
      obtain rfl := Library.ok_inj (sized.symm.trans length)
      obtain ⟨⟨room, _⟩, asked, read⟩ := Library.bind_ok_inv read
      simp only [uncurry_apply_pair] at read
      cases transmit_receipt_of_lent asked with
      | denied => exact (Library.ok_inj read).symm
      | granted transmit' enough =>
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj (transmit'.symm.trans transmit)
        rcases unavailable with none_ | ⟨_, is, short⟩
        · cases none_
        · cases Option.some.inj is; exact absurd short (not_lt.mpr enough)
  | link prepared =>
    rw [prepared.silent]
    rcases plan with _ | _ | plan
    · exact (Library.ok_inj read).symm
    · exact (Library.ok_inj read).symm
    · cases (native.once prepared ⟨_, rfl⟩).2
  | @ip mid' plan' buf _ body packet _ _ _ _ prepared transmit enough part emitted =>
    obtain ⟨sameIp, same⟩ := prepared.once native ⟨_, rfl⟩
    subst same
    obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
    obtain ⟨size, sized, read⟩ := Library.bind_ok_inv read
    obtain rfl := Library.ok_inj sized
    obtain ⟨⟨room, _⟩, asked, read⟩ := Library.bind_ok_inv read
    simp only [uncurry_apply_pair] at read
    cases transmit_receipt_of_lent asked with
    | denied transmit' unavailable =>
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj (transmit'.symm.trans transmit)
      rcases unavailable with none_ | ⟨_, is, short⟩
      · cases none_
      · cases Option.some.inj is; exact absurd short (not_lt.mpr enough)
    | @granted given _ transmit' _ =>
      obtain ⟨is, -⟩ := Library.ok_pair_inj (transmit'.symm.trans transmit)
      obtain rfl := Option.some.inj is
      have g₁ : plan'.link_len ≤ plan'.total := ordered
      have g₂ : plan'.total ≤ plan'.frame_len := fits
      have g₃ : plan'.frame_len ≤ Slice.len given := enough
      unfold lowerEmitSent at read
      simp only [g₁, g₂, g₃, decide_true, Bool.and_self, ↓reduceIte] at read
      obtain ⟨sub, back, opened, value, _⟩ := index_range_mut given plan'.link_len plan'.total
        ⟨ordered, fits.trans enough⟩
      rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, opened, Std.bind_ok, uncurry_apply_pair] at read
      obtain rfl : sub = body := by
        apply Slice.ext
        rw [value, part, List.slice, List.drop_take]
      have ip : mid.ip = mid'.ip := sameIp
      rw [ip, clock] at read
      obtain ⟨⟨after, written⟩, wrote, read⟩ := Library.bind_ok_inv read
      simp only [uncurry_apply_pair] at read
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (wrote.symm.trans emitted)
      obtain ⟨found, front, request⟩ := prepared.front
      rw [front, Result.match.ok] at read
      dsimp only at read
      rw [← Library.ok_inj read, request]
      rfl

#print axioms ColdWildcardLowerCrossed.sent

end StackGlue.Poll
