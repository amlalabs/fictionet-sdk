import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerStep
import StackProofs.Top.Glue.PollNativeLowerDrainCache

/-! # The finite native lower drain on the reached Link and IP state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}
variable {E : Type} {linkBase : lm.State} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix}
variable {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}

/-- The lower steps of one drain in order, each from the stack and device the
one before returned. The flag is the drain's answer. -/
inductive ColdWildcardLowerSteps (driver : device.Device D) (now : fictionet_core.Time) :
    stackOn! lm im → D → stackOn! lm im → D → Bool → List PollLinkEv → List IpEv → List (List U8) → Prop where
  | nothing {s out dev dev' linkCrossed ipCrossed frames}
      (step : ColdWildcardLowerCrossed driver now s out dev dev' .Nothing linkCrossed ipCrossed frames) :
      ColdWildcardLowerSteps driver now s dev out dev' true linkCrossed ipCrossed frames
  | dropped {s mid out dev midDev dev' continues linkFirst ipFirst first linkRest ipRest rest}
      (step : ColdWildcardLowerCrossed driver now s mid dev midDev .Nothing linkFirst ipFirst first)
      (more : ColdWildcardLowerSteps driver now mid midDev out dev' continues linkRest ipRest rest) :
      ColdWildcardLowerSteps driver now s dev out dev' continues
        (linkFirst ++ linkRest) (ipFirst ++ ipRest) (first ++ rest)
  | full {s out dev dev' linkCrossed ipCrossed frames}
      (step : ColdWildcardLowerCrossed driver now s out dev dev' .Full linkCrossed ipCrossed frames) :
      ColdWildcardLowerSteps driver now s dev out dev' false linkCrossed ipCrossed frames
  | sent {s mid out dev midDev dev' continues linkFirst ipFirst first linkRest ipRest rest}
      (step : ColdWildcardLowerCrossed driver now s mid dev midDev .Sent linkFirst ipFirst first)
      (more : ColdWildcardLowerSteps driver now mid midDev out dev' continues linkRest ipRest rest) :
      ColdWildcardLowerSteps driver now s dev out dev' continues
        (linkFirst ++ linkRest) (ipFirst ++ ipRest) (first ++ rest)

theorem ColdWildcardLowerReturn.trans {start mid final : stackOn! lm im}
    {ll le le' : List E} {lh lhe lhe' : List PollLinkEv} {il ie ie' : List IpNativeRoutedEv}
    {ih ihe ihe' : List IpEv}
    (first : ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor start mid ll lh il ih le lhe ie ihe)
    (next : ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor mid final
      (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) le' lhe' ie' ihe') :
    ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor start final ll lh il ih
      (le ++ le') (lhe ++ lhe') (ie ++ ie') (ihe ++ ihe') := by
  have now_ : mid.last_now = start.last_now := congrArg (·.last_now) first.stack
  have linkAt := next.linkAt
  have linkOnTime := next.linkOnTime
  have ipAt := next.ipAt
  have ipOnTime := next.ipOnTime
  rw [now_] at linkAt linkOnTime ipAt ipOnTime
  rw [clock_append_at first.linkAt] at linkAt linkOnTime
  exact
    { lower := by simpa only [List.append_assoc] using next.lower
      linkAt := at_append first.linkAt linkAt
      linkOnTime := fun x => by simpa using linkOnTime (first.linkOnTime x)
      ipAt := at_append first.ipAt ipAt
      ipOnTime := fun x => by simpa using ipOnTime (first.ipOnTime x)
      stack := next.stack.trans (congrArg
        (fun x : stackOn! lm im => { x with
          link := final.link, ip := final.ip, link_due := final.link_due, lookups := final.lookups }) first.stack)
      ready := next.ready }

/-- The frames sent are exactly the units Link handed down, in order. -/
theorem ColdWildcardLowerSteps.frames_are_downs {s out : stackOn! lm im} {dev dev' : D} {continues : Bool}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv} {frames : List (List U8)}
    (steps : ColdWildcardLowerSteps driver now s dev out dev' continues linkCrossed ipCrossed frames) :
    downs linkCrossed = frames.map (.unit ()) := by
  have still : ∀ {s out : stackOn! lm im} {plan : Option tx.LowerStep} {linkCrossed ipCrossed},
      ColdWildcardLowerPrepared s out plan linkCrossed ipCrossed → downs linkCrossed = [] := by
    intro s out plan linkCrossed ipCrossed prepared
    cases prepared <;> rfl
  have one : ∀ {s out : stackOn! lm im} {dev dev' : D} {went linkCrossed ipCrossed} {frames : List (List U8)},
      ColdWildcardLowerCrossed driver now s out dev dev' went linkCrossed ipCrossed frames →
      downs linkCrossed = frames.map (.unit ()) := by
    intro s out dev dev' went linkCrossed ipCrossed frames crossed
    cases crossed with
    | nothing prepared | full prepared => exact still prepared
    | link prepared =>
      rw [downs_append, still prepared]
      rfl
    | ip => rfl
  induction steps with
  | nothing step | full step => exact one step
  | sent step _ ih | dropped step _ ih => rw [downs_append, one step, ih, List.map_append]

/-- Every returned lower drain. When it lets the transports go on, IP's clock
is the poll's clock and its IPv6 route cache is fresh there, whether or not it
was at the start. -/
theorem coldWildcardMany_lower_drain_of_run {before after : stackOn! lm im} {dev dev' : D}
    {changed continues marked : Bool}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor before ll lh il ih)
    (ready : LowerStackReady before)
    (run : LowerDrain driver now before dev changed after dev' continues marked) :
    ∃ le lhe ie ihe frames,
      ColdWildcardLowerSteps driver now before dev after dev' continues lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor before after ll lh il ih le lhe ie ihe ∧
      marked = (changed || !frames.isEmpty) ∧
      (continues = true → IpLast6FreshAtPollClock after) := by
  induction run generalizing ll lh il ih with
  | idle step =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardMany_lower_step_of_run lower ready step
    refine ⟨le, lhe, ie, ihe, frames, .nothing crossed, returned, ?_,
      fun _ => (lower_step_nothing_last6_fresh lower.clock step).2⟩
    cases crossed
    simp
  | retry step => exact (lower_step_ne_retry step rfl).elim
  | blocked step =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardMany_lower_step_of_run lower ready step
    refine ⟨le, lhe, ie, ihe, frames, .full crossed, returned, ?_, fun no => by cases no⟩
    cases crossed
    simp
  | sent step _ more =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardMany_lower_step_of_run lower ready step
    obtain ⟨le', lhe', ie', ihe', frames', steps, after, marked, fresh⟩ := more returned.lower returned.ready
    refine ⟨_, _, _, _, _, .sent crossed steps, returned.trans after, ?_, fresh⟩
    rw [marked]
    cases crossed <;> simp
  | dropped step _ _ more =>
    obtain ⟨le, lhe, ie, ihe, frames, crossed, returned⟩ := coldWildcardMany_lower_step_of_run lower ready step
    obtain ⟨le', lhe', ie', ihe', frames', steps, after, marked, fresh⟩ := more returned.lower returned.ready
    refine ⟨_, _, _, _, _, .dropped crossed steps, returned.trans after, ?_, fresh⟩
    rw [marked]
    cases crossed
    simp

#print axioms ColdWildcardLowerReturn.trans
#print axioms ColdWildcardLowerSteps.frames_are_downs
#print axioms coldWildcardMany_lower_drain_of_run

end StackGlue.Poll
