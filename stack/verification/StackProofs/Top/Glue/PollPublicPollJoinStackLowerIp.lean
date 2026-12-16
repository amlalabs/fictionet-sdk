import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerHistory

/-! # IP through one native lower step

The native calls of IP in a lower step, read through IP's own laws. So the log it goes on
from has the owed clause at the end as well, for whatever text that clause has. What IP
handed down is the same as in `ColdWildcardLowerCrossed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- IP went on from the log `l` and has the history `h`. -/
def PublicIpWent (m : PublicModel p) (l : List IpNativeRoutedEv) (ip : StackDriven.IpState p.R p.MB)
    (h : List IpEv) : Prop :=
  ∃ es, PublicIpRel m ip (l ++ es) h

private theorem PublicIpWent.of {l es more : List IpNativeRoutedEv} {ip : StackDriven.IpState p.R p.MB}
    {h : List IpEv} (rel : PublicIpRel m ip (l ++ es ++ more) h) : PublicIpWent m l ip h :=
  ⟨es ++ more, by rwa [← List.append_assoc]⟩

/-- A preparation, and then the packet IP writes if the plan is one of IP's. -/
theorem ColdWildcardLowerPrepared.ip_went (spec : PublicIpSpec p) {s mid : Stack p.R p.MB}
    {plan : Option tx.LowerStep} {lhe : List PollLinkEv} {ihe : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : PublicIpRel m s.ip l h) (clock : s.ip.host.now.val ≤ callTime s.last_now) :
    PublicIpWent m l mid.ip (h ++ ihe) ∧
      ∀ plan', plan = some (.Ip plan') → ∀ (body packet : Slice U8) (ip : StackDriven.IpState p.R p.MB),
        body.length = plan'.total.val - plan'.link_len.val →
        (ipTakes p.R p.MB).LayerInst.emit mid.ip s.last_now body = ok (ip, packet) →
        PublicIpWent m l ip (h ++ [.down (.unit plan'.request packet.val)]) := by
  obtain ⟨_, _, es, ran, kept, _, some_, _⟩ := (spec m).prepareAt s.last_now rel clock
  have link : ∀ (next : Option (layer.Header fictionet_interface_frames.Device)) (plan' : tx.IpOnlyPlan),
      (next.map fun hd => tx.LowerStep.Link { len := hd.len, frame_len := hd.len }) ≠ some (.Ip plan') := by
    intro next _ same; cases next <;> cases same
  cases prepared with
  | idle _ idle =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    exact ⟨⟨es, by rwa [List.append_nil]⟩, fun _ none_ => by cases none_⟩
  | link _ same =>
    exact ⟨⟨[], by rwa [List.append_nil, List.append_nil, same]⟩, fun _ none_ => by cases none_⟩
  | @ip _ unit hd total _ ready _ size =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    refine ⟨⟨es, by rwa [List.append_nil]⟩, ?_⟩
    rintro _ ⟨⟩ body packet ip length emitted
    obtain ⟨_, _, _, emits, _⟩ := some_ unit rfl
    obtain ⟨_, _, _, native, _, wrote, _⟩ := emits body (by dsimp only at length; omega)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans emitted)
    exact .of wrote
  | @refused _ _ _ unit why _ _ ready _ dropped _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨_, _, native, left_, _⟩ := (some_ unit rfl).2.2.2.2.1 why
    cases Library.ok_inj (native.symm.trans dropped)
    exact ⟨.of left_, fun _ none_ => (link _ _ none_).elim⟩
  | @deferred _ _ _ _ unit _ retry _ _ ready _ _ _ kept' =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨_, _, native, ⟨waits, _⟩, _⟩ := (some_ unit rfl).2.2.2.2.2
    obtain ⟨_, again, stays⟩ := (publicIpBoundary m).deferredFor retry native waits
    cases Library.ok_inj (again.symm.trans kept')
    exact ⟨.of stays, fun _ none_ => (link _ _ none_).elim⟩

/-- IP after the whole step: what it handed down, and a log with the owed clause. -/
theorem ColdWildcardLowerCrossed.ip_went (spec : PublicIpSpec p) {s out : Stack p.R p.MB} {now : time.Instant}
    {dev dev' : p.D} {went : iface.Went} {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed p.driver now s out dev dev' went lhe ihe frames) {l : List IpNativeRoutedEv}
    {h : List IpEv} (rel : PublicIpRel m s.ip l h) (clock : s.ip.host.now.val ≤ callTime s.last_now) :
    PublicIpWent m l out.ip (h ++ ihe) := by
  cases crossed with
  | nothing prepared | full prepared => exact (prepared.ip_went spec rel clock).1
  | link prepared _ _ _ _ _ progress =>
    obtain ⟨es, kept⟩ := (prepared.ip_went spec rel clock).1
    obtain ⟨_, native, stays⟩ := (publicIpBoundary m).lowerProgress kept
    cases Library.ok_inj (native.symm.trans progress)
    exact ⟨es, stays⟩
  | @ip _ plan buf _ body packet _ _ _ _ prepared _ enough part emitted =>
    obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
    change plan.frame_len.val ≤ buf.val.length at enough
    exact (prepared.ip_went spec rel clock).2 plan rfl body packet out.ip
      (by rw [Slice.length, part, List.length_drop, List.length_take]; omega) emitted

#print axioms ColdWildcardLowerPrepared.ip_went
#print axioms ColdWildcardLowerCrossed.ip_went

end StackGlue.Poll
