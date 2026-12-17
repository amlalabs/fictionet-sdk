import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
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

/-- IP went on from the log `l` and the history `h` by `more`. The messages it owed and sent are
the units in `more`, at its clock. -/
def PublicIpWent (m : PublicModel p) (l : List IpNativeRoutedEv) (h : List IpEv) (ip : StackDriven.IpState p.R p.MB)
    (more : List IpEv) : Prop :=
  ∃ es, PublicIpRel m ip (l ++ es) (h ++ more) ∧
    ipOwedOutputs es = ((downs more).filterMap ipUnitFrame).map (ip.host.now.val, ·)

/-- It handed no unit down. -/
private theorem PublicIpWent.quiet {l es : List IpNativeRoutedEv} {h more : List IpEv}
    {first last : StackDriven.IpState p.R p.MB} (here : PublicIpRel m first l h)
    (there : PublicIpRel m last (l ++ es) (h ++ more)) (none_ : (downs more).filterMap ipUnitFrame = []) :
    PublicIpWent m l h last more := ⟨es, there, by rw [ipOwed_quiet here.1 there.1 none_, none_]; rfl⟩

/-- A preparation, and then the packet IP writes if the plan is one of IP's. -/
theorem ColdWildcardLowerPrepared.ip_went (spec : PublicIpSpec p) {s mid : Stack p.R p.MB}
    {plan : Option tx.LowerStep} {lhe : List PollLinkEv} {ihe : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : PublicIpRel m s.ip l h) (clock : s.ip.host.now.val ≤ callTime s.last_now) :
    PublicIpWent m l h mid.ip ihe ∧ ((downs ihe).filterMap ipUnitFrame = []) ∧
      ∀ plan', plan = some (.Ip plan') → ∀ (body packet : Slice U8) (ip : StackDriven.IpState p.R p.MB),
        body.length = plan'.total.val - plan'.link_len.val →
        (ipTakes p.R p.MB).LayerInst.emit mid.ip s.last_now body = ok (ip, packet) →
        PublicIpWent m l h ip [.down (.unit plan'.request packet.val)] := by
  obtain ⟨_, _, es, ran, kept, _, some_, _⟩ := (spec m).prepareAt s.last_now rel clock
  have link : ∀ (next : Option (layer.Header fictionet_interface_frames.Device)) (plan' : tx.IpOnlyPlan),
      (next.map fun hd => tx.LowerStep.Link { len := hd.len, frame_len := hd.len }) ≠ some (.Ip plan') := by
    intro next _ same; cases next <;> cases same
  cases prepared with
  | idle _ idle =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    exact ⟨.quiet (es := es) rel (by rwa [List.append_nil]) rfl, rfl, fun _ none_ => by cases none_⟩
  | link _ same =>
    exact ⟨.quiet (es := []) rel (by rwa [List.append_nil, List.append_nil, same]) rfl, rfl, fun _ none_ => by cases none_⟩
  | @ip _ unit hd total _ ready _ size =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    refine ⟨.quiet (es := es) rel (by rwa [List.append_nil]) rfl, rfl, ?_⟩
    rintro _ ⟨⟩ body packet ip length emitted
    obtain ⟨_, _, _, emits, _⟩ := some_ unit rfl
    obtain ⟨_, _, es', native, _, wrote, at_, _⟩ := emits body (by dsimp only at length; omega)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans emitted)
    refine ⟨es ++ es', by rw [← List.append_assoc]; exact wrote, ?_⟩
    rw [ipOwedOutputs_append, ipOwed_quiet (more := []) rel.1 (by rw [List.append_nil]; exact kept.1) rfl, List.nil_append,
      (IpLogShows.of_kept kept.1.kept wrote.1.kept).no_send at_ (by simp), ip_emit_clock kept.1 native]
  | @refused _ _ _ unit why _ _ ready _ dropped _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨es', _, native, left_, _⟩ := (some_ unit rfl).2.2.2.2.1 why
    cases Library.ok_inj (native.symm.trans dropped)
    exact ⟨.quiet rel (by rw [← List.append_assoc]; exact left_) rfl, rfl, fun _ none_ => (link _ _ none_).elim⟩
  | @deferred _ _ _ _ unit _ retry _ _ ready _ _ _ kept' =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨_, _, native, ⟨waits, _⟩, _⟩ := (some_ unit rfl).2.2.2.2.2
    obtain ⟨_, again, stays⟩ := (publicIpBoundary m).deferredFor retry native waits
    cases Library.ok_inj (again.symm.trans kept')
    exact ⟨.quiet rel (by rw [← List.append_assoc]; exact stays) rfl, rfl, fun _ none_ => (link _ _ none_).elim⟩

/-- IP after the whole step: what it handed down, and a log with the owed clause. -/
theorem ColdWildcardLowerCrossed.ip_went (spec : PublicIpSpec p) {s out : Stack p.R p.MB} {now : time.Instant}
    {dev dev' : p.D} {went : iface.Went} {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed p.driver now s out dev dev' went lhe ihe frames) {l : List IpNativeRoutedEv}
    {h : List IpEv} (rel : PublicIpRel m s.ip l h) (clock : s.ip.host.now.val ≤ callTime s.last_now) :
    PublicIpWent m l h out.ip ihe := by
  cases crossed with
  | nothing prepared | full prepared => exact (prepared.ip_went spec rel clock).1
  | link prepared _ _ _ _ _ progress =>
    obtain ⟨⟨es, kept, _⟩, none_, _⟩ := prepared.ip_went spec rel clock
    obtain ⟨_, native, stays⟩ := (publicIpBoundary m).lowerProgress kept
    cases Library.ok_inj (native.symm.trans progress)
    exact .quiet rel stays none_
  | @ip _ plan buf _ body packet _ _ _ _ prepared _ enough part emitted =>
    obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
    change plan.frame_len.val ≤ buf.val.length at enough
    exact (prepared.ip_went spec rel clock).2.2 plan rfl body packet out.ip
      (by rw [Slice.length, part, List.length_drop, List.length_take]; omega) emitted

#print axioms ColdWildcardLowerPrepared.ip_went
#print axioms ColdWildcardLowerCrossed.ip_went

end StackGlue.Poll
