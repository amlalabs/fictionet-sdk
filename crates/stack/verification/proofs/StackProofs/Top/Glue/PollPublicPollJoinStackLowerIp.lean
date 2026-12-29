import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerHistory

/-! # IP through one native lower step

The native calls of IP in a lower step, read through IP's own laws. So the log it goes on
from has the owed clause at the end as well, for whatever text that clause has. What IP
handed down is the same as in `ColdWildcardLowerCrossed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- IP went on from the log `l` and the history `h` by `more`, in calls at `T`. The messages it owed and sent are
the units in `more`, at its clock. -/
def PublicIpWent (m : PublicModel p) (T : U64) (l : List IpNativeRoutedEv) (h : List IpEv)
    (ip : StackDriven.IpState p.R p.MB) (more : List IpEv) : Prop :=
  ∃ es, PublicIpRel m ip (l ++ es) (h ++ more) ∧ Stamped m.ipRules l T (l ++ es) ∧
    ipOwedOutputs es = ((downs more).filterMap ipUnitFrame).map (ip.host.now.val, ·)

/-- It handed no unit down. -/
private theorem PublicIpWent.quiet {T : U64} {l es : List IpNativeRoutedEv} {h more : List IpEv}
    {first last : StackDriven.IpState p.R p.MB} (here : PublicIpRel m first l h)
    (there : PublicIpRel m last (l ++ es) (h ++ more)) (stamped : Stamped m.ipRules l T (l ++ es))
    (none_ : (downs more).filterMap ipUnitFrame = []) : PublicIpWent m T l h last more :=
  ⟨es, there, stamped, by rw [ipOwed_quiet here.1 there.1 none_, none_]; rfl⟩

/-- A preparation, and then the packet IP writes if the plan is one of IP's. -/
theorem ColdWildcardLowerPrepared.ip_went (spec : PublicIpSpec p) {s mid : stackOn! p.link p.R p.MB}
    {plan : Option tx.LowerStep} {lhe : List PollLinkEv} {ihe : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : PublicIpRel m s.ip l h) (clock : s.ip.host.now.val ≤ callTime s.last_now) :
    PublicIpWent m s.last_now l h mid.ip ihe ∧ ((downs ihe).filterMap ipUnitFrame = []) ∧
      ∀ plan', plan = some (.Ip plan') → ∀ (body packet : Slice U8) (ip : StackDriven.IpState p.R p.MB),
        body.length = plan'.total.val - plan'.link_len.val →
        (ipTakes p.R p.MB).LayerInst.emit mid.ip s.last_now body = ok (ip, packet) →
        PublicIpWent m s.last_now l h ip [.down (.unit plan'.request packet.val)] := by
  obtain ⟨_, _, es, ran, kept, at_, some_, none_⟩ := (spec m).prepareAt s.last_now rel clock
  have stamped : Stamped m.ipRules l s.last_now (l ++ es) :=
    (Stamped.refl l _).prepared at_ (fun header is => (some_ header is).2.2.1) fun is => (none_ is).1
  have link : ∀ (next : Option (layer.Header fictionet_interface_frames.Device)) (plan' : tx.IpOnlyPlan),
      (next.map fun hd => tx.LowerStep.Link { len := hd.len, frame_len := hd.len }) ≠ some (.Ip plan') := by
    intro next _ same; cases next <;> cases same
  cases prepared with
  | idle _ idle =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    exact ⟨.quiet (es := es) rel (by rwa [List.append_nil]) stamped rfl, rfl, fun _ none_ => by cases none_⟩
  | link _ same =>
    exact ⟨.quiet (es := []) rel (by rwa [List.append_nil, List.append_nil, same])
      (by rw [List.append_nil]; exact .refl _ _) rfl, rfl, fun _ none_ => by cases none_⟩
  | @ip _ unit hd total _ ready _ size =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    refine ⟨.quiet (es := es) rel (by rwa [List.append_nil]) stamped rfl, rfl, ?_⟩
    rintro _ ⟨⟩ body packet ip length emitted
    obtain ⟨_, _, _, emits, _⟩ := some_ unit rfl
    obtain ⟨_, _, es', native, _, wrote, at_, onTime⟩ := emits body (by dsimp only at length; omega)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans emitted)
    refine ⟨es ++ es', by rw [← List.append_assoc]; exact wrote,
      by rw [← List.append_assoc]; exact stamped.grow at_ onTime, ?_⟩
    rw [ipOwedOutputs_append, ipOwed_quiet (more := []) rel.1 (by rw [List.append_nil]; exact kept.1) rfl, List.nil_append,
      (IpLogShows.of_kept kept.1.kept wrote.1.kept).no_send at_ (by simp), ip_emit_clock kept.1 native]
  | @refused _ _ _ unit why _ _ ready _ dropped _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨_, es', native, left_, at_, onTime⟩ := (some_ unit rfl).2.2.2.2.1 why
    cases Library.ok_inj (native.symm.trans dropped)
    exact ⟨.quiet (es := es ++ es') rel (by rw [← List.append_assoc]; exact left_)
      (by rw [← List.append_assoc]; exact stamped.grow at_ onTime) rfl, rfl, fun _ none_ => (link _ _ none_).elim⟩
  | @deferred _ _ _ _ unit _ retry _ _ ready _ _ _ kept' _ _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨_, es', native, ⟨waits, _⟩, at_, onTime⟩ := (some_ unit rfl).2.2.2.2.2
    obtain ⟨_, again, stays⟩ := (publicIpBoundary m).deferredFor retry native waits
    cases Library.ok_inj (again.symm.trans kept')
    exact ⟨.quiet (es := es ++ es') rel (by rw [← List.append_assoc]; exact stays)
      (by rw [← List.append_assoc]; exact stamped.grow at_ onTime) rfl, rfl, fun _ none_ => (link _ _ none_).elim⟩

/-- IP after the whole step: what it handed down, and its log. -/
theorem ColdWildcardLowerCrossed.ip_went (spec : PublicIpSpec p) {s out : stackOn! p.link p.R p.MB} {now : time.Instant}
    {dev dev' : p.D} {went : iface.Went} {lhe : List PollLinkEv} {ihe : List IpEv} {frames : List (List U8)}
    (crossed : ColdWildcardLowerCrossed p.driver now s out dev dev' went lhe ihe frames) {l : List IpNativeRoutedEv}
    {h : List IpEv} (rel : PublicIpRel m s.ip l h) (clock : s.ip.host.now.val ≤ callTime s.last_now) :
    PublicIpWent m s.last_now l h out.ip ihe := by
  cases crossed with
  | nothing prepared | full prepared => exact (prepared.ip_went spec rel clock).1
  | link prepared _ _ _ _ _ progress =>
    obtain ⟨⟨es, kept, stamped, _⟩, none_, _⟩ := prepared.ip_went spec rel clock
    obtain ⟨_, native, stays⟩ := (publicIpBoundary m).lowerProgress kept
    cases Library.ok_inj (native.symm.trans progress)
    exact .quiet rel stays stamped none_
  | @ip _ plan buf _ body packet _ _ _ _ prepared _ enough part emitted =>
    obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
    change plan.frame_len.val ≤ buf.val.length at enough
    exact (prepared.ip_went spec rel clock).2.2 plan rfl body packet out.ip
      (by rw [Slice.length, part, List.length_drop, List.length_take]; omega) emitted

#print axioms ColdWildcardLowerPrepared.ip_went
#print axioms ColdWildcardLowerCrossed.ip_went

end StackGlue.Poll
