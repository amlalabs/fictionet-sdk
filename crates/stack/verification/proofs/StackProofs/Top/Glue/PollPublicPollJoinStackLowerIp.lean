import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.LowerInside
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerHistory

/-! # IP through one native lower step

The native calls of IP in a lower step, read through IP's own laws. So the log it goes on
from has the owed clause at the end as well, for whatever text that clause has. What IP
handed down is the same as in `ColdWildcardLowerCrossed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- IP went on from the log `l` and the history `h` by `more`, in calls at `T`. The messages it owed and sent are
the units in `more`, at its clock. The link got only messages of `frames`. -/
def PublicIpWent (m : PublicModel p) (T : U64) (frames : List StackBoundary.Frame) (l : List IpNativeRoutedEv) (h : List IpEv)
    (ip : StackDriven.IpState p.ip) (more : List IpEv) : Prop :=
  ∃ es, PublicIpRel m ip (l ++ es) (h ++ more) ∧ Stamped m.ipClockRules l T (l ++ es) ∧
    ipOwedOutputs es = ((downs more).filterMap ipUnitFrame).map (ip.host.now.val, ·) ∧ LinkGets m.base.ipCfg frames es

variable {frames : List StackBoundary.Frame}

/-- It handed no unit down. -/
private theorem PublicIpWent.quiet {T : U64} {l es : List IpNativeRoutedEv} {h more : List IpEv}
    {first last : StackDriven.IpState p.ip} (here : PublicIpRel m first l h)
    (there : PublicIpRel m last (l ++ es) (h ++ more)) (stamped : Stamped m.ipClockRules l T (l ++ es))
    (none_ : (downs more).filterMap ipUnitFrame = []) (gets : LinkGets m.base.ipCfg frames es) : PublicIpWent m T frames l h last
        more :=
  ⟨es, there, stamped, by rw [ipOwed_quiet here.1 there.1 none_, none_]; rfl, gets⟩

/-- A preparation, and then the packet IP writes if the plan is one of IP's. -/
theorem ColdWildcardLowerPrepared.ip_went (spec : PublicIpSpec p) {s mid : stackOn! p.link p.ip}
    {plan : Option tx.LowerStep} {lhe : List PollLinkEv} {ihe : List IpEv}
    (prepared : ColdWildcardLowerPrepared s mid plan lhe ihe) (rel : PublicIpRel m s.ip m.ipLog m.ipEvents)
    (clock : s.ip.host.now.val ≤ callTime s.last_now) (owes : OwesAt s.last_now frames s.ip) :
    PublicIpWent m s.last_now frames m.ipLog m.ipEvents mid.ip ihe ∧ ((downs ihe).filterMap ipUnitFrame = []) ∧
      ∀ plan', plan = some (.Ip plan') → ∀ (body packet : Slice U8) (ip : StackDriven.IpState p.ip),
        body.length = plan'.total.val - plan'.link_len.val →
        (ipTakes p.ip).LayerInst.emit mid.ip s.last_now body = ok (ip, packet) →
        PublicIpWent m s.last_now frames m.ipLog m.ipEvents ip [.down (.unit plan'.request packet.val)] := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := id rel
  obtain ⟨_, _, es, _, ran, atEnd, quiet, -, at_, some_, none_⟩ := atSt.prepares (apart := m.Apart) s.last_now
  have tail := tail.append quiet
  have kept : PublicIpRel m _ (m.ipLog ++ es) m.ipEvents := ⟨⟨_, _, _, _, _, _, atEnd⟩, tail⟩
  have stamped : Stamped m.ipClockRules m.ipLog s.last_now (m.ipLog ++ es) :=
    (Stamped.refl m.ipLog _).prepared at_ (fun header is => (some_ header is).1) fun is => (none_ is).1
  have silent {ip es} (kept : PublicIpRel m ip (m.ipLog ++ es) m.ipEvents) : LinkGets m.base.ipCfg frames es :=
    .of_silent (more := []) rel.1.kept (by rw [List.append_nil]; exact kept.1.kept) (fun e here => (kept.2.extract e here).1)
      (fun _ => nofun) .nil ⟨rfl, rfl⟩
  have gets := silent kept
  have link : ∀ (next : Option (layer.Header fictionet_interface_frames.Device)) (plan' : tx.IpOnlyPlan),
      (next.map fun hd => tx.LowerStep.Link { len := hd.len, frame_len := hd.len }) ≠ some (.Ip plan') := by
    intro next _ same; cases next <;> cases same
  cases prepared with
  | idle _ idle =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans idle)
    exact ⟨.quiet (es := es) rel (by rwa [List.append_nil]) stamped rfl gets, rfl, fun _ none_ => by cases none_⟩
  | link _ same =>
    exact ⟨.quiet (es := []) rel (by rwa [List.append_nil, List.append_nil, same])
      (by rw [List.append_nil]; exact .refl _ _) rfl ⟨List.forall_mem_nil _, fun _ no => nomatch no⟩, rfl, fun _ none_ => by cases none_⟩
  | @ip _ unit hd total _ ready _ size =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    refine ⟨.quiet (es := es) rel (by rwa [List.append_nil]) stamped rfl gets, rfl, ?_⟩
    rintro _ ⟨⟩ body packet ip length emitted
    obtain ⟨_, _, es', native, wrote, quiet, at_, onTime, first⟩ :=
      (some_ unit rfl).2.emits (apart := m.Apart) s.last_now (out := body) (by dsimp only at length; omega)
    have wrote : PublicIpRel m _ _ _ := ⟨wrote, tail.append quiet⟩
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans emitted)
    obtain ⟨_, fewer, now_⟩ := owes.prepare ready
    obtain ⟨f, ev, _, _, _, rfl, sent⟩ := first now_.owes
    refine ⟨es ++ _, by rw [← List.append_assoc]; exact wrote, by rw [← List.append_assoc]; exact stamped.grow at_ onTime, ?_,
      gets.append ⟨by rcases sent with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp [movesHost], fun ev here address named => ?_⟩⟩
    · rw [ipOwedOutputs_append, ipOwed_quiet (more := []) rel.1 (by rw [List.append_nil]; exact kept.1) rfl, List.nil_append,
        (IpLogShows.of_kept kept.1.kept wrote.1.kept).no_send at_ (by simp), ip_emit_clock kept.1 native]
    · rcases List.mem_cons.mp here with is | here
      · cases is
        rcases sent with ⟨rfl, among⟩ | ⟨call, rfl, report⟩
        exacts [.inl ⟨f, fewer.subset among, named⟩, .inr ⟨call, f, report, named⟩]
      · cases List.mem_singleton.mp here; cases named
  | @refused _ _ _ unit why _ _ ready _ dropped _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    obtain ⟨_, es', native, left_, quiet, at_, onTime, first⟩ := (some_ unit rfl).2.gives_up (apart := m.Apart) s.last_now why
    have left_ : PublicIpRel m _ _ _ := ⟨left_, tail.append quiet⟩
    cases Library.ok_inj (native.symm.trans dropped)
    refine ⟨.quiet (es := es ++ es') rel (by rw [← List.append_assoc]; exact left_)
      (by rw [← List.append_assoc]; exact stamped.grow at_ onTime) rfl ?_, rfl, fun _ none_ => (link _ _ none_).elim⟩
    obtain ⟨_, fewer, now_⟩ := owes.prepare ready
    obtain ⟨f, ev, rfl, given⟩ := first now_.owes
    rcases given with ⟨_, rfl, among⟩ | ⟨call, _, rfl, report⟩ <;>
      refine gets.append ⟨by simp [movesHost], fun ev here address named => ?_⟩ <;>
      cases List.mem_singleton.mp here
    exacts [.inl ⟨f, fewer.subset among, named⟩, .inr ⟨call, f, report, named⟩]
  | @deferred _ _ _ _ unit _ retry _ _ ready _ _ _ kept' _ _ =>
    obtain ⟨_, _, es, ran, kept, at_, some_, -⟩ := (spec m).prepareAt s.last_now rel clock
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ready)
    have stamped := (Stamped.refl m.ipLog _).grow at_ (some_ unit rfl).2.2.1
    obtain ⟨_, es', native, ⟨waits, _⟩, at_, onTime⟩ := (some_ unit rfl).2.2.2.2.2
    obtain ⟨_, again, stays⟩ := (publicIpBoundary m).deferredFor retry native waits
    cases Library.ok_inj (again.symm.trans kept')
    rw [List.append_assoc] at stays
    exact ⟨.quiet (es := es ++ es') rel stays
      (by rw [← List.append_assoc]; exact stamped.grow at_ onTime) rfl
      (.of_silent rel.1.kept stays.1.kept (fun e here => (stays.2.extract e here).1) (by simp [NoRecordBelow])
          (by simp [NoUnitAbove]) ⟨rfl, rfl⟩),
      rfl, fun _ none_ => (link _ _ none_).elim⟩

/-- IP after the whole step: what it handed down, and its log. -/
theorem ColdWildcardLowerCrossed.ip_went (spec : PublicIpSpec p) {s out : stackOn! p.link p.ip} {now : fictionet_core.Time}
    {dev dev' : p.D} {went : iface.Went} {lhe : List PollLinkEv} {ihe : List IpEv} {written : List (List U8)}
    (crossed : ColdWildcardLowerCrossed p.driver now s out dev dev' went lhe ihe written)
    (rel : PublicIpRel m s.ip m.ipLog m.ipEvents) (clock : s.ip.host.now.val ≤ callTime s.last_now)
    (owes : OwesAt s.last_now frames s.ip) : PublicIpWent m s.last_now frames m.ipLog m.ipEvents out.ip ihe := by
  cases crossed with
  | nothing prepared | full prepared => exact (prepared.ip_went spec rel clock owes).1
  | link prepared _ _ _ _ _ progress =>
    obtain ⟨⟨es, kept, stamped, _, gets⟩, none_, _⟩ := prepared.ip_went spec rel clock owes
    obtain ⟨_, native, stays⟩ := (publicIpBoundary m).lowerProgress kept
    cases Library.ok_inj (native.symm.trans progress)
    exact .quiet rel stays stamped none_ gets
  | @ip _ plan buf _ body packet _ _ _ _ prepared _ enough part emitted =>
    obtain ⟨ordered, fits⟩ := prepared.ip_plan_ordered
    change plan.frame_len.val ≤ buf.val.length at enough
    exact (prepared.ip_went spec rel clock owes).2.2 plan rfl body packet out.ip
      (by rw [Slice.length, part, List.length_drop, List.length_take]; omega) emitted

#print axioms ColdWildcardLowerPrepared.ip_went
#print axioms ColdWildcardLowerCrossed.ip_went

end StackGlue.Poll
