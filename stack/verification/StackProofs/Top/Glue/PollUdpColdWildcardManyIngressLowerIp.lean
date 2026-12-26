import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLower
import StackProofs.Lemmas.IpLessons

/-! # IP after one native packet, its upper calls and its path report

`Within` is the frame: a call adds only its own events, and the log keeps its
stamp at this call's time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets
open Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {S : Type} {upper : Upper S}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {g : List IpNativeRoutedEv} {h : List IpEv} {now : U64}

/-- IP's relation within the calls at `now` from the log `g`. -/
local notation "IpWithin" =>
  Within (IpNativeUnifiedRel (R := R) (MB := MB) cfg e4 g4 g6 six ctor)
    (ipNativeRoutedRfc cfg e4 g4 g6 six) g now

private theorem ip_within_told {ip out : StackDriven.IpState R MB} {report : TooBig}
    (state : IpWithin ip h)
    (run : fictionet_layer_ip.Ip.path_too_big (StackEffect.Tx.ipMem R MB) ip now report = ok out) :
    IpWithin out (h ++ ipLessonCrossed (some report)) := by
  obtain ⟨l, rel, stamped⟩ := state
  obtain ⟨_, _, told, next, at', onTime⟩ := ipNativeUnifiedRel_call_pathTooBig now report rel
  obtain rfl := Library.ok_inj (told.symm.trans run)
  exact Within.grow stamped next at' onTime

/-- `error_taken` logs the path report the upper layer answered, if any. -/
private theorem ip_within_error_taken {ip out : StackDriven.IpState R MB} {before after : S}
    (state : IpWithin ip h) (run : error_taken upper ip before now = ok (out, after)) :
    ∃ lesson, upper.too_big_taken before = ok (lesson, after) ∧
      IpWithin out (h ++ ipLessonCrossed lesson) := by
  unfold error_taken at run
  obtain ⟨⟨lesson, _⟩, learned, run⟩ := Library.bind_ok_inv run
  cases lesson with
  | none =>
    cases Library.ok_inj run
    exact ⟨none, learned, by simpa [ipLessonCrossed] using state⟩
  | some report =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨some report, learned, ip_within_told state told⟩

/-- Native IP takes the path report before it releases the hold. The result is
the released state told the report. -/
private theorem ip_within_error_taken_release {ip released told out : StackDriven.IpState R MB}
    {before after : S} {refusal : Option (Option fictionet_layer_ip.Refused)}
    (direct : (ipTakes R MB).HoldsInst.release ip now refusal = ok released)
    (state : IpWithin released h)
    (run : error_taken upper ip before now = ok (told, after))
    (release : (ipTakes R MB).HoldsInst.release told now refusal = ok out) :
    ∃ lesson, upper.too_big_taken before = ok (lesson, after) ∧
      IpWithin out (h ++ ipLessonCrossed lesson) := by
  unfold error_taken at run
  obtain ⟨⟨lesson, _⟩, learned, run⟩ := Library.bind_ok_inv run
  cases lesson with
  | none =>
    cases Library.ok_inj run
    obtain rfl := Library.ok_inj (direct.symm.trans release)
    exact ⟨none, learned, by simpa [ipLessonCrossed] using state⟩
  | some report =>
    obtain ⟨_, taught, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨_, swapped, next⟩ := StackIpLessons.ip_commute (StackEffect.Tx.ipMem R MB) taught direct
    obtain rfl := Library.ok_inj (swapped.symm.trans release)
    exact ⟨some report, learned, ip_within_told state next⟩

/-- One native `deliver_ip_packet`: the branch it took, and IP's relation on
the state it returned, with exactly that branch's boundary events appended. -/
theorem ipPacketCrossed_of_run
    (holds : ∀ {before after : S} {now : U64} {record why},
      upper.arrive before now record = ok (some why, after) → RfcFormIpReading.ipBackUp why record)
    {ip out : StackDriven.IpState R MB} {before after : S}
    {packet : ToIp (Slice U8)} {refused : Option Taken}
    (receipt : IpNativeUnifiedArrives cfg e4 g4 g6 six ctor ip g h now packet)
    (run : deliver_ip_packet upper ip before now packet = ok (refused, out, after)) :
    ∃ crossed, IpPacketCrossed upper ip before now packet refused crossed ∧
      IpWithin out (h ++ crossed) := by
  obtain ⟨answer, reached, arrived, _, handled⟩ := receipt
  unfold deliver_ip_packet at run
  obtain ⟨told, told_first, run⟩ := StackEffect.RouteTold.of_run run
  obtain ⟨⟨_, _⟩, native, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (arrived.symm.trans native))
  rcases handled with ⟨es, related, at', onTime, hold, refuse⟩ | ⟨rfl, _, es, _, related, at', onTime⟩
  · cases answer with
    | Done =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨_, .taken arrived, Within.grow (Stamped.refl g now) (related (by simp)) at' onTime⟩
    | Refused why =>
      cases Library.ok_inj run
      exact ⟨_, .refused arrived, Within.grow (Stamped.refl g now) (related (by simp)) at' onTime⟩
    | Up record =>
      obtain ⟨kind, isError, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨refusal, handed⟩, delivered, run⟩ := Library.bind_ok_inv run
      obtain ⟨answered, answer, run⟩ := Library.bind_ok_inv run
      have state : IpWithin answered
          (h ++ .below packet :: .up (.record record) :: ipRefusalCrossed refusal) := by
        unfold answer_ip_refusal at answer
        cases refusal with
        | none =>
          cases Library.ok_inj answer
          exact Within.grow (Stamped.refl g now) (related (by simp)) at' onTime
        | some why =>
          obtain ⟨_, _, refusedRun, next, refusedAt, refusedOnTime⟩ := refuse record rfl why (holds delivered)
          obtain rfl := Library.ok_inj (refusedRun.symm.trans answer)
          exact Within.grow ((Stamped.refl g now).grow at' onTime)
            (by simpa [Machines.Calls.answer, ipRefusalCrossed] using next) refusedAt refusedOnTime
      cases kind with
      | false =>
        cases Library.ok_inj run
        exact ⟨_, .up told_first arrived isError delivered, state⟩
      | true =>
        obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        obtain ⟨_, lesson, next⟩ := ip_within_error_taken state learned
        exact ⟨_, .upError told_first arrived isError delivered lesson, by simpa using next⟩
    | Held =>
      obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have hold := (hold rfl).within ((Stamped.refl g now).grow at' onTime)
      unfold deliver_ip_held at held
      obtain ⟨record, read, held⟩ := Library.bind_ok_inv held
      obtain ⟨⟨handed, refusal⟩, handoff, held⟩ := Library.bind_ok_inv held
      obtain ⟨⟨_, _⟩, learned, held⟩ := Library.bind_ok_inv held
      obtain ⟨_, release, held⟩ := Library.bind_ok_inv held
      cases Library.ok_inj held
      cases record with
      | none =>
        cases Library.ok_inj handoff
        obtain ⟨_, direct, state⟩ := hold.drop
        obtain ⟨_, lesson, next⟩ := ip_within_error_taken_release direct state learned release
        exact ⟨_, .heldEmpty told_first arrived read lesson, by simpa using next⟩
      | some record =>
        obtain ⟨⟨answer, _⟩, delivered, handoff⟩ := Library.bind_ok_inv handoff
        obtain ⟨_, kept, handoff⟩ := Library.bind_ok_inv handoff
        cases Library.ok_inj handoff
        obtain ⟨_, sameRead, deliver⟩ := hold.held
        obtain ⟨quiet, refuse⟩ := deliver record (Library.ok_inj (sameRead.symm.trans read))
        cases answer with
        | none =>
          cases Library.ok_inj kept
          obtain ⟨_, direct, state⟩ := quiet
          obtain ⟨_, lesson, next⟩ := ip_within_error_taken_release direct state learned release
          exact ⟨_, .held told_first arrived read delivered lesson, by simpa [ipRefusalCrossed] using next⟩
        | some why =>
          obtain ⟨_, keptRun, _, direct, state⟩ := refuse why (holds delivered)
          obtain ⟨_, nativeKept, kept⟩ := Library.bind_ok_inv kept
          obtain rfl := Library.ok_inj (keptRun.symm.trans nativeKept)
          cases Library.ok_inj kept
          obtain ⟨_, lesson, next⟩ := ip_within_error_taken_release direct state learned release
          exact ⟨_, .held told_first arrived read delivered lesson, by simpa [ipRefusalCrossed] using next⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨_, .untaken arrived, Within.grow (Stamped.refl g now) related at' onTime⟩

end StackGlue.Poll
