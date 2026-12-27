import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.Echo.V4Echo
import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Settle
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Echo
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragNonFirst
import IpLayer.Lemmas.SpecFields.FragEvent4
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.PollEntryIpTimeoutFrame
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import StackProofs.Top.Glue.PollReassemblyDrop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Cut
import IpLayer.Top.Error4.Whole
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.SpecFields.StepArrive
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Top.Join.RoomMade
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import IpLayer.Top.Report4
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop Machines Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The RFC history and the native IP clock at the current egress cursor. -/
def IpRelAtFreshClock {E : Type}
    (Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop)
    (tick : U64) (s : StackDriven.IpState R MB) (h : List PollIpEv) : Prop :=
  (∃ l, Rel s l h) ∧ IpEgressClockReadyAt tick s

theorem IpRelAtFreshClock.to_ceiling {E : Type}
    {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
    {tick : U64} {s : StackDriven.IpState R MB} {h : List PollIpEv}
    (rel : IpRelAtFreshClock Rel tick s h) : IpRelAtCeiling Rel tick s h :=
  ⟨rel.1, rel.2.ceiling⟩

/-- The native header decision leaves the state unchanged and fits the IP
packet bound everywhere that the ordinary native relation is reached. -/
theorem ipNativeEvolvedRel_header_decision
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {log : List IpEvolvedEv} {hist : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s log hist) :
    ∃ o, (ipLayer R MB).header s rq = ok (o, s) ∧
      ∀ hd, o = .Now hd →
        hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen := by
  obtain ⟨o, decision⟩ := ipNativeEvolvedRel_header_totality rq rel
  refine ⟨o, layer_header_of_host decision, ?_⟩
  intro hd ready
  subst o
  obtain ⟨bound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd decision
  exact ⟨bound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩

section HeaderAtCursor

variable {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : Taken → ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 Unit → Nat → Prop} {sizedDown : Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (ToIp (Slice U8) → Prop)}

/-- The header field of the fixed-tick IP call laws, supplied by the actual
egress cursor. All wrapping and refusal outcomes preserve the relation. -/
theorem IpAdmittedClockSpec.headerAtFresh
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev)
    {tick : U64} (bounded : tick.val < U64.max)
    {s h} (rq : IpSend U32 Unit) (before : IpRelAtFreshClock Rel tick s h) :
    ∃ o prepared,
      (ipLayer R MB).header s rq = ok (o, prepared) ∧ IpRelAtFreshClock Rel tick prepared h ∧
      (ipLayer R MB).header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
        (∀ now : U64, now = tick → ∀ out : Slice U8, hd.len.val ≤ out.length →
          sized rq (out.length - hd.len.val) →
          ∃ next out', (ipLayer R MB).wrap prepared now rq out = ok (next, out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            sizedDown hd.requested (pad hd.least.val out'.val).length ∧
            IpRelAtFreshClock Rel tick next (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
        ∀ (f : SendRefusal) (selected : Bool), ∃ g, headerRefusal (ipLayer R MB) prepared hd.len selected f =
          ok g ∧ ∀ now : U64, now = tick →
            IpRelAtFreshClock Rel tick prepared (h ++ [.above (.request rq), .down (.request hd.requested),
              .unsent f, .up (.never g)])) ∧
      ∀ f, o = .Never f → ∀ now : U64, now = tick →
        IpRelAtFreshClock Rel tick prepared (h ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨⟨log, rel⟩, ready⟩ := before
  obtain ⟨o, prepared, native, kept, stable, onNow, _, onNever⟩ :=
    spec.header rq rel
  have exactState := ip_header_keeps_ip native
  subst prepared
  refine ⟨o, s, native, ⟨⟨log, kept⟩, ready⟩, stable, ?_, ?_⟩
  · intro hd nowAnswer
    obtain ⟨headerBound, leastBound, wrap, refuse⟩ := onNow hd nowAnswer
    refine ⟨headerBound, leastBound, ?_, ?_⟩
    · intro now same out fits size
      subst now
      obtain ⟨next, out', events, ran, length, suffix, frameSize, nextRel, _, _⟩ :=
        wrap tick ready.ceiling out fits size
      exact ⟨next, out', ran, length, suffix, frameSize, ⟨⟨_, nextRel⟩, ready.of_wrap bounded ran⟩⟩
    · intro f selected
      obtain ⟨answer, ran, continued⟩ := refuse f selected
      refine ⟨answer, ran, fun now _ => ?_⟩
      obtain ⟨_, continued, _, _⟩ := continued now
      exact ⟨⟨_, continued⟩, ready⟩
  · intro f neverAnswer now _
    obtain ⟨_, nextRel, _, _⟩ := onNever f neverAnswer now
    exact ⟨⟨_, nextRel⟩, ready⟩

private theorem heldThen_on_at_fresh_clock
    {s : StackDriven.IpState R MB} {l : List E} {h : List PollIpEv} {tick : U64}
    (bounded : tick.val < U64.max) (ready : IpEgressClockReadyAt tick s)
    (held : HeldThen (ipTakes R MB) r backUp Rel s l h tick) :
    HeldOn (ipTakes R MB) backUp (IpRelAtFreshClock Rel tick) s h tick := by
  refine ⟨?_, ?_⟩
  · obtain ⟨next, _, ran, reached, _⟩ := held.drop
    exact ⟨next, ran, ⟨_, reached⟩, ready.of_release bounded ran⟩
  · obtain ⟨offer, ran, onRelease⟩ := held.held
    refine ⟨offer, ran, fun received matched => ?_⟩
    obtain ⟨⟨next, _, released, reached, _⟩, refused⟩ := onRelease received matched
    refine ⟨⟨next, released, ⟨_, reached⟩, ready.of_release bounded released⟩, fun why response => ?_⟩
    obtain ⟨reply, took, next, _, ran, kept, _⟩ := refused why response
    exact ⟨reply, took, next, ran, ⟨_, kept⟩, ready.of_release bounded ran⟩

/-- The native IP state and RFC history are preserved by the fixed-tick layer
laws. Arrival readiness is supplied by the corresponding native arrival
transition, independently of the header replay. -/
theorem IpAdmittedClockSpec.lawfulAtFresh
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev)
    (tick : U64) (bounded : tick.val < U64.max)
    (arriveKeeps : ∀ {s next b answer},
      (ipTakes R MB).arrive s tick b = ok (answer, next) →
      IpEgressClockReadyAt tick s → IpEgressClockReadyAt tick next) :
    Lawful (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) bound back backUp
      (IpRelAtFreshClock Rel tick) sized sizedDown (fun now => now = tick) (fun _ _ => False) (evidenceOk ev) := by
  refine ⟨?_, ?_, ?_, spec.headerAtFresh bounded, ?_, ?_, ?_, ?_⟩
  · rintro s h now same b evidence ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨a, next, ran, matchBack, result⟩ :=
      withArrivalEvidence_apply evidence (spec.arriveAt tick b rel ready.ceiling)
    have nextReady := arriveKeeps ran ready
    refine ⟨a, next, ran, matchBack, ?_⟩
    rcases result with ⟨events, reached, _, _, held, _⟩ | ⟨done, _, events, _, reached, _⟩
    · refine Or.inl ⟨[], fun nonHeld => ⟨⟨_, by simpa using reached nonHeld⟩, nextReady⟩, fun actualHeld => ?_⟩
      have lifted := heldThen_on_at_fresh_clock bounded nextReady (held actualHeld)
      subst a
      simpa [answer] using lifted
    · exact Or.inr ⟨done, ⟨_, reached⟩, nextReady⟩
  · rintro s h now same ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨p, next, _, ran, reached, _⟩ := spec.pull tick rel
    exact ⟨p, next, ran, ⟨_, reached⟩, ready.of_pull ran⟩
  · rintro s h now same q admitted ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨answer, next, _, ran, reached, _⟩ := spec.call tick q admitted rel
    exact ⟨answer, next, ran, ⟨_, reached⟩, ready.of_transport_call bounded ran⟩
  · rintro s h now same rq ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨next, _, ran, reached, _⟩ := spec.want tick rq rel
    exact ⟨next, ran, ⟨_, reached⟩, ready.of_want ran⟩
  · rintro s h now same ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨offer, next, _, ran, reached, _, ops, _⟩ := spec.prepareAt tick rel ready.ceiling
    have nextReady := ready.of_prepare bounded ran
    refine ⟨offer, next, h, ran, .refl h, ⟨⟨_, reached⟩, nextReady⟩, ?_⟩
    intro header offered
    obtain ⟨len, size, _, emit, unsent, deferred⟩ := ops header offered
    refine ⟨len, size, ?_, ?_, ?_⟩
    · intro out outLen
      obtain ⟨s', out', _, ranEmit, len', reached', _⟩ := emit out outLen
      exact ⟨s', out', ranEmit, len', ⟨_, reached'⟩, nextReady.of_emit bounded ranEmit⟩
    · intro why
      obtain ⟨s', _, ranUnsent, reached', _⟩ := unsent why
      exact ⟨s', ranUnsent, ⟨_, reached'⟩, nextReady.of_unsent ranUnsent⟩
    · obtain ⟨s', _, ranDeferred, ⟨reached', _⟩, _⟩ := deferred
      exact ⟨s', ranDeferred, ⟨_, reached'⟩, nextReady.of_deferred ranDeferred⟩
  · rintro s h ⟨⟨log, rel⟩, ready⟩
    obtain ⟨next, ran, reached⟩ := spec.unblocked rel
    exact ⟨next, ran, ⟨log, reached⟩, ready.of_unblocked ran⟩
  · rintro s h ⟨⟨log, rel⟩, _⟩
    obtain ⟨wake, ran, _⟩ := spec.wake rel
    exact ⟨wake, ran⟩

/-- An upper-layer refusal after a fixed-tick IP arrival returns to the
same reached clock and preserves its recorded history. -/
theorem IpAdmittedClockSpec.answersAtFresh
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev)
    (tick : U64) (bounded : tick.val < U64.max)
    (arriveKeeps : ∀ {s next b answer},
      (ipTakes R MB).arrive s tick b = ok (answer, next) →
      IpEgressClockReadyAt tick s → IpEgressClockReadyAt tick next) :
    Answers (ipTakes R MB) backUp (IpRelAtFreshClock Rel tick) (fun now => now = tick) (evidenceOk ev) := by
  refine ⟨?_, ?_⟩
  · rintro s h next now same below up why evidence ⟨⟨log, rel⟩, ready⟩ arrival backProof
    subst now
    obtain ⟨answer, reached, run, _, result⟩ :=
      withArrivalEvidence_apply evidence (spec.arriveAt tick below rel ready.ceiling)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrival.symm.trans run)
    rcases result with ⟨events, _, _, _, _, refused⟩ | ⟨done, _⟩
    · obtain ⟨after, _, ran, continued, _⟩ := refused up rfl why backProof
      refine ⟨after, ran, ⟨_, by simpa [answer] using continued⟩, ?_⟩
      exact (arriveKeeps run ready).of_refused bounded ran
    · cases done
  · intro s h next now same up why reached ran backProof
    have expected := IpLayerSend.pull_spec (ipMem R MB) s now
    cases (Library.ok_pair_inj (expected.symm.trans ran)).1

end HeaderAtCursor

#print axioms IpRelAtFreshClock.to_ceiling
#print axioms ipNativeEvolvedRel_header_decision
#print axioms IpAdmittedClockSpec.headerAtFresh
#print axioms IpAdmittedClockSpec.lawfulAtFresh
#print axioms IpAdmittedClockSpec.answersAtFresh

end StackGlue.Poll
