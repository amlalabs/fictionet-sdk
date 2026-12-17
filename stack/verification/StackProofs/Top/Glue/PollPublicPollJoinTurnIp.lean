import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.PollCursorFreshBundle

/-! # IP in a transport turn, from the state where the turn began

IP's calls at the clock of the poll, with the log and history it had when the turn began
kept in front, and its IPv6 route cache of that clock before and after each call. So the
header a transport asks for is the one the RFC's rules give. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)
open fictionet_interface_datagrams (IpSend SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 Unit → Nat → Prop} {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}

/-- IP went on from `l₀` and `h₀`, with its clock and its route cache at the poll's clock. -/
abbrev IpTurnSince (Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop) (l₀ : List E)
    (h₀ : List PollIpEv) (T : U64) (s : StackDriven.IpState R MB) (h : List PollIpEv) : Prop :=
  LayerSince Rel l₀ h₀ s h ∧ IpEgressClockReadyAt T s

variable {l₀ : List E} {h₀ : List PollIpEv}

/-- The header field of the fixed-tick IP call laws, supplied by the actual
egress cursor. All wrapping and refusal outcomes preserve the relation. -/
theorem IpAdmittedClockSpec.header_turn
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)))
    {tick : U64} (bounded : tick.val < U64.max)
    {s h} (rq : IpSend U32 Unit) (before : IpTurnSince Rel l₀ h₀ tick s h) :
    ∃ o prepared,
      (ipLayer R MB).header s rq = ok (o, prepared) ∧ IpTurnSince Rel l₀ h₀ tick prepared h ∧
      (ipLayer R MB).header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
        (∀ now : U64, now = tick → ∀ out : Slice U8, hd.len.val ≤ out.length →
          sized rq (out.length - hd.len.val) →
          ∃ next out', (ipLayer R MB).wrap prepared now rq out = ok (next, out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            sizedDown hd.requested (pad hd.least.val out'.val).length ∧
            IpTurnSince Rel l₀ h₀ tick next (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
        ∀ (f : SendRefusal) (selected : Bool), ∃ g, headerRefusal (ipLayer R MB) prepared hd.len selected f =
          ok g ∧ ∀ now : U64, now = tick →
            IpTurnSince Rel l₀ h₀ tick prepared (h ++ [.above (.request rq), .down (.request hd.requested),
              .unsent f, .up (.never g)])) ∧
      ∀ f, o = .Never f → ∀ now : U64, now = tick →
        IpTurnSince Rel l₀ h₀ tick prepared (h ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨⟨log, rel⟩, ready⟩ := before
  obtain ⟨o, prepared, native, kept, stable, onNow, _, onNever⟩ :=
    spec.header rq rel ready.last6Fresh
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
      exact ⟨next, out', ran, length, suffix, frameSize, ⟨.grown nextRel, ready.of_wrap bounded ran⟩⟩
    · intro f selected
      obtain ⟨answer, ran, continued⟩ := refuse f selected
      refine ⟨answer, ran, fun now _ => ?_⟩
      obtain ⟨_, continued, _, _⟩ := continued now
      exact ⟨.grown continued, ready⟩
  · intro f neverAnswer now _
    obtain ⟨_, nextRel, _, _⟩ := onNever f neverAnswer now
    exact ⟨.grown nextRel, ready⟩

private theorem heldThen_turn
    {s : StackDriven.IpState R MB} {l : List E} {h : List PollIpEv} {tick : U64}
    (bounded : tick.val < U64.max) (ready : IpEgressClockReadyAt tick s)
    (held : HeldThen (ipTakes R MB) r backUp Rel s (l₀ ++ l) (h₀ ++ h) tick) :
    HeldOn (ipTakes R MB) backUp (IpTurnSince Rel l₀ h₀ tick) s h tick := by
  refine ⟨?_, ?_⟩
  · obtain ⟨next, _, ran, reached, _⟩ := held.drop
    exact ⟨next, ran, .grown reached, ready.of_release bounded ran⟩
  · obtain ⟨item, ran, onRelease⟩ := held.held
    refine ⟨item, ran, fun received matched => ?_⟩
    obtain ⟨⟨next, _, released, reached, _⟩, refused⟩ := onRelease received matched
    refine ⟨⟨next, released, .grown reached, ready.of_release bounded released⟩, fun why response => ?_⟩
    obtain ⟨reply, took, next, _, ran, kept, _⟩ := refused why response
    exact ⟨reply, took, next, ran, .grown kept, ready.of_release bounded ran⟩

/-- The native IP state and RFC history are preserved by the fixed-tick layer
laws. Arrival readiness is supplied by the corresponding native arrival
transition, independently of the header replay. -/
theorem IpAdmittedClockSpec.lawful_turn
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)))
    (tick : U64) (bounded : tick.val < U64.max) :
    Lawful (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) bound back backUp
      (IpTurnSince Rel l₀ h₀ tick) sized sizedDown (fun now => now = tick) (fun _ _ => False) (evidenceOk ev) := by
  refine ⟨?_, ?_, ?_, spec.header_turn bounded, ?_, ?_, ?_, ?_⟩
  · rintro s h now same b evidence ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨a, next, ran, matchBack, result⟩ :=
      withArrivalEvidence_apply evidence (spec.arriveAt tick b rel ready.ceiling)
    have nextReady := ready.of_arrive bounded ran
    refine ⟨a, next, ran, matchBack, ?_⟩
    rcases result with ⟨events, reached, _, _, held, _⟩ | ⟨done, _, events, _, reached, _⟩
    · refine Or.inl ⟨[], fun nonHeld => ⟨by rw [List.map_nil, List.append_nil]; exact .grown (reached nonHeld), nextReady⟩, fun actualHeld => ?_⟩
      have lifted := heldThen_turn (l := log ++ events) (h := h ++ [.below b]) bounded nextReady
        (by simpa only [List.append_assoc] using held actualHeld)
      subst a
      simpa [answer] using lifted
    · exact Or.inr ⟨done, .grown reached, nextReady⟩
  · rintro s h now same ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨p, next, _, ran, reached, _⟩ := spec.pull tick rel
    exact ⟨p, next, ran, .grown reached, ready.of_pull ran⟩
  · rintro s h now same q admitted ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨answer, next, _, ran, reached, _⟩ := spec.call tick q admitted rel
    exact ⟨answer, next, ran, .grown reached, ready.of_transport_call bounded ran⟩
  · rintro s h now same rq ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨next, _, ran, reached, _⟩ := spec.want tick rq rel
    exact ⟨next, ran, .silent reached, ready.of_want ran⟩
  · rintro s h now same ⟨⟨log, rel⟩, ready⟩
    subst now
    obtain ⟨item, next, es, ran, reached, _, ops, _⟩ := spec.prepareAt tick rel ready.ceiling
    have nextReady := ready.of_prepare bounded ran
    refine ⟨item, next, h, ran, .refl h, ⟨.silent reached, nextReady⟩, ?_⟩
    intro header given
    obtain ⟨len, size, _, emit, unsent, deferred⟩ := ops header given
    refine ⟨len, size, ?_, ?_, ?_⟩
    · intro out outLen
      obtain ⟨s', out', _, ranEmit, len', reached', _⟩ := emit out outLen
      exact ⟨s', out', ranEmit, len', .grown (l := log ++ es) (by simpa only [List.append_assoc] using reached'), nextReady.of_emit bounded ranEmit⟩
    · intro why
      obtain ⟨s', _, ranUnsent, reached', _⟩ := unsent why
      exact ⟨s', ranUnsent, .grown (l := log ++ es) (by simpa only [List.append_assoc] using reached'), nextReady.of_unsent ranUnsent⟩
    · obtain ⟨s', _, ranDeferred, ⟨reached', _⟩, _⟩ := deferred
      exact ⟨s', ranDeferred, .grown (l := log ++ es) (by simpa only [List.append_assoc] using reached'), nextReady.of_deferred ranDeferred⟩
  · rintro s h ⟨⟨log, rel⟩, ready⟩
    obtain ⟨next, ran, reached⟩ := spec.unblocked rel
    exact ⟨next, ran, ⟨log, reached⟩, ready.of_unblocked ran⟩
  · rintro s h ⟨⟨log, rel⟩, _⟩
    obtain ⟨wake, ran, _⟩ := spec.wake rel
    exact ⟨wake, ran⟩

/-- An upper-layer refusal after a fixed-tick IP arrival returns to the
same reached clock and preserves its recorded history. -/
theorem IpAdmittedClockSpec.answers_turn
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)))
    (tick : U64) (bounded : tick.val < U64.max) :
    Answers (ipTakes R MB) backUp (IpTurnSince Rel l₀ h₀ tick) (fun now => now = tick) (evidenceOk ev) := by
  refine ⟨?_, ?_⟩
  · rintro s h next now same below up why evidence ⟨⟨log, rel⟩, ready⟩ arrival backProof
    subst now
    obtain ⟨answer, reached, run, _, result⟩ :=
      withArrivalEvidence_apply evidence (spec.arriveAt tick below rel ready.ceiling)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrival.symm.trans run)
    rcases result with ⟨events, _, _, _, _, refused⟩ | ⟨done, _⟩
    · obtain ⟨after, _, ran, continued, _⟩ := refused up rfl why backProof
      refine ⟨after, ran, ⟨log ++ events ++ _, by simpa [answer, List.append_assoc] using continued⟩, ?_⟩
      exact (ready.of_arrive bounded run).of_refused bounded ran
    · cases done
  · intro s h next now same up why reached ran backProof
    have expected := IpLayerSend.pull_spec (ipMem R MB) s now
    cases (Library.ok_pair_inj (expected.symm.trans ran)).1

#print axioms IpAdmittedClockSpec.lawful_turn
#print axioms IpAdmittedClockSpec.answers_turn

end StackGlue.Poll
