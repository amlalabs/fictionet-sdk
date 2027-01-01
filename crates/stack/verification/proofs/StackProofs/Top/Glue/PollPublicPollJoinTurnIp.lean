import StackProofs.Top.Glue.PollPublicPollJoinRxIp

/-! # IP in a transport turn, from the state where the turn began

IP's calls at the clock of the poll, with the log and history it had when the turn began
kept in front, and its IPv6 route cache of that clock before and after each call. So the
header a transport asks for is the one the RFC's rules give. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)
open fictionet_interface_datagrams (IpSend SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState im → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 fictionet_interface_datagrams.Leading → Nat → Prop} {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}

/-- IP went on from `l₀` and `h₀` by calls at `T`, with its clock and its route cache at the poll's clock. -/
abbrev IpTurnSince (r : Rfc E B U W D) (Rel : StackDriven.IpState im → List E → List PollIpEv → Prop) (l₀ : List E)
    (h₀ : List PollIpEv) (T : U64) (s : StackDriven.IpState im) (h : List PollIpEv) : Prop :=
  LayerTimed Rel r T l₀ h₀ s h ∧ IpEgressClockReadyAt T s

variable {l₀ : List E} {h₀ : List PollIpEv}

/-- The header field of the fixed-tick IP call laws, supplied by the actual
egress cursor. All wrapping and refusal outcomes preserve the relation. -/
theorem IpAdmittedClockSpec.header_turn
    (spec : IpAdmittedClockSpec im r rd bound back backUp Rel sized sizedDown al ev)
    {tick : U64} (bounded : tick.val < U64.max)
    {s h} (rq : IpSend U32 fictionet_interface_datagrams.Leading) (before : IpTurnSince r Rel l₀ h₀ tick s h) :
    ∃ o prepared,
      (ipLayer im).header s rq = ok (o, prepared) ∧ IpTurnSince r Rel l₀ h₀ tick prepared h ∧
      (ipLayer im).header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
        (∀ now : U64, now = tick → ∀ out : Slice U8, hd.len.val ≤ out.length →
          sized rq (out.length - hd.len.val) →
          ∃ next out', (ipLayer im).wrap prepared now rq out = ok (next, out') ∧
            out'.length = out.length ∧
            out'.val.drop (hd.len.val + rq.options.len.val) = out.val.drop (hd.len.val + rq.options.len.val) ∧
            sizedDown hd.requested (pad hd.least.val out'.val).length ∧
            IpTurnSince r Rel l₀ h₀ tick next (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
        ∀ (f : SendRefusal) (selected : Bool), ∃ g, headerRefusal (ipLayer im) prepared hd.len selected f =
          ok g ∧ ∀ now : U64, now = tick →
            IpTurnSince r Rel l₀ h₀ tick prepared (h ++ [.above (.request rq), .down (.request hd.requested),
              .unsent f, .up (.never g)])) ∧
      ∀ f, o = .Never f → ∀ now : U64, now = tick →
        IpTurnSince r Rel l₀ h₀ tick prepared (h ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨⟨log, rel, st⟩, ready⟩ := before
  obtain ⟨o, prepared, native, kept, stable, onNow, _, onNever⟩ :=
    spec.header rq rel
  have exactState := ip_header_keeps_ip native
  subst prepared
  refine ⟨o, s, native, ⟨⟨log, kept, st⟩, ready⟩, stable, ?_, ?_⟩
  · intro hd nowAnswer
    obtain ⟨headerBound, leastBound, wrap, refuse⟩ := onNow hd nowAnswer
    refine ⟨headerBound, leastBound, ?_, ?_⟩
    · intro now same out fits size
      subst now
      obtain ⟨next, out', events, ran, length, behind, frameSize, nextRel, at', on⟩ :=
        wrap tick ready.ceiling out fits size
      exact ⟨next, out', ran, length, behind, frameSize, ⟨.grow st nextRel at' on, ready.of_wrap bounded ran⟩⟩
    · intro f selected
      obtain ⟨answer, ran, continued⟩ := refuse f selected
      refine ⟨answer, ran, fun now same => ?_⟩
      subst same
      obtain ⟨_, continued, at', on⟩ := continued now
      exact ⟨.grow st continued at' on, ready⟩
  · intro f neverAnswer now same
    subst same
    obtain ⟨_, nextRel, at', on⟩ := onNever f neverAnswer now
    exact ⟨.grow st nextRel at' on, ready⟩

private theorem heldThen_turn
    {s : StackDriven.IpState im} {l : List E} {h : List PollIpEv} {tick : U64}
    (bounded : tick.val < U64.max) (ready : IpEgressClockReadyAt tick s)
    (st : Stamped r l₀ tick (l₀ ++ l))
    (held : HeldThen (ipTakes im) r backUp Rel s (l₀ ++ l) (h₀ ++ h) tick) :
    HeldOn (ipTakes im) backUp (IpTurnSince r Rel l₀ h₀ tick) s h tick := by
  refine ⟨?_, ?_⟩
  · obtain ⟨next, _, ran, reached, at', on⟩ := held.drop
    exact ⟨next, ran, .grow st reached at' on, ready.of_release bounded ran⟩
  · obtain ⟨item, ran, onRelease⟩ := held.held
    refine ⟨item, ran, fun received matched => ?_⟩
    obtain ⟨⟨next, _, released, reached, at', on⟩, refused⟩ := onRelease received matched
    refine ⟨⟨next, released, .grow st reached at' on, ready.of_release bounded released⟩, fun why response => ?_⟩
    obtain ⟨reply, took, next, _, ran, kept, at'', on'⟩ := refused why response
    exact ⟨reply, took, next, ran, .grow st kept at'' on', ready.of_release bounded ran⟩

/-- The native IP state and RFC history are preserved by the fixed-tick layer
laws. Arrival readiness is supplied by the corresponding native arrival
transition, independently of the header replay. -/
theorem IpAdmittedClockSpec.lawful_turn
    (spec : IpAdmittedClockSpec im r rd bound back backUp Rel sized sizedDown al ev)
    (tick : U64) (bounded : tick.val < U64.max) :
    Lawful (ipTakes im) (StackIpLessons.ipApi (ipMem im)) bound back backUp
      (IpTurnSince r Rel l₀ h₀ tick) sized sizedDown (fun now => now = tick) (fun _ _ => False) (evidenceOk ev)
      (fills := some fun rq => rq.options.len.val) := by
  refine ⟨?_, ?_, ?_, spec.header_turn bounded, ?_, ?_, ?_, ?_⟩
  · rintro s h now same b evidence ⟨⟨log, rel, st⟩, ready⟩
    subst now
    obtain ⟨a, next, ran, matchBack, result⟩ :=
      withArrivalEvidence_apply evidence (spec.arriveAt tick b rel ready.ceiling)
    have nextReady := ready.of_arrive bounded ran
    refine ⟨a, next, ran, matchBack, ?_⟩
    rcases result with ⟨events, reached, at', on, held, _⟩ | ⟨done, _, events, _, reached, at', on⟩
    · refine Or.inl ⟨[], fun nonHeld => ⟨by rw [List.map_nil, List.append_nil]; exact .grow st (reached nonHeld) at' on, nextReady⟩, fun actualHeld => ?_⟩
      have lifted := heldThen_turn (l := log ++ events) (h := h ++ [.below b]) bounded nextReady
        (by simpa only [List.append_assoc] using st.grow at' on)
        (by simpa only [List.append_assoc] using held actualHeld)
      subst a
      simpa [answer] using lifted
    · exact Or.inr ⟨done, .grow st reached at' on, nextReady⟩
  · rintro s h now same ⟨⟨log, rel, st⟩, ready⟩
    subst now
    obtain ⟨p, next, _, ran, reached, at', on, _⟩ := spec.pull tick rel
    exact ⟨p, next, ran, .grow st reached at' on, ready.of_pull ran⟩
  · rintro s h now same q admitted ⟨⟨log, rel, st⟩, ready⟩
    subst now
    obtain ⟨answer, next, _, ran, reached, at', on⟩ := spec.call tick q admitted rel
    exact ⟨answer, next, ran, .grow st reached at' on, ready.of_transport_call bounded ran⟩
  · rintro s h now same rq ⟨⟨log, rel, st⟩, ready⟩
    subst now
    obtain ⟨next, _, ran, reached, at', on⟩ := spec.want tick rq rel
    exact ⟨next, ran, .silent st reached at' on, ready.of_want ran⟩
  · rintro s h now same ⟨⟨log, rel, st⟩, ready⟩
    subst now
    obtain ⟨item, next, es, ran, reached, at', ops, none_⟩ := spec.prepareAt tick rel ready.ceiling
    have nextReady := ready.of_prepare bounded ran
    have st' : Stamped r l₀ tick (l₀ ++ (log ++ es)) := by
      rw [← List.append_assoc]
      exact st.prepared at' (fun header is => (ops header is).2.2.1) fun is => (none_ is).1
    refine ⟨item, next, h, ran, .refl h,
      ⟨⟨log ++ es, by simpa only [List.append_assoc] using reached, st'⟩, nextReady⟩, ?_⟩
    intro header given
    obtain ⟨len, size, _, emit, unsent, deferred⟩ := ops header given
    refine ⟨len, size, ?_, ?_, ?_⟩
    · intro out outLen
      obtain ⟨s', out', _, ranEmit, len', reached', at'', on'⟩ := emit out outLen
      exact ⟨s', out', ranEmit, len', .grow st' (by simpa only [List.append_assoc] using reached')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        nextReady.of_emit bounded ranEmit⟩
    · intro why
      obtain ⟨s', _, ranUnsent, reached', at'', on'⟩ := unsent why
      exact ⟨s', ranUnsent, .grow st' (by simpa only [List.append_assoc] using reached')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        nextReady.of_unsent ranUnsent⟩
    · obtain ⟨s', _, ranDeferred, ⟨reached', _⟩, at'', on'⟩ := deferred
      exact ⟨s', ranDeferred, .grow st' (by simpa only [List.append_assoc] using reached')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        nextReady.of_deferred ranDeferred⟩
  · rintro s h ⟨⟨log, rel, st⟩, ready⟩
    obtain ⟨next, ran, reached⟩ := spec.unblocked rel
    exact ⟨next, ran, ⟨log, reached, st⟩, ready.of_unblocked ran⟩
  · rintro s h ⟨⟨log, rel, _⟩, _⟩
    obtain ⟨wake, ran, _⟩ := spec.wake rel
    exact ⟨wake, ran⟩

/-- An upper-layer refusal after a fixed-tick IP arrival returns to the
same reached clock and preserves its recorded history. -/
theorem IpAdmittedClockSpec.answers_turn
    (spec : IpAdmittedClockSpec im r rd bound back backUp Rel sized sizedDown al ev)
    (tick : U64) (bounded : tick.val < U64.max) :
    Answers (ipTakes im) backUp (IpTurnSince r Rel l₀ h₀ tick) (fun now => now = tick) (evidenceOk ev) := by
  refine ⟨?_, ?_⟩
  · rintro s h next now same below up why evidence ⟨⟨log, rel, st⟩, ready⟩ arrival backProof
    subst now
    obtain ⟨answer, reached, run, _, result⟩ :=
      withArrivalEvidence_apply evidence (spec.arriveAt tick below rel ready.ceiling)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrival.symm.trans run)
    rcases result with ⟨events, _, at', on, _, refused⟩ | ⟨done, _⟩
    · obtain ⟨after, _, ran, continued, at'', on'⟩ := refused up rfl why backProof
      have st' : Stamped r l₀ tick (l₀ ++ (log ++ events)) := by
        simpa only [List.append_assoc] using st.grow at' on
      refine ⟨after, ran, .grow st' (by simpa [answer, List.append_assoc] using continued)
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'), ?_⟩
      exact (ready.of_arrive bounded run).of_refused bounded ran
    · cases done
  · intro s h next now same up why reached ran backProof
    have expected := IpLayerSend.pull_spec (ipMem im) s now
    cases (Library.ok_pair_inj (expected.symm.trans ran)).1

#print axioms IpAdmittedClockSpec.lawful_turn
#print axioms IpAdmittedClockSpec.answers_turn

end StackGlue.Poll
