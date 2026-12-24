import StackProofs.Top.Control.Arrive4
import StackProofs.Top.Control.Stray4

/-! # ICMPv4 messages with no answer: steps that hold, and records refused

A message of a type the host does not know is let go (RFC 1122 3.2.2), whole and come in two
fragments, and so is a Redirect whose checksum is wrong. A record in which the event also made a
message to a router the host does not know is refused. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open AuditR3Witnesses
open IpLayerHost IpLayerTop IpLayerTop.FinishWitness StackAccept

set_option autoImplicit false

namespace StackGlue.Poll.Unanswered4Witness

private def cfg : HostConfig := start.hostConfig settings

/-- A message of type 40, sixteen octets, its checksum right. -/
private def message : List UInt8 := withChecksum [40, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8] 2

private theorem unknown {p : List UInt8} (type_ : byteAt (payload4 p) 0 = 40) :
    ¬ IcmpAccepted4 cfg p .unicast ipChoices.timestampOption := by
  rintro ⟨-, -, valid⟩
  obtain ⟨-, -, kind⟩ := valid none
  have is_ : byteAt (control4 p none).bytes 0 = 40 := type_
  change (icmpError4 (byteAt (control4 p none).bytes 0) = true ∧ _) ∨ _ at kind
  simp only [is_] at kind
  rcases kind with ⟨h, -⟩ | h | h | ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> revert h <;> decide

/-! ## Whole -/

private def letGo : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, 60, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ message

private def silence : IpNativeRoutedEv := .evolved (.normal (.icmp4 10 letGo .unicast .none .discard []))

private theorem silence_step : IpNativeRoutedStep settings (hostWith start.q) silence (hostWith start.q) := by
  have accepted : Accepted4 cfg letGo .unicast ipChoices.timestampOption := by
    unfold Accepted4 WellFormed4 Host.Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
    decide +kernel
  have no : ¬ IcmpAccepted4 cfg letGo .unicast ipChoices.timestampOption := unknown (by decide +kernel)
  have other : icmpType (payload4 letGo) ≠ 3 := by decide +kernel
  refine ⟨IpEvolvedStep.normal (by not_sets_host) _ (by simp [Whole.Ev.Reconfig])
    ⟨by decide +kernel, ⟨accepted, by unfold SourceRouteAllowed4; decide +kernel⟩, fun some_ => no some_.1,
      start.q.paths, [], ⟨fun yes => absurd yes no, fun _ => ⟨rfl, rfl, rfl⟩⟩, .nil, ?_⟩, IpEvolvedEv.noEnd4 rfl⟩
  simp [hostWith, start, initState, Pmtu4Cache.observeIcmp, other]

theorem icmp4_unanswered_holds : IpNativeRoutedStep settings (hostWith start.q) silence (hostWith start.q) ∧
    Explained settings [] (hostWith start.q) silence ∧
    RoutedOwn settings (hostWith start.q) (hostWith start.q) silence ∧ Arrived settings (hostWith start.q) silence :=
  ⟨silence_step, arrivalRule4_explained [] silence_step (arrivalRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil⟩

theorem icmp4_unanswered_hides_no_message :
    ¬ RoutedOwn settings (hostWith start.q) (hostWith { start.q with owed := [stray] }) silence :=
  stray_refused (fun no => nomatch no) rfl rfl rfl rfl

/-! ## In two fragments -/

private def front : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 61, 0x20, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ message.take 8
private def back : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 61, 0x00, 1, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ message.drop 8

private def come : Reassembly where
  first := 0
  deadline := 60000
  fragments := [piece4 front, piece4 back]
  last := some 16
  zero := some (zero4of cfg front .unicast)
  abandoned := false

private def both : Whole.State := { start.q with reasm := [(Host.key4 front, come)], held := some (Host.key4 front) }

private def joined : List UInt8 := reassembledEcn4 (header4 front) 16 0 ++ message

private def joinedSilence : IpNativeRoutedEv :=
  .evolved (.normal (.completeReasmIcmp4 10 (Host.key4 front) joined .unicast .none .discard []))

private theorem joined_step : IpNativeRoutedStep settings (hostWith both) joinedSilence (hostWith start.q) := by
  have accepted : Accepted4 cfg joined .unicast ipChoices.timestampOption := by
    unfold Accepted4 WellFormed4 Host.Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
    decide +kernel
  have no : ¬ IcmpAccepted4 cfg joined .unicast ipChoices.timestampOption := unknown (by decide +kernel)
  have other : icmpType (payload4 joined) ≠ 3 := by decide +kernel
  refine ⟨IpEvolvedStep.normal (by not_sets_host) _ (by simp [Whole.Ev.Reconfig])
    ⟨come, 16, zero4of cfg front .unicast, message, 0, List.mem_singleton_self _, ⟨_, _, _, _, rfl⟩,
      ⟨rfl, complete_two_8 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), rfl⟩,
      ?_, ?_, ?_, rfl, rfl, by decide +kernel, accepted, fun some_ => no some_.1,
      start.q.paths, [], ⟨fun yes => absurd yes no, fun _ => ⟨rfl, rfl, rfl⟩⟩, .nil, ?_⟩, IpEvolvedEv.noEnd4 rfl⟩
  · show _ + 16 ≤ limit4 _
    unfold limit4; decide +kernel
  · exact reassembles_two_8 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · unfold ReassemblyEcn EcnReassembly; decide +kernel
  · simp [hostWith, both, start, initState, Pmtu4Cache.observeIcmp, other]

theorem completeReasmIcmp4_unanswered_holds :
    IpNativeRoutedStep settings (hostWith both) joinedSilence (hostWith start.q) ∧
    Explained settings [] (hostWith both) joinedSilence ∧
    RoutedOwn settings (hostWith both) (hostWith start.q) joinedSilence ∧
    Arrived settings (hostWith both) joinedSilence :=
  ⟨joined_step, arrivalRule4_explained [] joined_step (arrivalRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil⟩

theorem completeReasmIcmp4_unanswered_hides_no_message :
    ¬ RoutedOwn settings (hostWith both) (hostWith { start.q with owed := [stray] }) joinedSilence :=
  stray_refused (fun no => nomatch no) rfl rfl rfl rfl

/-! ## A Redirect -/

/-- A Redirect of 192.0.2.1 for 198.51.100.1 to 192.0.2.9, its checksum wrong. -/
private def redirect : List UInt8 :=
  withChecksum [0x45, 0, 0, 56, 0, 62, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [5, 1, 0, 0, 192, 0, 2, 9, 0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 1,
      0, 7, 0, 9, 0, 8, 0, 0]

private def redirected : IpNativeRoutedEv := .routedRedirect4 10 none redirect .unicast .discard none

private theorem redirected_step : IpNativeRoutedStep settings (hostWith start.q) redirected (hostWith start.q) := by
  have config : hostConfigTaking (hostConfigWithStatic cfg none none) {} = cfg := by
    rw [hostConfigTaking_none]; rfl
  have accepted : Accepted4 cfg redirect .unicast ipChoices.timestampOption := by
    unfold Accepted4 WellFormed4 Host.Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
    decide +kernel
  have no : ¬ IcmpAccepted4 cfg redirect .unicast ipChoices.timestampOption := by
    rintro ⟨-, -, valid⟩
    have sum := (valid none).1
    revert sum
    unfold ValidChecksum ChecksumVerifies
    decide +kernel
  refine ⟨by decide +kernel, config.symm ▸ accepted, by unfold SourceRouteAllowed4; decide +kernel,
    fun some_ => no (config ▸ some_.1), (fun _ is_ => nomatch is_), start.q.paths, [], ⟨⟨.inl rfl, 10#u64, rfl, ?_, ?_, ?_⟩, ?_⟩,
    .nil, fun e inside _ => inside, rfl⟩
  · decide +kernel
  · unfold IpEvolvedState.takenQuote4
    dsimp only
    split <;> rfl
  · rfl
  · have same : redirectHost (hostConfigWithStatic cfg none none) {} = cfg := by
      unfold redirectHost
      simp only [hostConfigTaking_none]
      rfl
    show Answer4 (redirectHost (hostConfigWithStatic cfg none none) {}) _ _ _ _ _ _ _ _
    rw [same]
    exact ⟨fun yes => absurd yes no, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem redirect4_holds : IpNativeRoutedStep settings (hostWith start.q) redirected (hostWith start.q) ∧
    Explained settings [] (hostWith start.q) redirected ∧
    RoutedOwn settings (hostWith start.q) (hostWith start.q) redirected ∧
    Arrived settings (hostWith start.q) redirected :=
  ⟨redirected_step, (redirect4_explained [] redirected_step).1, (redirect4_explained [] redirected_step).2.1,
    (redirect4_explained [] redirected_step).2.2.1⟩

/-- The rules themselves refuse the record here: the text asks nothing of a Redirect. -/
theorem redirect4_hides_no_message : ¬ IpNativeRoutedStep settings (hostWith start.q) redirected
    (hostWith { start.q with owed := [stray] }) :=
  fun step => nomatch (redirect4_explained [] step).2.2.2 [stray] rfl

#print axioms icmp4_unanswered_holds
#print axioms icmp4_unanswered_hides_no_message
#print axioms completeReasmIcmp4_unanswered_holds
#print axioms completeReasmIcmp4_unanswered_hides_no_message
#print axioms redirect4_holds
#print axioms redirect4_hides_no_message

end StackGlue.Poll.Unanswered4Witness
