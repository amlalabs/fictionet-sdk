import IpLayer.Top.Form.Stays
import StackProofs.Top.Control.Arrive4
import StackProofs.Top.Control.Stray4

/-! # Fragments and reassemblies that make no message: steps that hold, and records refused

For each kind the rules take one step of a real host and it is explained; and a record in which the
same event also made a message to a router the host does not know is refused. The datagrams are those
of the IP layer's own witnesses. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open AuditR3Witnesses ClassWitnesses
open IpLayerHost IpLayerTop IpLayerTop.FinishWitness StackAccept

set_option autoImplicit false

namespace StackGlue.Poll.Fragment4Witness

private def cfg : HostConfig := start.hostConfig settings

private theorem normal {q q' : Whole.State} {ev : Whole.Ev} (reconfig : ¬ ev.Reconfig) (kind : ¬ ev.SetsHost)
    (noEnd : endsReasm4 ev = false)
    (step : Whole.Step ((hostWith q).hostConfig settings) ipChoices q ev q')
    (silent : ev.readsIds4 = false := by reads_no_ids4)
    (stays : (hostWith q).after ev q' = hostWith q' := by rfl) :
    IpNativeRoutedStep settings (hostWith q) (.evolved (.normal ev)) (hostWith q') :=
  ⟨IpEvolvedStep.normal_stays kind _ reconfig step silent stays, IpEvolvedEv.noEnd4 noEnd⟩

/-! ## A fragment the host keeps -/

/-- The first fragment of a datagram, in the first step of a real run. -/
theorem frag4_holds : ∃ st, IpNativeRoutedRuns settings addresses [] [] noAddress6 [] st ∧
    IpNativeRoutedStep settings st arrival half ∧
    Explained settings [] st arrival ∧ RoutedOwn settings st half arrival ∧ Arrived settings st arrival := by
  have run := half_reached
  generalize log : [arrival] = l at run
  cases run with
  | nil => cases log
  | snoc before step =>
    obtain ⟨rfl, same⟩ := List.append_inj' (s₁ := []) log rfl
    cases same
    exact ⟨_, before, step, (answerRule4_explained [] step (answerRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil).text⟩

theorem frag4_hides_no_message :
    ¬ RoutedOwn settings start (hostWith { half.q with owed := [stray] }) arrival :=
  stray_refused (q := start.q) (fun no => nomatch no) rfl rfl rfl rfl

/-! ## A fragment that finds the table full

The first fragment of another datagram takes the only place, and nothing is sent about the datagram that had it. -/

/-- One place, taken by the datagram of `frag4a`. -/
private def full : Whole.State := { half.q with slots := 1 }

private def newcomer : IpNativeRoutedEv := .evolved (.normal (.frag4 5 icmp4Frag0 .unicast))

/-- The reassembly the fragment opens at 5. -/
private def opened : Reassembly where
  first := 5
  deadline := 60005
  fragments := [piece4 icmp4Frag0]
  last := none
  zero := zeroIf4 cfg icmp4Frag0 .unicast (piece4 icmp4Frag0)
  abandoned := false

private def replaced : Whole.State := { full with reasm := [(Host.key4 icmp4Frag0, opened)] }

private theorem newcomer_step : IpNativeRoutedStep settings (hostWith full) newcomer (hostWith replaced) := by
  have more : (piece4 icmp4Frag0).more = true := by decide +kernel
  refine normal (by simp [Whole.Ev.Reconfig]) (by not_sets_host) rfl
    ⟨rfl, ?_, ⟨?_, by unfold SourceRouteAllowed4; decide +kernel⟩, ?_, ?_, ?_, opened,
      .inl ⟨fun r there => ?_, fun _ e there => ?_, ?_⟩, .inl ⟨not_finished_of_last_none opened rfl, ?_⟩⟩
  · unfold WellFormed4 ChecksumVerifies; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4; decide +kernel
  · unfold Addressed4; decide +kernel
  · unfold Host.Whole4; decide +kernel
  · unfold Aligned; decide +kernel
  · exact key4_frag4a_ne_icmp (congrArg Prod.fst (List.mem_singleton.mp there)).symm
  · cases List.mem_singleton.mp there; decide
  · rw [more]; rfl
  · simp [replaced, full, half, start, initState, State.keep, key4_frag4a_ne_icmp]

/-- Whatever state the rules step to with this event, the step is accounted for. -/
private theorem newcomer_accounted {after : IpEvolvedState}
    (step : IpNativeRoutedStep settings (hostWith full) newcomer after) :
    Accounted settings [] (hostWith full) newcomer after :=
  answerRule4_explained [] step (answerRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil

theorem fullTable4_holds : IpNativeRoutedStep settings (hostWith full) newcomer (hostWith replaced) ∧
    Explained settings [] (hostWith full) newcomer ∧ RoutedOwn settings (hostWith full) (hostWith replaced) newcomer ∧
    Arrived settings (hostWith full) newcomer :=
  ⟨newcomer_step, (newcomer_accounted newcomer_step).text⟩

/-- The rules leave no other table: not the one there was, and none with both datagrams. -/
theorem fullTable4_gives_way {after : IpEvolvedState}
    (step : IpNativeRoutedStep settings (hostWith full) newcomer after) :
    ∃ r, after.q.reasm = [(Host.key4 icmp4Frag0, r)] := by
  obtain ⟨⟨⟨_, _, ⟨⟨_, step, rfl⟩, -⟩, rfl⟩, -⟩, -⟩ := step
  obtain ⟨_, _, _, _, _, _, r, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (hostStep_iff id).1 step <;>
    exact ⟨r, by simp [hostWith, full, half, State.keep, key4_frag4a_ne_icmp]⟩

theorem fullTable4_hides_no_message :
    ¬ RoutedOwn settings (hostWith full) (hostWith { replaced with owed := [stray] }) newcomer ∧
    ¬ IpNativeRoutedStep settings (hostWith full) newcomer (hostWith { replaced with owed := [stray] }) :=
  have wrong : ¬ RoutedOwn settings (hostWith full) (hostWith { replaced with owed := [stray] }) newcomer :=
    stray_refused (fun no => nomatch no) rfl rfl rfl rfl
  ⟨wrong, fun step => wrong (newcomer_accounted step).2.1⟩

/-! ## A reassembly the host drops -/

/-- An Echo Request in two fragments, both come, and no place for its answer. -/
private def noRoom : Whole.State :=
  { start.q with reasm := [(Host.key4 icmp4Frag0, rIcmp4ab)], owed := [dummyFrame], ring := 1 }

private def dropped : IpNativeRoutedEv := .evolved (.normal (.dropReasm4 (Host.key4 icmp4Frag0)))

private theorem dropped_step : IpNativeRoutedStep settings (hostWith noRoom) dropped
    (hostWith { noRoom with reasm := [] }) := by
  refine normal (by simp [Whole.Ev.Reconfig]) (by not_sets_host) rfl
    ⟨rIcmp4ab, List.mem_singleton_self _, ⟨_, _, _, _, rfl⟩,
      .inl ⟨16, _, finished_rIcmp4ab, .inr ⟨Nat.le_refl 1, ?_, icmp4EchoReqMsg, 0, rIcmp4ab_reassembles, rIcmp4ab_ecn,
        rIcmp4ab_protocol⟩⟩, ?_⟩
  · show _ + 16 ≤ limit4 _
    unfold limit4; decide +kernel
  · simp [noRoom, start, initState]

theorem dropReasm4_holds : IpNativeRoutedStep settings (hostWith noRoom) dropped (hostWith { noRoom with reasm := [] }) ∧
    Explained settings [] (hostWith noRoom) dropped ∧
    RoutedOwn settings (hostWith noRoom) (hostWith { noRoom with reasm := [] }) dropped ∧
    Arrived settings (hostWith noRoom) dropped :=
  ⟨dropped_step, (answerRule4_explained [] dropped_step (answerRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil).text⟩

theorem dropReasm4_hides_no_message : ¬ RoutedOwn settings (hostWith noRoom)
    (hostWith { noRoom with reasm := [], owed := [dummyFrame, stray] }) dropped :=
  stray_refused (fun no => nomatch no) rfl rfl rfl rfl

/-! ## A reassembly that completes -/

/-- Both fragments of a UDP datagram have come. -/
private def both : Whole.State :=
  { start.q with reasm := [(Host.key4 frag4a, r4ab)], held := some (Host.key4 frag4a) }

private def datagram : List UInt8 := reassembledEcn4 (header4 frag4a) 16 3 ++ udp16Payload

private def handedUp : IpNativeRoutedEv := .evolved (.normal (.completeReasm4 (Host.key4 frag4a) datagram .unicast
  (.transport 17 (received4 cfg datagram .unicast (some hostIp4) [hostIp4]))))

private theorem handedUp_step : IpNativeRoutedStep settings (hostWith both) handedUp (hostWith start.q) := by
  have accepted : Accepted4 cfg datagram .unicast ipChoices.timestampOption := by
    unfold Accepted4 WellFormed4 Host.Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
    decide +kernel
  have udp : v4Protocol datagram = 17 := by decide +kernel
  have to_ : destination4 datagram = hostIp4 := by decide +kernel
  refine normal (by simp [Whole.Ev.Reconfig]) (by not_sets_host) rfl
    ⟨r4ab, 16, _, udp16Payload, 3, List.mem_singleton_self _, ⟨_, _, _, _, rfl⟩, finished_r4ab, ?_, ?_, ?_, rfl, rfl,
      ⟨accepted, udp.symm, by decide, by decide +kernel, some hostIp4, [hostIp4], ?_, ?_, rfl⟩, ?_, ?_⟩
  · show _ + 16 ≤ limit4 _
    unfold limit4; decide +kernel
  · exact reassembles_two_8 _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · unfold ReassemblyEcn EcnReassembly; decide +kernel
  · unfold SpecDest
    rw [to_]
    have plain : (broadcastTo4 cfg hostIp4 || multicast4 hostIp4) = false := by decide +kernel
    show (if false = true then _ else if (broadcastTo4 cfg hostIp4 || multicast4 hostIp4) = true then _ else _)
    rw [plain]
    rfl
  · intro a
    have own : natBytes 4 (0xc0000202#u32 : U32).val = hostIp4 := by decide
    show a ∈ [hostIp4] ↔ (a == natBytes 4 (0xc0000202#u32 : U32).val || false) = true
    rw [own]
    simp
  · rintro ⟨icmp, -⟩
    exact absurd (udp.symm.trans icmp) (by decide)
  · simp [both, start, initState]

theorem completeReasm4_holds : IpNativeRoutedStep settings (hostWith both) handedUp (hostWith start.q) ∧
    Explained settings [] (hostWith both) handedUp ∧ RoutedOwn settings (hostWith both) (hostWith start.q) handedUp ∧
    Arrived settings (hostWith both) handedUp :=
  ⟨handedUp_step, (answerRule4_explained [] handedUp_step (answerRule4_normal trivial rfl) fun _ _ _ => List.not_mem_nil).text⟩

theorem completeReasm4_hides_no_message :
    ¬ RoutedOwn settings (hostWith both) (hostWith { start.q with owed := [stray] }) handedUp :=
  stray_refused (fun no => nomatch no) rfl rfl rfl rfl

end StackGlue.Poll.Fragment4Witness
