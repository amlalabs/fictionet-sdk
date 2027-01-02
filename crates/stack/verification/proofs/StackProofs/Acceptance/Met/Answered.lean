import IpLayer.Top.Runs.FinishWitness
import StackProofs.Acceptance.ControlFramesWrong

/-! # The right answer to a refused datagram

The host of `ControlWrong` answers the datagram to a closed port with a Port Unreachable that quotes all of it, and is at rest
again: `answered` is a record of it. The examples are wrong answers that the theorems of `ControlWrong` and `ControlFramesWrong`
refuse. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerTop.FinishWitness
open RfcFormIpReading (ipHostChoices)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept.Met

private def octets : List UInt8 :=
  withChecksum [0x45, 0, 0, 60, 0, 1, 0, 0, 64, 1, 0, 0, 10, 0, 0, 2, 10, 0, 0, 9] 10 ++
    withChecksum ([3, 3, 0, 0, 0, 0, 0, 0] ++ toClosedPort) 2

/-- The Port Unreachable. -/
private def unreachable : StackBoundary.Frame := ⟨[10, 0, 0, 9], octets, 0⟩

private def error : Ipv4Datagram := Host.Witness.sentAs octets
private def message : Icmp4Message := .destinationUnreachable 3 none toClosedPort

private theorem error_encodes : Ipv4Encodes error octets := by
  refine Host.Witness.sentAs_encodes ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem message_encodes : Icmp4Encodes message error.payload := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [message]; decide +kernel,
    by simp only [message]; decide⟩
  intro e
  cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel

private def cfg : HostConfig := host.hostConfig settings

private theorem response : Icmp4ErrorResponse (errorContext4 cfg fun n => decide (n ≠ 17 ∨ HandBack.noPort ≠ .noTransport))
    ⟨toClosedPort, .unicast, broadcastTo4 cfg (destination4 toClosedPort)⟩ .portUnreachable error message := by
  have allowed := may_answer (cfg := cfg) fun a => (Bool.or_false _).trans (congrArg (a == ·) (by decide))
  have src : error.header.src = 0x0A000002 := by decide +kernel
  have dst : error.header.dst = 0x0A000009 := by decide +kernel
  refine ⟨.inl ?_, fun h => (by cases h), ?_, fun h => allowed (.inr h), ?_, ?_, ?_, ⟨_, error_encodes⟩, ?_, ?_,
    message_encodes, ?_, ?_⟩
  · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
  · rintro (h | h)
    · exact allowed (.inl h)
    · cases h.1
  · show cfg.local4 (natBytes 4 error.header.src.toNat) = true
    rw [src]; decide +kernel
  · unfold Ipv4HostMaySend
    rw [src, dst]
    refine ⟨by decide +kernel, .inl ?_, ?_, fun _ => ?_, fun h => nomatch h⟩
    · unfold errorContext4 hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast; decide +kernel
    · unfold v4IsThisNetwork; decide +kernel
    · unfold v4IsLoopback; decide +kernel
  · unfold Ipv4Whole; decide +kernel
  · decide +kernel
  · rw [dst]; decide +kernel
  · refine ⟨⟨FictionetSpec.Ip.Witness.meaningOf toClosedPort, by decide +kernel, ?_, by decide +kernel⟩,
      by decide +kernel, _, rfl⟩
    unfold errorContext4 hostAddresses Ipv4HostAccepts Ipv4DestinedForHost Ipv4SourceInvalid Ipv4IncompleteSourceRoute
      v4IsLoopback v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast
    decide +kernel
  · exact ⟨by decide +kernel, by decide +kernel⟩

private def handedBack : Whole.Ev := .handBack4 0 toClosedPort .unicast .noPort [unreachable]
private def goesOut : Whole.Ev := .out 0 unreachable

private def owing : IpEvolvedState := { host with q := { host.q with owed := [unreachable] } }
private def rested : IpEvolvedState := { host with q := { host.q with sent4 := [(0, cfg.mdl, error)] } }

private theorem back_step : Whole.Step cfg ipHostChoices host.q handedBack owing.q :=
  ⟨.inr ⟨error, error, message, .inl rfl, .inl ⟨_, rfl, ⟨error_encodes, by decide +kernel⟩, by decide +kernel⟩, response⟩, rfl⟩

private theorem out_step : Whole.Step cfg ipHostChoices owing.q goesOut rested.q := by
  have whole : error.header.fragmentOffset.toNat = 0 := by decide +kernel
  refine ⟨[], host.q.paths, rfl, by decide +kernel, by decide +kernel, .onLink (by decide +kernel), .singleton _,
    ⟨rfl, rfl, rfl, fun _ => .inl, fun far => absurd far (by decide +kernel)⟩, error, by decide +kernel, ?_⟩
  rw [ite_eq_left whole]
  exact ⟨.single (by decide), rfl⟩

private theorem run : ControlRun settings (· = host) [.evolved (.normal handedBack), .evolved (.normal goesOut)] rested := by
  have back : ControlRun settings (· = host) [.evolved (.normal handedBack)] owing := by
    refine .next (log := []) (.nil rfl)
      ⟨IpEvolvedStep.normal (by not_sets_host) owing.q (by simp [handedBack, Whole.Ev.Reconfig]) back_step,
        IpEvolvedEv.noEnd4 rfl⟩
      ⟨by decide, fun no => by cases no⟩ ?_ trivial
    rintro - more added f inside
    obtain rfl : [unreachable] = more := added
    obtain rfl := List.mem_singleton.mp inside
    exact ⟨0, .inr rfl, _, .inl rfl, .onLink (by decide +kernel)⟩
  exact .next back
    ⟨IpEvolvedStep.normal (by not_sets_host) rested.q (by simp [goesOut, Whole.Ev.Reconfig]) out_step, IpEvolvedEv.noEnd4 rfl⟩
    trivial (fun _ _ added => by cases added) trivial

private theorem turned : TurnedBack settings [.evolved (.normal handedBack), .evolved (.normal goesOut)] := by
  have other {ev : IpEvolvedEv} : Turn settings .none (.evolved ev) .none :=
    .other (fun _ _ _ => nofun) (fun _ _ _ => nofun) (fun _ _ => nofun) fun _ _ => nofun
  exact ⟨.none, .snoc (log := [_]) (.snoc (log := []) (.nil rfl) other) other, fun _ _ _ => nofun⟩

theorem answered : Recorded settings host [refused] [unreachable] :=
  ⟨_, rested, run, turned, by decide, by simp [KeepsSettings], by simp [refusalOf, wholeEvent, Whole.Ev.refusal, handedBack, goesOut], rfl, rfl, rfl⟩

/-- The answer with the octet at `at_` changed. -/
private def changed (at_ : Nat) (octet : UInt8) : StackBoundary.Frame := { unreachable with bytes := octets.set at_ octet }

example : ¬ Recorded settings host [refused] [] := dropped_refuted rfl
example : ¬ Recorded settings host [refused] [changed 15 3] := foreignSource_refuted (by decide +kernel)
example : ¬ Recorded settings host [refused] [{ unreachable with nextHop := [10, 0, 0, 8] }] :=
  answersByWrongHop_refuted (by decide)
example : ¬ Recorded settings host [refused] [{ unreachable with tos := 1 }] := wrongTos_refuted (by decide +kernel)
example : ¬ Recorded settings host [refused] [changed 59 0] := garbled_refuted answered (by decide +kernel) (by decide +kernel)
example : ¬ Recorded settings host [firstAsked.handed, secondAsked.handed] [changed 19 8, unreachable] :=
  swapped_refuted (by decide +kernel) (by decide +kernel)

end StackAccept.Met
