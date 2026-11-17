import MptcpEngineSpec.Satisfiable

namespace MptcpEngine.Interface.RefusalQueue

open MptcpSpec MptcpEngine Satisfiable

private def tuple : Tuple :=
  ⟨⟨.v4 [192, 0, 2, 1], 443⟩, ⟨.v4 [192, 0, 2, 2], 1234⟩⟩

private def joinSyn : TcpSpec.Segment :=
  { header := { seq := 1000, flags := { syn := true } },
    options := [.unknown 30 [0x10, 1, 0, 0, 0, 7, 0, 0, 0, 99]] }

private def incoming : TcpSpec.Event := .segment { segment := joinSyn } 100

private def synSocket : Socket TcpSpec.Tcb :=
  { tuple, tcb := socketTcb {} true 0 }

private theorem decode_syn :
    decode (tcpFlags joinSyn) [30, 12, 0x10, 1, 0, 0, 0, 7, 0, 0, 0, 99] =
      .ok (.joinSyn false 1 7 99) := rfl

private theorem syn_not_ignored : ¬ SegmentIgnored (tcpFlags joinSyn) (rawOptions joinSyn) := by
  rintro ⟨wire, hw, err, decoded, _⟩
  have same : wire = [30, 12, 0x10, 1, 0, 0, 0, 7, 0, 0, 0, 99] := by
    simpa [rawOptions, joinSyn, optionBytes, mptcpKind] using hw
  rw [same, decode_syn] at decoded
  cases decoded

private theorem accepted_join : acceptedArrival synSocket.tcb {} 0 incoming = some joinSyn := by
  have accepts : TcpAccepts synSocket.tcb {} 0 incoming := by
    refine ⟨rfl, by decide +kernel, ?_⟩
    unfold SegmentAccepts
    rw [ite_eq_right (by rintro ⟨_, _, reopen⟩; cases reopen)]
    exact ⟨rfl, rfl, rfl⟩
  unfold acceptedArrival
  rw [ite_eq_left accepts]
  rfl

private noncomputable def peerRun : Nat → Host State TcpSpec.Tcb (Seed 0)
  | 0 => (impl 0).host (impl 0).empty 0 (.socket tuple {} true)
  | n + 1 => (impl 0).host (peerRun n) 0 (.tcp 0 {} incoming false)

private theorem peerRun_reachable (c : Config) (n : Nat) : (impl 0).HostReachable c (peerRun n) := by
  induction n with
  | zero => exact .step .empty (by rintro _ _ impossible; cases impossible)
  | succ _ ih => exact .step ih (by rintro _ _ impossible; cases impossible)

private theorem rejected (h : Host State TcpSpec.Tcb (Seed 0))
    (connections : h.conns = []) (sockets : h.sockets = [synSocket]) :
    (impl 0).host h 0 (.tcp 0 {} incoming false) = (impl 0).refuse h tuple joinSyn := by
  have he : ¬ EventIgnored incoming := by
    rintro ⟨p, hp, rejected⟩
    change some joinSyn = some p at hp
    cases hp
    exact syn_not_ignored rejected
  change (impl 0).tcpEvent h 0 0 {} incoming false = _
  unfold Parts.tcpEvent
  rw [ite_eq_right he]
  simp only [sockets, List.getElem?_cons_zero, Nat.cast_zero, zero_div,
    show (impl 0).tcpView = id from rfl, id_eq, accepted_join, Parts.joinRefused,
    Parts.unknownJoin, show (impl 0).receive = receiveWith decode from rfl]
  unfold receiveWith
  have notIgnored := syn_not_ignored
  unfold SegmentIgnored at notIgnored
  rw [ite_eq_right notIgnored]
  simp only [connections]
  rfl

private theorem refusal_length (h : Host State TcpSpec.Tcb (Seed 0)) :
    ((impl 0).refuse h tuple joinSyn).tcpEffects.length = h.tcpEffects.length + 1 := by
  unfold Parts.refuse
  simp only [List.length_append]
  congr 1

private theorem peerRun_fields (n : Nat) :
    (peerRun n).conns = [] ∧ (peerRun n).sockets = [synSocket] ∧
      (peerRun n).tcpEffects.length = n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [peerRun, rejected _ ih.1 ih.2.1]
    exact ⟨ih.1, ih.2.1, (refusal_length _).trans (congrArg (· + 1) ih.2.2)⟩

/-- RFC 8684 section 3.2. A peer can repeatedly elicit the required refusal
on one passive socket. The public host run lets the driver keep accepting
packets while the effects queue is undrained. -/
theorem undrained_join_refusals_unbounded (c : Config) (bound : Nat) :
    ∃ h, (impl 0).HostReachable c h ∧ bound < h.tcpEffects.length := by
  refine ⟨peerRun (bound + 1), peerRun_reachable c _, ?_⟩
  rw [(peerRun_fields _).2.2]
  omega

#print axioms undrained_join_refusals_unbounded

end MptcpEngine.Interface.RefusalQueue
