import TcpProtoSpec.TcpAuditR3Witnesses.Helpers

/-!
# A listener's peer repeats its SYN without ECN

RFC 3168 §6.1.1.1: a host whose ECN-setup SYN gets no answer sends the SYN again with ECE and
CWR clear, and then neither host may mark data. The segments are those of the native tests in
`old_syn_segments.rs`.
-/

namespace TcpProtoSpec.EcnRefusedWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

/-- Steps (1) and (2): both sides offered ECN. -/
def offered : List Event :=
  [.received (mkRx 1 5000 0 fEcnSyn 0), .sent (mkTx 2 1000 5001 fEcnSynAck)]

/-- Step (3): the same SYN with the flags `flags`. -/
def again (flags : Nat) (action : RxAction := .replyAck) (verdict : PawsVerdict := .outsideWindow) : Event :=
  .received (mkRx 9 5000 0 flags 5001 (action := action) (verdict := verdict))

/-- The ACK of the <SYN,ACK>. -/
def opened : Event := .received (mkRx 12 5001 1001 fAck 5001)

/-- Before the repeated SYN data may be marked and CE must be honored. -/
theorem offered_marks : ecnMayMark offered = true ∧ ecnRequired offered = true := by decide +kernel

/-- The SYN without ECN ends both, answered or not, and after the open too. -/
theorem refused_marks_nothing : ∀ act ∈ [RxAction.replyAck, .dropSilent],
    ecnMayMark (offered ++ [again fSyn act, opened]) = false ∧
    ecnRequired (offered ++ [again fSyn act, opened]) = false := by decide +kernel

/-- `peerSyns` alone does not show that SYN. -/
theorem peer_syns_miss_it :
    (peerSyns (offered ++ [again fSyn, opened])).any (·.isNonEcnSetup) = false := by decide +kernel

/-- The SYN repeated with ECN keeps ECN on. -/
theorem same_syn_keeps_ecn : ecnRequired (offered ++ [again fEcnSyn, opened]) = true ∧
    ecnMayMark (offered ++ [again fEcnSyn, opened]) = true := by decide +kernel

/-- One that PAWS rejects does not count, nor one that comes after the open. -/
theorem other_syns_keep_ecn :
    ecnRequired (offered ++ [again fSyn .replyAck .rejectSendAck, opened]) = true ∧
    ecnRequired (offered ++ [opened, again fSyn]) = true := by decide +kernel

end TcpProtoSpec.EcnRefusedWitnesses
