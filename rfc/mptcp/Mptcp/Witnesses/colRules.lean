import Mptcp.Witnesses.Fixtures
import TcpProtoSpec

section

namespace MptcpSpec
namespace Examples
example : InitiatorSyn policycolRulesEx (.synV1 1 noChecksumcolRulesEx) := by
  refine ⟨trivial, by decide, ?_, by decide, by decide, rfl⟩
  intro v hv
  simp only [policycolRulesEx, List.mem_singleton] at hv
  subst hv
  decide

-- Section 3.1: without the administrator's decision, A is set.
example : ¬ InitiatorSyn ⟨[1], fun _ => 1, false, true⟩ (.synV1 1 noChecksumcolRulesEx) := by
  rintro ⟨_, _, _, _, _, a⟩
  revert a
  decide

example : checksumsUsed (.synV1 1 noChecksumcolRulesEx) (.synAckV1 withChecksum 2) = true := by
  decide

example : InitiatorAck policycolRulesEx 1 (.synV1 1 noChecksumcolRulesEx)
    (some (.synAckV1 withChecksum 2)) false (some (.ackV1 withChecksum 1 2)) := by
  refine ⟨.ackV1 withChecksum 1 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ InitiatorAck policycolRulesEx 1 (.synV1 1 noChecksumcolRulesEx)
    (some (.synAckV1 withChecksum 2)) false (some (.ackV1 noChecksumcolRulesEx 1 2)) := by
  simp [InitiatorAck, synAckAnswers, policycolRulesEx, noChecksumcolRulesEx, withChecksum,
    Capable.version, Capable.crypto, Capable.synAckKey?, Capable.ackKeys?,
    Capable.checksumRequired, checksumsUsed]

-- Section 3.2 Figure 8: each side authenticates its own nonce first,
-- using its own key first. The two wire forms truncate different lengths.
example : ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst [.tcpRst false .mptcpSpecific]) false := by
  simp [ResponderJoinFinal, RstReasonOk]

example : ¬ ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst []) false := by
  simp [ResponderJoinFinal, RstReasonOk]

example : ¬ ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.segment ⟨false, true, false⟩ []) false := by
  simp [ResponderJoinFinal]

-- After fallback to regular TCP no MPTCP option is sent, the reason included.
example : ResponderJoinFinal ⟨1, 2⟩ 3 4 [] (.rst []) true := by
  simp [ResponderJoinFinal, RstReasonOk]

-- Section 3.2 and RFC 9293 section 3.8.3: the third packet is retransmitted;
-- a RST before R2, or with an R2 under 100 seconds, does not meet the rule.
example : ¬ PreEstablishedTimeoutOk ⟨1, 2⟩ 3 4 (.rst []) [] 100000 3000 := by
  simp [PreEstablishedTimeoutOk, r2MinMs]

example : ¬ PreEstablishedTimeoutOk ⟨1, 2⟩ 3 4 (.rst []) [] 3000 3000 := by
  simp [PreEstablishedTimeoutOk, r2MinMs]

example : PreEstablishedTimeoutOk ⟨1, 2⟩ 3 4 (.rst []) [] 100000 100000 := by
  simp [PreEstablishedTimeoutOk, r2MinMs]

-- Section 3.4.1: an ADD_ADDR whose HMAC is not the sender's is not accepted.
example : ¬ AddAddrReceive 1 2
    { addrId := 1, addr := .v4 [192, 0, 2, 1], port := none, echo := false, truncHmac := none }
    (.acceptAndEcho
      { addrId := 1, addr := .v4 [192, 0, 2, 1], port := none, echo := true, truncHmac := none }) := by
  simp [AddAddrReceive]

example : joinInitiatorStep .preEstablished false = .preEstablished ∧
    joinInitiatorStep .preEstablished true = .established := by decide

example : ¬ PreEstablishedSendOk .preEstablished [0x41] := by
  unfold PreEstablishedSendOk
  decide

-- Section 3.3.3: DSN 80, length 11 maps ten data octets, FIN at 90,
-- and Data ACK 91. MptcpProtoSpec checks the decode of this DSS.
example : subflowLength finMappingcolRulesEx true = 10 ∧ dataFinDsn 80 finMappingcolRulesEx = 90 ∧
    dataFinAck 80 finMappingcolRulesEx = 91 := by decide

-- A standalone DATA_FIN consumes sequence space without subflow data.
example : MappingSenderOk false ⟨⟨false, true, false⟩, 0, []⟩ true
    ⟨.long 90, 0, 1, none⟩ 90 [] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro _; rfl
  · refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl, rfl⟩
    · intro h; exact False.elim (h rfl)
    · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    · intro cs h; cases h

example : ¬ MappingSenderOk false ⟨⟨false, true, false⟩, 0, []⟩ true
    ⟨.long 90, 1, 1, none⟩ 90 [] := by
  intro h
  have bad : (1 : UInt32) = 0 := (h.2.2.2.2.1 rfl).2.1
  exact (by decide : ¬ (1 : UInt32) = 0) bad

-- Sections 3.4.1 and 3.4.2: an ID may refresh its port but cannot
-- change address before removal. The RFC leaves the address values open.
example : addAddrIdOk [(1, .v4 [192, 0, 2, 1])]
    { addrId := 1, addr := .v4 [192, 0, 2, 1], port := some 443,
      echo := false, truncHmac := none } := by
  simp [addAddrIdOk, addrIdOk]

example : ¬ addAddrIdOk [(1, .v4 [192, 0, 2, 1])]
    { addrId := 1, addr := .v4 [192, 0, 2, 2], port := some 443,
      echo := false, truncHmac := none } := by
  simp [addAddrIdOk, addrIdOk]

-- Section 3.1: a key source that always draws the same key is not hard
-- to guess; guessing that key is right on every seed.
example : ¬ keysHardToGuess [()] 1 (fun _ _ => (7 : UInt64)) (fun _ => ()) := by
  intro h
  have bad := h.2 0 (by decide) (fun _ _ => 7)
  revert bad
  decide

-- The requirement can be met: one key drawn uniformly from every 64-bit
-- value is hard to guess, since any guess names one value and each value
-- is one seed.
example : keysHardToGuess ((List.range (2 ^ 64)).map UInt64.ofNat) 1
    (fun x _ => x) (fun _ => ()) := by
  generalize hN : 2 ^ 64 = N
  have nodup := allKeys_nodup N (Nat.le_of_eq hN.symm)
  refine ⟨?_, ?_⟩
  · subst hN; simp
  intro n hn guess
  have hn0 : n = 0 := by omega
  subst hn0
  have := (List.nodup_iff_count_le_one.mp nodup) (guess (fun _ => none) ())
  rw [List.count_eq_length_filter] at this
  have h2 : ((List.range N).map UInt64.ofNat).length = N := by simp
  rw [h2]
  have h3 : (((List.range N).map UInt64.ofNat).filter fun x =>
      guess (fun i => if i < 0 then some x else none) () == x) =
      ((List.range N).map UInt64.ofNat).filter (fun x => x == guess (fun _ => none) ()) := by
    congr 1; funext x; simp [eq_comm]
  rw [h3, hN]
  calc _ ≤ 1 * N := Nat.mul_le_mul_right _ this
    _ = N := Nat.one_mul N

end Examples
end MptcpSpec

end
