import TcpProtoSpec.TcpAuditClaudeWitnesses.EcnRecovery

namespace TcpProtoSpec.TcpAuditClaudeWitnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-! ## `IpFieldsOk` guards MUST-53 return-route saving to passive OPEN -/

def m5RxWithRoute : Rx := mkRx 10 5000 1001 fSynAck 0 (returnRoute := some [1, 2])
def m5SynWithRoute : Rx := mkRx 1 5000 0 fSyn 0 (returnRoute := some [1, 2])
def m5SendRoute : SendMore := { sMore with sourceRoute := some [1, 2] }

def m5ActiveTr : List (Entry Unit) :=
  [.user 0 (.openActive none false none),
   .sent openSyn (sMore),
   .received m5RxWithRoute (rMore),
   .sent synAckAck (sMore)]

def m5PassiveGoodTr : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .received m5SynWithRoute (rMore),
   .sent c1SynAck m5SendRoute]

def m5PassiveBadTr : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .received m5SynWithRoute (rMore),
   .sent c1SynAck (sMore)]

/-- **m5 Positive:** Active OPEN is not forced by MUST-53 to adopt a received
return route, while passive OPEN saving and using it satisfies `IpFieldsOk`. -/
theorem claude_m5_minor_pos :
    IpFieldsOk ecfg m5ActiveTr ∧ IpFieldsOk ecfg m5PassiveGoodTr := by
  refine ⟨?_, ?_⟩
  · unfold IpFieldsOk
    have hpre : prefixes m5ActiveTr =
        [([], .user 0 (.openActive none false none)),
         (m5ActiveTr.take 1, .sent openSyn (sMore)),
         (m5ActiveTr.take 2, .received m5RxWithRoute (rMore)),
         (m5ActiveTr.take 3, .sent synAckAck (sMore))] := rfl
    rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨trivial, ⟨rfl, ?_⟩, trivial, ⟨rfl, ?_⟩⟩
    · rw [show userRoute (m5ActiveTr.take 1) = none from rfl]
      intro hp
      exact absurd hp (by decide +kernel)
    · rw [show userRoute (m5ActiveTr.take 3) = none from rfl]
      intro hp
      exact absurd hp (by decide +kernel)
  · unfold IpFieldsOk
    have hpre : prefixes m5PassiveGoodTr =
        [([], .user 0 (.openPassive none)),
         (m5PassiveGoodTr.take 1, .received m5SynWithRoute (rMore)),
         (m5PassiveGoodTr.take 2, .sent c1SynAck m5SendRoute)] := rfl
    rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨trivial, trivial, ⟨rfl, ?_⟩⟩
    rw [show userRoute (m5PassiveGoodTr.take 2) = none from rfl]
    intro _ _
    exact ⟨[1, 2], by decide +kernel, rfl⟩

/-- **m5 Negative:** Passive OPEN ignoring the saved return route still violates
`IpFieldsOk` (MUST-53). -/
theorem claude_m5_minor_neg : ¬ IpFieldsOk ecfg m5PassiveBadTr := by
  intro h
  have h1 := (h (m5PassiveBadTr.take 2, .sent c1SynAck (sMore)) (mem_prefixes_last _ _)).2
  have hu : userRoute (m5PassiveBadTr.take 2) = none := by decide +kernel
  rw [hu] at h1
  obtain ⟨r, _, heq⟩ := h1 (by decide +kernel) (by decide +kernel)
  cases heq

/-! ## Duplicate ACKs 1–2 allow lowering `cwnd` (`≤`) but forbid increasing it -/

def m6Tr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m7CwndInit, .sent m7D1 (sMore),
   .received m7Dup1 (rMore)]

/-- **m6 Positive:** On the 1st duplicate ACK, lowering `cwnd` (e.g. halving on
ECN) satisfies `CongestionStepOk`. -/
theorem claude_m6_minor_pos :
    CongestionStepOk agreed m6Tr (some m7CwndInit) { m7CwndInit with cwnd := 2190 } := by
  unfold CongestionStepOk
  rw [show lastTrigger m6Tr = some (5, .received m7Dup1 (rMore)) from rfl]
  dsimp only
  decide +kernel

/-- **m6 Negative:** On the 1st duplicate ACK, increasing `cwnd` still violates
`CongestionStepOk` (RFC 5681 §3.2 step 1). -/
theorem claude_m6_minor_neg :
    ¬ CongestionStepOk agreed m6Tr (some m7CwndInit) { m7CwndInit with cwnd := 5840 } := by
  unfold CongestionStepOk
  rw [show lastTrigger m6Tr = some (5, .received m7Dup1 (rMore)) from rfl]
  dsimp only
  decide +kernel

/-! ## NewReno partial-ACK deflations count as recovery deflations (no spurious CWR) -/

def m7PartD1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2]) (ect := true)
def m7PartD2 : Tx := mkTx 13 1003 5001 fAck (data := [3, 4]) (ect := true)
def m7PartD3 : Tx := mkTx 14 1005 5001 fAck (data := [5, 6]) (ect := true)
def m7PartAck1 : Rx := mkRx 25 5001 1003 fAck 5001
def m7PartAck2 : Rx := mkRx 26 5001 1005 fAck 5001
def m7PartNewData : Tx := mkTx 27 1007 5001 fAck (data := [7, 8]) (ect := true)

def m7PartCwndDefl1 : CongestionVars := { cwnd := 5840, ssthresh := 2920, smss := 1460 }
def m7PartCwndDefl2 : CongestionVars := { cwnd := 4380, ssthresh := 2920, smss := 1460 }

def m7MinorPre : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m7CwndInit,
   .sent m7PartD1 (sMore), .sent m7PartD2 (sMore), .sent m7PartD3 (sMore),
   .received m7Dup1 (rMore), .received m7Dup2 (rMore), .received m7Dup3 (rMore),
   .lossDetected 22 1001, .congestion 22 m7CwndRec, .wire (.cwndReduced 22),
   .received m7PartAck1 (rMore), .congestion 25 m7PartCwndDefl1,
   .received m7PartAck2 (rMore)]

def m7MinorPosTr : List (Entry Unit) :=
  m7MinorPre ++ [.congestion 26 m7PartCwndDefl2, .sent m7PartNewData (sMore)]

def m7MinorNegTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m7CwndInit, .sent m7PartD1 (sMore),
   .congestion 15 { m7CwndInit with cwnd := 2190 },
   .sent m7PartD2 (sMore)]

/-- **m7 Positive:** On a second NewReno partial ACK inside an active
`lossEpisode`, `inRecovery = false` yet `isRecoveryDeflation = true`, so
deflating `cwnd` does NOT force a spurious `.wire (.cwndReduced _)` under
`CwndReducedOk`. -/
theorem claude_m7_minor_pos :
    inRecovery agreed (m7MinorPre.take 15) = false ∧
    isRecoveryDeflation agreed m7MinorPre = true ∧
    CwndReducedOk agreed m7MinorPosTr := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i t c pc hi hpc hlt hnotd hect j x m hj hs _ hnew _
    have hlti : i < 18 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
                 i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
                 i = 16 ∨ i = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m7MinorPosTr, m7MinorPre] at hi; try cases hi)
    · have hnone : congestionNow (m7MinorPosTr.take 3) = none := by decide +kernel
      rw [hnone] at hpc
      cases hpc
    · have : pc = m7CwndInit := by
        have h' : congestionNow (m7MinorPosTr.take 11) = some m7CwndInit := by decide +kernel
        rw [h'] at hpc; cases hpc; rfl
      subst this; exact absurd hlt (by decide +kernel)
    · exact absurd hnotd (by decide +kernel)
    · exact absurd hnotd (by decide +kernel)
  · intro i t hi
    have hlti : i < 18 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
                 i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
                 i = 16 ∨ i = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m7MinorPosTr, m7MinorPre] at hi; try cases hi)
  · intro i x m pc hi _ hece hest
    have hlti : i < 18 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
                 i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
                 i = 16 ∨ i = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m7MinorPosTr, m7MinorPre] at hi; try cases hi)
    · exact absurd hest (by decide +kernel)
    all_goals exact absurd hece (by decide +kernel)
  · intro i t hi
    have hlti : i < 18 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
                 i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
                 i = 16 ∨ i = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m7MinorPosTr, m7MinorPre] at hi; try cases hi)
    refine ⟨10, by omega, ?_, Or.inr (Or.inr (Or.inl ⟨22, 1001, rfl⟩))⟩
    intro k hk1 hk2 t' htk
    obtain rfl : k = 11 := by omega
    cases htk

/-- **m7 Negative:** A non-deflation congestion reduction without
`.wire (.cwndReduced _)` before the next new data segment still violates
`CwndReducedOk`. -/
theorem claude_m7_minor_neg : ¬ CwndReducedOk agreed m7MinorNegTr := by
  intro h
  obtain ⟨k, _, hk1, hk2, htk⟩ := h.1 5 15 { m7CwndInit with cwnd := 2190 } m7CwndInit
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    6 m7PartD2 sMore (by omega) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  omega

/-! ## `TimeoutResendOk` across multiple post-RTO segments + index-based `resentByTimer` -/

def m8RtoBase : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .sent c2D1 (sMore), .sent c2D2 (sMore), .sent c2D3 (sMore),
   .received c2Dup1 (rMore), -- carries SACK [1003, 1005)
   .timerExpired 1020,
   .sent { c2D1 with t := 1020 } (sMore)]

def m8RtoPosTr : List (Entry Unit) := m8RtoBase ++ [.sent { c2D2 with t := 1021 } (sMore)]
def m8RtoNegSkipTr : List (Entry Unit) := m8RtoBase ++ [.sent { c2D3 with t := 1021 } (sMore)]

def m8SameMsBefore : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .timerExpired 100, .sent { c2D1 with t := 100 } (sMore)]

def m8SameMsAfter : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .sent { c2D1 with t := 100 } (sMore), .timerExpired 100]

def m8SameMsResent : List (Entry Unit) :=
  m8SameMsAfter ++ [.sent { c2D1 with t := 100 } sMore]

/-- A timeout with prior SACK still retransmits positions in order. An
expiry at the original send's timestamp leaves the resend predicate false
until a real retransmission appears, even if it uses the same timestamp. -/
theorem claude_m8_minor_pos :
    TimeoutResendOk agreed m8RtoPosTr ∧
    resentByTimer agreed m8SameMsBefore = false ∧
    resentByTimer agreed m8SameMsAfter = false ∧
    resentByTimer agreed m8SameMsResent = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro i j t hij hi _ _ x m hj _ _ _ _ _ z hz
  have hlti : i < 10 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
               i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [m8RtoPosTr, m8RtoBase] at hi; try cases hi)
  have hltj : j < 10 := (List.getElem?_eq_some_iff.1 hj).1
  rcases (show j = 8 ∨ j = 9 by omega) with rfl | rfl <;>
    (dsimp only [m8RtoPosTr, m8RtoBase] at hj; cases hj)
  · obtain ⟨k, hk, _⟩ := inRange32_some hz
    have h0 : (({ c2D1 with t := 1020 } : Tx).seg.firstDataSeq -
        (sndState agreed (proj (m8RtoPosTr.take 8))).una).toNat = 0 := by decide +kernel
    rw [h0] at hk
    omega
  · obtain ⟨k, hk, rfl⟩ := inRange32_some hz
    have h2 : (({ c2D2 with t := 1021 } : Tx).seg.firstDataSeq -
        (sndState agreed (proj (m8RtoPosTr.take 9))).una).toNat = 2 := by decide +kernel
    rw [h2] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨8, { c2D1 with t := 1020 }, sMore, by omega, by omega, rfl, by decide +kernel, by decide +kernel⟩
    · exact ⟨8, { c2D1 with t := 1020 }, sMore, by omega, by omega, rfl, by decide +kernel, by decide +kernel⟩

/-- **m8 Negative:** After RTO with prior SACK `[1003, 1005)`, retransmitting
packet 1 (`1001..1002`) and then skipping packet 2 to retransmit packet 3
(`1005..1006`) violates `TimeoutResendOk` (RFC 2018 §5.1). -/
theorem claude_m8_minor_neg : ¬ TimeoutResendOk agreed m8RtoNegSkipTr := by
  intro h
  obtain ⟨k, y, n, hk1, hk2, htk, _, hocc⟩ :=
    h 7 9 1020 (by omega) rfl (by decide +kernel) { c2D3 with t := 1021 } sMore rfl
      (by decide +kernel) (fun k hk1 hk2 => by
        obtain rfl : k = 8 := by omega
        intro r m' hkr; cases hkr)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) 1003 (by decide +kernel)
  obtain rfl : k = 8 := by omega
  cases htk
  exact absurd hocc (by decide +kernel)

/-! ## Permanent regression ports of `ClaudeAuditTcp` counterexamples (F1, F2, F3, C1) -/

/-- Whatever the configuration, a segment that breaks `SendRules` is never a
valid outgoing segment (`ClaudeAuditTcp.not_validOutgoing_of_not_sendRules`). -/
theorem not_validOutgoing_of_not_sendRules {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tol : Nat) (a : Agreed) (p : List Event) (x : Tx)
    (h : ¬ SendRules net (cfgOf secret) a p x) : ¬ ValidOutgoing cfgOf secret net tol a p x := by
  intro hv
  have he := hv.2.2.2.2.2.2.2.2.2.2.2 (p, .sent x) (mem_withPrefix_last p (.sent x))
  exact h he.2.2.2.2.2.2.2.1

def f1Syn : Rx := mkRx 1 5000 0 fSyn 0
def f1SynAck : Tx := mkTx 2 1000 5001 fSynAck
def f1Fin : Tx := mkTx 3 1001 5001 fAckFin
def f1SynAckAgain : Tx := mkTx 1003 1000 5001 fSynAck
def f1P0 : List Event := [.received f1Syn]
def f1P1 : List Event := f1P0 ++ [.sent f1SynAck]
def f1P2 : List Event := f1P1 ++ [.sent f1Fin]

theorem f1_syn_ok : ActionOk TcpProtoSpec.exNet exWireConfig agreed [] f1Syn := by decide +kernel

theorem f1_state :
    phase agreed f1P1 = .synReceived ∧
    phase agreed f1P2 = .synchronized ∧
    (sndState agreed f1P2).una = 1000 ∧ (sndState agreed f1P2).synAcked = false ∧
    established agreed f1P2 = false := by
  decide +kernel

theorem f1_fin_allowed : SendRules exNet exWireConfig agreed f1P1 f1Fin := by
  have h1 : f1Fin.loc.held = fun _ => false := rfl
  have h2 : f1Fin.seg.sackValues = [] := rfl
  have h3 : f1Fin.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed f1P1 = [] := by decide +kernel
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals decide +kernel

theorem f1_retransmit_before_fin : SendRules exNet exWireConfig agreed f1P1 f1SynAckAgain := by
  have h1 : f1SynAckAgain.loc.held = fun _ => false := rfl
  have h2 : f1SynAckAgain.seg.sackValues = [] := rfl
  have h3 : f1SynAckAgain.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed f1P1 = [] := by decide +kernel
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals decide +kernel

/-- Closes `ClaudeAuditTcp.f1_retransmit_after_fin_rejected` and
`ClaudeAuditTcp.f1_not_validOutgoing`: after CLOSE in SYN-RECEIVED (`f1P2`),
retransmitting `<SYN,ACK>` is now permitted by `SendRules` (RFC 9293 §3.10.8). -/
theorem f1_retransmit_after_fin_allowed : SendRules exNet exWireConfig agreed f1P2 f1SynAckAgain := by
  have h1 : f1SynAckAgain.loc.held = fun _ => false := rfl
  have h2 : f1SynAckAgain.seg.sackValues = [] := rfl
  have h3 : f1SynAckAgain.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed f1P2 = [] := by decide +kernel
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals decide +kernel

def f2Oow : Rx :=
  mkRx 15 4000 1001 fAck 5001 (action := .replyAck) (verdict := .outsideWindow) (inWindow := false)
def f2Rst : Rx := mkRx 16 5001 0 fRst 5001 (action := .reset)
def f2P0 : List Event := [.sent openSyn, .received peerSynAck, .sent synAckAck]
def f2P1 : List Event := f2P0 ++ [.received f2Oow]
def f2Tr : List Event := f2P1 ++ [.received f2Rst]

theorem f2_actions :
    ActionOk TcpProtoSpec.exNet exWireConfig agreed f2P0 f2Oow ∧ ActionOk TcpProtoSpec.exNet exWireConfig agreed f2P1 f2Rst := by
  decide +kernel

/-- Closes `ClaudeAuditTcp.f2_state` and `ClaudeAuditTcp.f2_never_finished`:
receiving the exact `<RST>` flushes owed replies (`owedReplies agreed f2Tr = []`)
while ending the connection (`ended f2Tr = true`). -/
theorem f2_owed_cleared_after_reset : owedReplies agreed f2Tr = [] ∧ ended f2Tr = true := by
  decide +kernel

theorem f2_nothing_follows (net : Network) (cfg : LocalConfig) (e : Event) :
    ¬ EventOk net cfg agreed (f2Tr, e) := by
  intro h
  have : ended f2Tr = false := h.2.1
  rw [f2_owed_cleared_after_reset.2] at this
  exact absurd this (by decide)

def f3Cfg5961 : LocalConfig := { exWireConfig with rfc5961Rst := true }
def f3RstBase : Rx := mkRx 16 5101 0 fRst 5001 (action := .dropSilent)
def f3RstNarrow : Rx := { f3RstBase with d := { f3RstBase.d with rcvWnd := 0 } }

theorem f3_announced : sentAcks agreed f2P0 = [(5001, 65535)] := by decide +kernel

theorem f3_in_announced_window :
    InWindowOk { rcvNxt := 5001, rcvWnd := 0, sentAcks := sentAcks agreed f2P0 }
      f3RstNarrow.seg true := by decide +kernel

theorem f3_drop_refused_full_window : ¬ ActionOk TcpProtoSpec.exNet f3Cfg5961 agreed f2P0 f3RstBase := by
  decide +kernel

/-- Closes `ClaudeAuditTcp.f3_drop_allowed_zero_window`: declaring `rcvWnd = 0`
against the announced window `65535` is rejected by `ActionOk` (RFC 9293 §3.8.6.2.2,
RFC 5961 §3.2). -/
theorem f3_drop_rejected_zero_window : ¬ ActionOk TcpProtoSpec.exNet f3Cfg5961 agreed f2P0 f3RstNarrow := by
  decide +kernel

/-- Closes `ClaudeAuditTcp.f3_challenge_refused_zero_window`: even if `rcvWnd = 0`
is declared, the RST at `5101` is in the announced window `65535`, so the RFC 5961
challenge ACK (`.replyAck`) is now accepted by `ActionOk`. -/
theorem f3_challenge_allowed_zero_window :
    ActionOk TcpProtoSpec.exNet f3Cfg5961 agreed f2P0 { f3RstNarrow with d := { f3RstNarrow.d with action := .replyAck } } := by
  decide +kernel

/-- Closes `ClaudeAuditTcp.c1_fresh_syn_live` and `ClaudeAuditTcp.c1_fresh_send_allowed`:
on a fresh endpoint (`reopened = false`) with no OPEN call, a bare arriving `<SYN>`
is not live and a subsequent SEND is rejected by `UserCallsStateOk`. -/
theorem c1_fresh_syn_not_live :
    connectionLive agreed [(.received f1Syn (rMore) : Entry Unit)] false = false ∧
    ¬ UserCallsStateOk agreed
        ([.received f1Syn (rMore), .user 2 (.send [65] false true)] : List (Entry Unit)) false := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  have h2 := h ([Entry.received f1Syn rMore], Entry.user 2 (.send [65] false true))
    (mem_prefixes_last [Entry.received f1Syn rMore] (Entry.user 2 (.send [65] false true)))
  exact absurd h2 (by decide +kernel)

/-! ## A crossing SYN,ACK exists only in SYN-RECEIVED

RFC 9293 §3.10.7.4 fourth check and RFC 5961 §4.2: a SYN in a synchronized
state is answered with an ACK and negotiates nothing. A CLOSE in SYN-RECEIVED
sends our FIN and enters FIN-WAIT-1 (§3.10.4) while our SYN is still
unacknowledged, so `crossingSynAck` also needs no FIN of ours sent.
ISS = 1000, IRS = 5000. -/

/-- Simultaneous open up to SYN-RECEIVED: our <SYN>, the peer's <SYN>, our
<SYN,ACK>. -/
def crossSynRcvd : List Event :=
  [.sent (mkTx 1 1000 0 fSyn), .received (mkRx 2 5000 0 fSyn 0),
   .sent (mkTx 3 1000 5001 fSynAck)]

/-- The peer's crossing <SEQ=IRS><ACK=ISS+1><CTL=SYN,ACK>, answered with an
ACK. -/
def crossSynAck : Rx := mkRx 6 5000 1001 fSynAck 5002 (action := .replyAck)

/-- CLOSE in SYN-RECEIVED (our <SEQ=ISS+1><CTL=FIN,ACK>, FIN-WAIT-1), then
the peer's <SEQ=IRS+1><ACK=ISS><CTL=FIN,ACK>: CLOSING with SND.UNA = ISS. -/
def crossClosing : List Event :=
  crossSynRcvd ++
    [.sent (mkTx 4 1001 5001 fAckFin), .received (mkRx 5 5001 1000 fAckFin 5001)]

/-- **Positive:** in SYN-RECEIVED the peer's SYN,ACK that acknowledges our
SYN is a crossing SYN,ACK. -/
theorem crossing_synAck_synRcvd_pos : crossingSynAck crossSynRcvd crossSynAck = true := by
  decide +kernel

/-- **Negative:** the same SYN,ACK after CLOSE in SYN-RECEIVED and the peer's
FIN (CLOSING, our SYN still unacknowledged, SND.UNA = ISS) is not a crossing
SYN,ACK: our FIN has been sent. -/
theorem crossing_synAck_closing_neg :
    crossingSynAck crossClosing crossSynAck = false ∧
      ourFinSeq crossClosing = some 1001 ∧ ourSynAcked crossClosing = false ∧
      crossingAckSeen crossClosing = false := by
  decide +kernel

/-! ## Any acceptable ACK of our SYN settles a crossed handshake

RFC 9293 §3.10.7.4 fifth check: an ACK with SND.UNA < SEG.ACK =< SND.NXT is
acceptable. After CLOSE in SYN-RECEIVED our FIN went at ISS+1 (SND.NXT =
ISS+2), so the peer's cumulative ACK of our SYN and our FIN completes the
crossed handshake (`crates/layers/tcp/tests/suite/closing_syn_unacked.rs`,
`closing_after_crossed_syns_then_ack_of_syn_and_fin`); an ACK beyond SND.NXT
does not. -/

/-- The crossed CLOSING log, then the peer's <SEQ=IRS+2><ACK=ISS+2><CTL=ACK>. -/
def crossAckSynFin : List Event :=
  crossClosing ++ [.received (mkRx 6 5002 1002 fAck 5002)]

/-- The crossed CLOSING log, then an ACK of ISS+3, beyond SND.NXT = ISS+2. -/
def crossAckBeyond : List Event :=
  crossClosing ++ [.received (mkRx 6 5002 1003 fAck 5002)]

/-- **Positive:** the ACK of our SYN and our FIN settles the crossed options. -/
theorem crossing_ack_syn_fin_pos :
    crossingAckSeen crossAckSynFin = true ∧ crossingOptionsSettled crossAckSynFin = true := by
  decide +kernel

/-- **Negative:** an ACK beyond SND.NXT acknowledges nothing and settles nothing. -/
theorem crossing_ack_beyond_neg :
    crossingAckSeen crossAckBeyond = false ∧ crossingOptionsSettled crossAckBeyond = false := by
  decide +kernel

/-! ## Only the first crossing SYN,ACK counts

RFC 9293 §3.10.7.4 fourth check: a retransmitted copy of the peer's crossing
<SYN,ACK> repeats a SYN already received. It is a duplicate SYN, answered
with an ACK, and negotiates nothing. Simultaneous open (§3.5 figure 7) up to
SYN-RECEIVED, then the peer's <SEQ=IRS><ACK=ISS+1><CTL=SYN,ACK> twice. -/

/-- The first copy has been received and answered with an ACK. -/
def crossFirstCopy : List Event := crossSynRcvd ++ [.received crossSynAck]

/-- The retransmitted copy: the same segment, later, also answered with an
ACK. -/
def crossSynAckAgain : Rx := mkRx 7 5000 1001 fSynAck 5002 (action := .replyAck)

/-- **Positive:** the first copy is the crossing SYN,ACK, and `peerSyns`
then holds it. -/
theorem crossing_synAck_first_pos :
    crossingSynAck crossSynRcvd crossSynAck = true ∧
      (peerSyns crossSynRcvd).any (·.isSynAck) = false ∧
      (peerSyns crossFirstCopy).any (·.isSynAck) = true := by
  decide +kernel

/-- **Negative:** the retransmitted copy is not a crossing SYN,ACK. It meets
every other crossing test (no FIN sent, our SYN unacknowledged, no crossing
ACK processed), so only the first-only condition excludes it. -/
theorem crossing_synAck_retransmit_neg :
    crossingSynAck crossFirstCopy crossSynAckAgain = false ∧
      crossingSynAckTests crossFirstCopy crossSynAckAgain = true ∧
      ourFinSeq crossFirstCopy = none ∧ ourSynAcked crossFirstCopy = false ∧
      crossingAckSeen crossFirstCopy = false := by
  decide +kernel

/-- With the 500 ms pace of the answers outside the window (Linux `tcp_invalid_ratelimit`). -/
private def crossPaced : LocalConfig := { exWireConfig with invalidAckPaceMs := some 500 }

/-- The peer's crossing SYN,ACK at `t`, outside the window as RCV.NXT is past IRS, and what was done. -/
private def crossOutside (t : Nat) (action : RxAction) : Rx :=
  mkRx t 5000 1001 fSynAck 5001 (action := action) (verdict := .outsideWindow) (inWindow := false)

/-- An old copy of the peer's SYN, answered just before the crossing SYN,ACK. -/
private def crossOldSyn : List Event := crossSynRcvd ++
  [.received (mkRx 6 5000 0 fSyn 5001 (action := .replyAck) (verdict := .outsideWindow) (inWindow := false))]

/-- **Negative:** a stack cannot keep a crossing SYN,ACK from counting by not answering it. With
no answer in the last 500 ms, silence is refused, and the answered SYN,ACK counts. -/
theorem crossing_synAck_silence_neg :
    ¬ ActionOk TcpProtoSpec.exNet crossPaced agreed crossSynRcvd (crossOutside 6 .dropSilent) ∧
      ActionOk TcpProtoSpec.exNet crossPaced agreed crossSynRcvd (crossOutside 6 .replyAck) ∧
      crossingSynAck crossSynRcvd (crossOutside 6 .replyAck) = true := by
  decide +kernel

/-- **Positive:** a crossing SYN,ACK less than 500 ms after the answer to an old SYN gets no answer
and does not count; the copy the peer sends later is answered and counts. -/
theorem crossing_synAck_held_back_pos :
    ActionOk TcpProtoSpec.exNet crossPaced agreed crossOldSyn (crossOutside 7 .dropSilent) ∧
      ¬ ActionOk TcpProtoSpec.exNet crossPaced agreed crossOldSyn (crossOutside 7 .replyAck) ∧
      crossingSynAck crossOldSyn (crossOutside 7 .dropSilent) = false ∧
      ¬ ActionOk TcpProtoSpec.exNet crossPaced agreed
        (crossOldSyn ++ [.received (crossOutside 7 .dropSilent)]) (crossOutside 506 .dropSilent) ∧
      crossingSynAck (crossOldSyn ++ [.received (crossOutside 7 .dropSilent)])
        (crossOutside 506 .replyAck) = true := by
  decide +kernel

/-! ## One re-entry guard after a SACK episode

A SACK loss entry at SND.UNA = 1001 with SND.NXT = 1009 opens an episode with
RecoveryPoint 1009 and moves NewReno's recovery end there. The episode sends
new data to 1017, and an ACK ends it exactly at 1009. -/

private def reSackDup : Rx :=
  mkRx 20 5001 1001 fAck 5001 (opts := [.sack [⟨1003, 1004⟩, ⟨1005, 1006⟩, ⟨1007, 1008⟩]])
private def reRetx : Tx := mkTx 21 1001 5001 fAck (data := [1, 2])
private def reNew1 : Tx := mkTx 22 1009 5001 fAck (data := [9, 10])
private def reNew2 : Tx := mkTx 23 1011 5001 fAck (data := [11, 12])
private def reNew3 : Tx := mkTx 24 1013 5001 fAck (data := [13, 14])
private def reNew4 : Tx := mkTx 25 1015 5001 fAck (data := [15, 16])

private def reEpisode : List (Entry Unit) :=
  c2Base ++ [.received reSackDup (rMore), .lossDetected 20 1001, .sent reRetx (sMore),
    .sent reNew1 (sMore), .sent reNew2 (sMore), .sent reNew3 (sMore), .sent reNew4 (sMore)]

private def reAckBelow : Rx := mkRx 26 5001 1003 fAck 5001
private def reAckAt : Rx := mkRx 30 5001 1009 fAck 5001
private def reAckAbove : Rx := mkRx 30 5001 1011 fAck 5001

private def reDupAt (t : Nat) : Rx := mkRx t 5001 1009 fAck 5001
private def reDupAbove (t : Nat) : Rx := mkRx t 5001 1011 fAck 5001

private def reSackAt : Rx :=
  mkRx 31 5001 1009 fAck 5001 (opts := [.sack [⟨1011, 1012⟩, ⟨1013, 1014⟩, ⟨1015, 1016⟩]])

/-- Below the RecoveryPoint: inside the episode the recovery end stays at
1009, and no fast retransmit can start. -/
theorem sack_episode_guard_below :
    let tr := reEpisode ++ [.received reAckBelow (rMore)]
    newRenoRecoveryEnd agreed tr = some 1009 ∧ (lossEpisode agreed tr).1.isSome = true := by
  decide +kernel

/-- At the RecoveryPoint: the ACK that ends the episode exactly at 1009
leaves NewReno blocked (RFC 6582 section 3.2 needs the ACK to exceed
`recover`), so the third duplicate ACK at 1009 does not enter fast
recovery. -/
theorem sack_episode_guard_equal :
    let tr := reEpisode ++ [.received reAckAt (rMore), .received (reDupAt 31) (rMore),
      .received (reDupAt 32) (rMore)]
    newRenoRecoveryEnd agreed tr = some 1009 ∧ (lossEpisode agreed tr).1 = none ∧
      dupAcks agreed tr = 2 ∧ isDuplicateAck agreed (proj tr) (reDupAt 33) = true ∧
      entersFastRecovery agreed tr (reDupAt 33) = false := by
  decide +kernel

/-- Above the RecoveryPoint: an ACK past 1009 clears the guard, and the
third duplicate ACK enters fast recovery. -/
theorem sack_episode_guard_above :
    let tr := reEpisode ++ [.received reAckAbove (rMore), .received (reDupAbove 31) (rMore),
      .received (reDupAbove 32) (rMore)]
    newRenoRecoveryEnd agreed tr = none ∧
      entersFastRecovery agreed tr (reDupAbove 33) = true := by
  decide +kernel

/-- SACK admission at equality: with SND.UNA at the RecoveryPoint, SACK
blocks that make 1009 lost admit a new SACK loss entry (the `LossDetectedOk`
conditions of `.lossDetected 31 1009` hold, RFC 6675 sections 4 and 5),
while the same ACK cannot start NewReno. -/
theorem sack_episode_admits_sack_at_equal :
    let pre := reEpisode ++ [.received reAckAt (rMore)]
    let tr := pre ++ [.received reSackAt (rMore)]
    outstanding (sndState agreed (proj tr)) 1009 = true ∧
      sackAgreed (proj tr) = true ∧ sackIsLost agreed tr 1009 = true ∧
      (lossEpisode agreed tr).1 = none ∧ rtoRecoveryPoint agreed tr = none ∧
      entersFastRecovery agreed pre reSackAt = false := by
  decide +kernel

/-! ## Unsent active-OPEN `SYN-SENT` at `Phase.start` (RFC 9293 §3.10.1, §3.10.7.3, §3.10.7.4 MUST-11, §3.7.1) -/

private def startTinySyn (mss : UInt16) (offer : Bool) (act : RxAction) : Rx :=
  let base := mkRx 10 5000 0 fSyn 65535 (opts := [.mss mss, .timestamps 100 0]) (action := act)
  { base with d := { base.d with timestampOffer := offer } }

private def startActiveSyn (activeFlag : Bool) : Rx :=
  { c1Syn with d := { c1Syn.d with activeOpen := activeFlag } }

private def startActiveTsSyn : Rx :=
  let base := mkRx 10 5000 0 fSyn 65535 (opts := [.timestamps 100 0]) (tsVal := some 100)
  { base with d := { base.d with activeOpen := true } }

private def startSynAckTx (withTs : Bool) : Tx :=
  mkTx 12 1000 5001 (fSyn + fAck) (opts := if withTs then [.timestamps 12 100] else [])

private def startTsRstTr (offerSet : Bool) : List (Entry Unit) :=
  [.user 1 (.openActive none false none), .user 2 (.setTimestampOffer offerSet),
   .received (startTinySyn 12 true .replyRst) rMore]

private def startTsSynAckTr (withTs : Bool) : List (Entry Unit) :=
  [.user 1 (.openActive none false none), .user 2 (.setTimestampOffer true),
   .received startActiveTsSyn rMore, .sent (startSynAckTx withTs) sMore]

private def startActGoodTr : List (Entry Unit) :=
  [.user 1 (.openActive none false none), .received (startActiveSyn true) rMore,
   .sent (startSynAckTx false) sMore]

private def startActBadTr : List (Entry Unit) :=
  [.user 1 (.openActive none false none), .received (startActiveSyn false) rMore]

private def startPasBadTr : List (Entry Unit) :=
  [.user 1 (.openPassive none), .received (startActiveSyn true) rMore]

private def crossActGoodTr : List (Entry Unit) :=
  [.user 1 (.openActive none false none), .sent openSyn sMore,
   .received (startActiveSyn true) rMore]

private def crossActBadTr : List (Entry Unit) :=
  [.user 1 (.openActive none false none), .sent openSyn sMore,
   .received (startActiveSyn false) rMore]

private def noOpenSynSentBadTr : List (Entry Unit) :=
  [.sent openSyn sMore]

/-- `decide` witness for `ActionOk` at `Phase.start` (RFC 9293 §3.10.7.3,
§3.7.1, with the send MSS floor): an initial `<SYN>` with MSS 12 and
Timestamps, or with MSS 0, counts as `minSendMss` (48) and leaves send room
(`noSendRoom = false`) whatever the `timestampOffer`, as with MSS 536:
`.replyRst` is rejected for each. -/
theorem start_zero_mss_action_floor :
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (startTinySyn 12 true .replyRst) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (startTinySyn 0 false .replyRst) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (startTinySyn 12 false .replyRst) ∧
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed [] (startTinySyn 536 true .replyRst) := by
  decide +kernel

/-- Positive and negative witness for `TimestampOfferOk` at `Phase.start`
(RFC 7323 §3.2, RFC 9293 §3.7.1): a `.start` reset on an initial `<SYN>` must
record the current local Timestamps offer (`tsOfferSetting`), and an active-OPEN
connection that processed a peer `<SYN>` before sending its own `<SYN>` still
binds its `<SYN,ACK>` Timestamps presence to its offer at SYN acceptance. -/
theorem start_timestamp_offer_pos_neg :
    TimestampOfferOk agreed (startTsRstTr true) false ∧
    ¬ TimestampOfferOk agreed (startTsRstTr false) false ∧
    TimestampOfferOk { agreed with tsOk := true } (startTsSynAckTr true) false ∧
    ¬ TimestampOfferOk agreed (startTsSynAckTr false) false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun j _ _ hj _ => ?_, fun i _ _ hi _ => ?_⟩
    · have hlt : j < 3 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        simp [startTsRstTr] at hj
    · have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp only [startTsRstTr, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.received.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      decide +kernel
  · intro h
    have hbad := h.2 2 _ _ rfl (Or.inr ⟨by decide +kernel, by decide +kernel, rfl⟩)
    revert hbad
    decide +kernel
  · refine ⟨fun j _ _ hj _ _ s hs => ?_, fun i _ _ hi htw => ?_⟩
    · have hlt : j < 4 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [startTsSynAckTr, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hs' : peerInitialSyn (proj ((startTsSynAckTr true).take 3)) =
          some startActiveTsSyn.seg := by decide +kernel
      rw [hs'] at hs
      cases hs
      decide +kernel
    · have hlt : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [startTsSynAckTr, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.received.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact absurd htw (by decide +kernel)
  · intro h
    have hbad := h.1 3 _ _ rfl (by decide +kernel) (by decide +kernel)
      startActiveTsSyn.seg (by decide +kernel)
    revert hbad
    decide +kernel

/-- Positive and negative witness for `SynRequiresOpenOk`, `passiveOpen`, and
`ActiveOpenSentOk` across unsent active-OPEN, simultaneous-open crossing `<SYN>`,
and `TIME-WAIT` reopen (RFC 9293 §3.5 MUST-11, §3.10.1, §3.10.7.3, §3.6.1):
`passiveOpen` reads solely the endpoint-linked `activeOpen` marker on `peerSyn`
(`false` for both unsent and crossed active OPENs, `true` for `openPassive` and
`TIME-WAIT` reopen), and `SynRequiresOpenOk` rejects mismatched `activeOpen`
markers and initial `<SYN>` transmissions without `openActive`. -/
theorem start_active_open_syn_pos_neg :
    SynRequiresOpenOk agreed startActGoodTr ∧
    passiveOpen (proj startActGoodTr) = false ∧
    ActiveOpenSentOk exNet agreed startActGoodTr ∧
    (phase agreed (proj startActGoodTr) == .synReceived && passiveOpen (proj startActGoodTr)) = false ∧
    SynRequiresOpenOk agreed crossActGoodTr ∧
    passiveOpen (proj crossActGoodTr) = false ∧
    passiveOpen (proj m3FreshSyn) = true ∧
    ¬ SynRequiresOpenOk agreed startActBadTr ∧
    ¬ SynRequiresOpenOk agreed startPasBadTr ∧
    ¬ SynRequiresOpenOk agreed crossActBadTr ∧
    ¬ SynRequiresOpenOk agreed noOpenSynSentBadTr := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · unfold SynRequiresOpenOk
    simp only [startActGoodTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨trivial, ⟨fun _ _ => Or.inr (Or.inr (by decide +kernel)), fun _ _ _ => ⟨rfl, rfl⟩⟩,
      fun h => absurd h (by decide +kernel)⟩
  · intro i t l r hi _ _
    have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl ⟨2, startSynAckTx false, sMore, by omega, rfl, by decide +kernel⟩
    · simp [startActGoodTr] at hi
    · simp [startActGoodTr] at hi
  · unfold SynRequiresOpenOk
    simp only [crossActGoodTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨trivial, fun _ => rfl, ⟨fun hp => absurd hp (by decide +kernel), fun _ _ _ => ⟨rfl, rfl⟩⟩⟩
  · intro h
    have h1 := (h ([.user 1 (.openActive none false none)], .received (startActiveSyn false) rMore)
      (by simp [startActBadTr, prefixes, prefixesAux])).2 (by decide +kernel) (by decide +kernel) rfl
    revert h1
    decide +kernel
  · intro h
    have h1 := (h ([.user 1 (.openPassive none)], .received (startActiveSyn true) rMore)
      (by simp [startPasBadTr, prefixes, prefixesAux])).2 (by decide +kernel) (by decide +kernel) rfl
    revert h1
    decide +kernel
  · intro h
    have h1 := (h ([.user 1 (.openActive none false none), .sent openSyn sMore],
      .received (startActiveSyn false) rMore)
      (by simp [crossActBadTr, prefixes, prefixesAux])).2 (by decide +kernel) (by decide +kernel) rfl
    revert h1
    decide +kernel
  · intro h
    have h1 := h ([], .sent openSyn sMore)
      (by simp [noOpenSynSentBadTr, prefixes, prefixesAux]) (by decide +kernel)
    revert h1
    decide +kernel

/-! ## Restart after idle (RFC 5681 §4.1) is its own record -/

def irCwndBig : CongestionVars := { cwnd := 14600, ssthresh := 65535, smss := 1460 }
def irRestart : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def irAfter : CongestionVars := { cwnd := 2920, ssthresh := 2920, smss := 1460 }
def irQuench : IcmpError Unit := mkIcmp false 4 0 (some 1001)

/-- The Source Quench run (crates/layers/tcp/tests/suite/idle_restart_after_trigger.rs): data
sent at 12, an IPv4 Source Quench at 5000 that changes nothing, then the
restart before the next transmission. -/
def irQuenchTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 irCwndBig, .sent r3c8D1 (sMore), .icmp 5000 irQuench]

/-- A retransmission timeout with data outstanding, then a restart after idle
before any record answers the timeout. -/
def irTimerTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 irCwndBig, .sent r3c8D1 (sMore), .timerExpired 2000,
   .idleRestart 2000 irRestart]

/-- **Idle restart positive:** right after a Source Quench (the last trigger),
the restart lowering cwnd to RW = min(IW, cwnd) with ssthresh kept is a valid
`.idleRestart` record (`IdleRestartStepOk`), while as a `.congestion` record
it would answer the quench, whose rule keeps cwnd (RFC 9293 §3.9.2.2,
MUST-55). -/
theorem idle_restart_after_source_quench_pos :
    lastTrigger irQuenchTr = some (5, .icmp 5000 irQuench) ∧ irQuench.sourceQuench = true ∧
    IdleRestartStepOk rtoStd agreed irQuenchTr 5000 irRestart ∧
    ¬ CongestionStepOk agreed irQuenchTr (some irCwndBig) irRestart := by
  refine ⟨rfl, by decide +kernel, ⟨irCwndBig, rfl, by decide, rfl, rfl, ?_⟩, ?_⟩
  · intro t0 ht0
    rw [show ((txs (proj irQuenchTr)).filter (fun x => !x.seg.data.isEmpty)).getLast?.map (·.t) =
        some 12 from by decide +kernel] at ht0
    cases ht0
    decide +kernel
  · unfold CongestionStepOk
    rw [show lastTrigger irQuenchTr = some (5, .icmp 5000 irQuench) from rfl]
    dsimp only
    decide +kernel

/-- **Idle restart negative:** a restart after idle answers no trigger. After a
retransmission timeout with data outstanding and a restart, the next record
still answers the timeout, so cwnd above one segment is rejected (RFC 5681
§3.1: "cwnd MUST be set to no more than the loss window"). Had the restart
been a `.congestion` record, it would have answered the timeout and the same
record would pass. -/
theorem idle_restart_keeps_pending_timeout_neg :
    lastTrigger irTimerTr = some (5, .timerExpired 2000) ∧
    ¬ CongestionStepOk agreed irTimerTr (some irRestart) irAfter ∧
    CongestionStepOk agreed (irTimerTr.dropLast ++ [.congestion 2000 irRestart]) (some irRestart)
      irAfter := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold CongestionStepOk
    rw [show lastTrigger irTimerTr = some (5, .timerExpired 2000) from rfl]
    dsimp only
    decide +kernel
  · unfold CongestionStepOk
    rw [show lastTrigger (irTimerTr.dropLast ++ [.congestion 2000 irRestart]) =
        some (5, .timerExpired 2000) from rfl]
    dsimp only
    decide +kernel

end TcpProtoSpec.TcpAuditClaudeWitnesses
