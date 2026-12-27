import TcpProtoSpec.TcpAuditClaudeWitnesses.Helpers

namespace TcpProtoSpec.TcpAuditClaudeWitnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-! ## `<SYN,ACK>` retransmission after CLOSE in SYN-RECEIVED -/

def c1Syn : Rx := mkRx 1 5000 0 fSyn 0
def c1SynAck : Tx := mkTx 2 1000 5001 fSynAck
def c1Fin : Tx := mkTx 3 1001 5001 fAckFin
def c1SynAckRetx : Tx := mkTx 1003 1000 5001 fSynAck
def c1PeerAckSyn : Rx := mkRx 1005 5001 1001 fAck 5001

def c1P2 : List Event := [.received c1Syn, .sent c1SynAck, .sent c1Fin]
def c1P3 : List Event := c1P2 ++ [.received c1PeerAckSyn]

/-- **Positive (F1 regression):** After passive SYN + `<SYN,ACK>` + `<FIN,ACK>`
(RFC 9293 §3.10.4 CLOSE in SYN-RECEIVED), `phase = .synchronized` yet `synAcked = false`,
and `SendRules` now ALLOWS retransmitting `<SYN,ACK>` (RFC 9293 §3.10.8). -/
theorem claude_c1_pos :
    phase agreed c1P2 = .synchronized ∧
    (sndState agreed c1P2).synAcked = false ∧
    SendRules exNet exWireConfig agreed c1P2 c1SynAckRetx := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h1 : c1SynAckRetx.loc.held = fun _ => false := rfl
  have h2 : c1SynAckRetx.seg.sackValues = [] := rfl
  have h3 : c1SynAckRetx.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed c1P2 = [] := by decide +kernel
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals decide +kernel

/-- **Negative:** Once our SYN IS acknowledged (`synAcked = true`), sending
`<SYN,ACK>` again is still forbidden by `SendRules`. -/
theorem claude_c1_neg :
    (sndState agreed c1P3).synAcked = true ∧
    ¬ SendRules exNet exWireConfig agreed c1P3 c1SynAckRetx := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h6 := h.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
  exact absurd h6.2.1 (by decide +kernel)

/-! ## `owedStep` clears owed replies on `.reset`/`.toListen`/`.reopen` -/

def m1Oow : Rx :=
  mkRx 15 4000 1001 fAck 5001 (action := .replyAck) (verdict := .outsideWindow) (inWindow := false)
def m1Rst : Rx := mkRx 16 5001 0 fRst 5001 (action := .reset)
def m1Silent : Rx := mkRx 16 5001 1001 fAck 5001 (action := .dropSilent)

def m1P0 : List Event := [.sent openSyn, .received peerSynAck, .sent synAckAck]
def m1P1 : List Event := m1P0 ++ [.received m1Oow]
def m1Tr : List Event := m1P1 ++ [.received m1Rst]
def m1TrStillOwed : List Event := m1P1 ++ [.received m1Silent]

/-- **Positive (F2 regression):** When an exact `<RST>` arrives while an ACK
reply is owed, `owedReplies` is flushed to `[]` and `ended = true`, so the log
can finish cleanly (RFC 9293 §3.10.7.4). -/
theorem claude_m1_pos :
    ActionOk TcpProtoSpec.exNet exWireConfig agreed m1P0 m1Oow ∧
    ActionOk TcpProtoSpec.exNet exWireConfig agreed m1P1 m1Rst ∧
    owedReplies agreed m1Tr = [] ∧
    ended m1Tr = true := by
  decide +kernel

/-- **Negative:** A non-terminating arrival (`.dropSilent`) does NOT flush an
owed reply, so `owedReplies ≠ []` remains unfulfilled. -/
theorem claude_m1_neg :
    owedReplies agreed m1TrStillOwed = [.ack 5001] ∧
    ¬ (owedReplies agreed m1TrStillOwed = []) := by
  decide +kernel

/-! ## `effectiveRcvWnd` closes RFC 5961 bypass + `RecvWindowKeptOk` (SHLD-14) -/

def cfg5961 : LocalConfig := { exWireConfig with rfc5961Rst := true, ackThrottle := false }
def m2RstNarrowDrop : Rx :=
  { mkRx 16 5101 0 fRst 5001 (action := .dropSilent) with
    d := { (mkRx 16 5101 0 fRst 5001 (action := .dropSilent)).d with rcvWnd := 0 } }
def m2RstNarrowChallenge : Rx :=
  { m2RstNarrowDrop with d := { m2RstNarrowDrop.d with action := .replyAck } }
def m2RstFullChallenge : Rx := mkRx 16 5101 0 fRst 5001 (action := .replyAck)

/-- **Negative (F3 regression):** Declaring `d.rcvWnd = 0` when the last ACK
announced `(5001, 65535)` no longer allows silently dropping an in-window RST at
5101 (MUST layer `ActionOk`), AND violates `RecvWindowKeptOk` (SHLD-14). -/
theorem claude_m2_neg :
    sentAcks agreed m1P0 = [(5001, 65535)] ∧
    effectiveRcvWnd agreed m1P0 m2RstNarrowDrop = 65535 ∧
    ¬ ActionOk TcpProtoSpec.exNet cfg5961 agreed m1P0 m2RstNarrowDrop ∧
    ¬ RecvWindowKeptOk agreed m1P0 m2RstNarrowDrop := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have h1 := h (by decide +kernel) (5001, 65535) (by decide +kernel) (5001, 65535)
    (by decide +kernel) (by decide +kernel)
  revert h1
  decide +kernel

/-- **Positive:** Sending the challenge ACK (`.replyAck`) with the retained
announced window satisfies both `ActionOk` (MUST) and `RecvWindowKeptOk` (SHLD-14). -/
theorem claude_m2_pos :
    ActionOk net cfg5961 agreed m1P0 m2RstNarrowChallenge ∧
    ActionOk net cfg5961 agreed m1P0 m2RstFullChallenge ∧
    RecvWindowKeptOk agreed m1P0 m2RstFullChallenge := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro _ w hw r hr h1
  have hsa : sentAcks agreed m1P0 = [(5001, 65535)] := by decide +kernel
  rw [hsa] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  have hrem : remainingWindow m2RstFullChallenge.d.rcvNxt (5001, 65535) = some (5001, 65535) := by
    decide +kernel
  rw [hrem] at hr
  cases hr
  decide +kernel

/-! ## `IsnKeyedOk` requires genuine dependence on connection-id (RFC 6528 §3) -/

/-- **Positive:** `exWireCfgOf` depends on both the secret and the connection
4-tuple `(net, lp, rp)` and satisfies `IsnKeyedOk`. -/
theorem claude_m4_pos : IsnKeyedOk exWireCfgOf := exWireKeyed

/-- **Negative:** An `F()` that depends only on `secret` and ignores `(net, lp, rp)`
is now REJECTED by `IsnKeyedOk`. -/
theorem claude_m4_neg :
    ¬ IsnKeyedOk (fun (s : Nat) => { exWireConfig with isnOffset := fun _ _ _ => s % 2 ^ 32 }) := by
  rintro ⟨_, _, ⟨_, _, _, _, _, _, _, _, hne⟩⟩
  exact hne rfl

/-! ## `SendOk` allows fast-connection TIME-WAIT reopen ISS; SHLD-1 in `IsnFormulaOk` -/

def m5FastSynBytes : Bytes := mkWire lp rp 1000000 5001 fSynAck 65535 0 []
def m5FastSynTx : Tx :=
  { t := 100, bytes := m5FastSynBytes,
    seg := { header := parseHeader m5FastSynBytes, options := [], data := [] },
    ect := false,
    loc := { rcvWnd := 65535, ipOptionSize := 0,
             sndUp := none, held := fun _ => false } }
def m5OldLog : List Event :=
  [.sent openSyn, .received peerSynAck, .sent (mkTx 11 1001 5001 fAck (data := List.replicate 100 65))]
def m5ReopenP0 : List Event := [.received c1Syn]

/-- **Positive:** On a reopened incarnation where `ISN = M + F` would be
behind the previous incarnation's sequence space, selecting `ISS = 1000000`
satisfies both `ReopenIsnOk` (MAY-2 (1)) and `SendOk` (MUST layer), while a
normal SYN using `M + F` satisfies `IsnFormulaOk` (SHLD-1). -/
theorem claude_m5_pos :
    ReopenIsnOk agreed m5OldLog 1000000 ∧
    SendOk net exWireConfig agreed m5ReopenP0 m5FastSynTx ∧
    IsnFormulaOk net exWireConfig exWireAgreed [] exWireSend := by
  refine ⟨by unfold ReopenIsnOk; decide +kernel, ?_, ?_⟩
  · unfold SendOk
    have henc : Encodes net m5FastSynTx.seg m5FastSynTx.bytes := by
      unfold Encodes
      refine ⟨?_, by decide +kernel, by decide +kernel⟩
      have h : (match decode net m5FastSynTx.bytes with
        | .ok s => s == m5FastSynTx.seg | .error _ => false) = true := by decide +kernel
      cases hd : decode net m5FastSynTx.bytes with
      | error e => simp [hd] at h
      | ok s =>
        simp [hd] at h
        exact congrArg Except.ok h
    have h1 : m5FastSynTx.loc.held = fun _ => false := rfl
    have h2 : m5FastSynTx.seg.sackValues = [] := rfl
    have h3 : m5FastSynTx.seg.tsValues = [] := rfl
    have h4 : owedReplies agreed m5ReopenP0 = [.synAck] := by decide +kernel
    refine ⟨henc, ?_⟩
    simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
      List.not_mem_nil, IsEmpty.forall_iff, true_and]
    and_intros
    all_goals decide +kernel
  · intro _ _
    exact ⟨by decide, exWireIsn.symm⟩

/-- **Negative:** Deviating from `M + F` is still rejected by `IsnFormulaOk`
in the Recommended (SHLD-1) layer. -/
theorem claude_m5_neg :
    ¬ IsnFormulaOk net exWireConfig agreed m5ReopenP0 m5FastSynTx := by
  intro h
  have h1 := (h (by decide +kernel) (by decide +kernel)).2
  have hisn : UInt32.ofNat (exWireConfig.isnClock (1000 * 100) + exWireConfig.isnOffset net lp rp) = 25750 := by
    have h0 : exWireOffset 0 exNet 12345 80 = 0 := exWireOffset_zero _ _ _
    change UInt32.ofNat (1000 * 100 / 4 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80) +
      exWireOffset 0 exNet 12345 80) = 25750
    rw [h0]
    decide
  change (1000000 : UInt32) = UInt32.ofNat (exWireConfig.isnClock (1000 * 100) + exWireConfig.isnOffset net lp rp) at h1
  rw [hisn] at h1
  exact absurd h1 (by decide)

/-! ## SHLD-31 `RetainOutOfOrderOk` and `RetainOutOfOrderSendOk` -/

def m15OooKeep : Rx := mkRx 15 5005 1001 fAck 5001 (data := [1, 2]) (queued := [5005, 5006])
def m15OooDrop : Rx := mkRx 15 5005 1001 fAck 5001 (data := [1, 2]) (queued := [])
def m15OooFullBuf : Rx :=
  { m15OooDrop with d := { m15OooDrop.d with rcvWnd := 1 } }
def m15P1 : List Event := m1P0 ++ [.received m15OooKeep]
def m15AckHold : Tx :=
  { mkTx 16 1001 5001 fAck with
    loc := { (mkTx 16 1001 5001 fAck).loc with held := fun y => y == 5005 || y == 5006 } }
def m15AckDrop : Tx := mkTx 16 1001 5001 fAck

/-- **Positive:** Retaining in-window out-of-order bytes `[5005, 5006]` in
`queued` (and in `loc.held` on the next ACK), OR discarding when receive buffer
space `rcvWnd < 2` is insufficient (RFC 2018 §8), satisfies `RetainOutOfOrderOk`
and `RetainOutOfOrderSendOk`. -/
theorem claude_m15_pos :
    RetainOutOfOrderOk exWireConfig agreed m1P0 m15OooKeep ∧
    RetainOutOfOrderOk exWireConfig agreed m1P0 m15OooFullBuf ∧
    RetainOutOfOrderSendOk agreed m15P1 m15AckHold := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    have ha : receiveArrival agreed m1P0 (receiveState agreed m1P0) m15OooKeep =
        some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
      decide +kernel
    rw [ha]
    intro _ _ y hy
    exact hy
  · intro _
    have ha : receiveArrival agreed m1P0 (receiveState agreed m1P0) m15OooFullBuf =
        some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
      decide +kernel
    rw [ha]
    intro hle
    exact absurd hle (by decide)
  · unfold RetainOutOfOrderSendOk
    have hs : receiveState agreed m15P1 =
        some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
      decide +kernel
    rw [hs]
    intro _ y hy _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> decide +kernel

/-- **Negative:** Silently discarding out-of-order bytes when `rcvWnd = 65535`
violates `RetainOutOfOrderOk`, and dropping them on the next send violates
`RetainOutOfOrderSendOk`. -/
theorem claude_m15_neg :
    ¬ RetainOutOfOrderOk exWireConfig agreed m1P0 m15OooDrop ∧
    ¬ RetainOutOfOrderSendOk agreed m15P1 m15AckDrop := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h (by decide +kernel)
    have ha : receiveArrival agreed m1P0 (receiveState agreed m1P0) m15OooDrop =
        some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
      decide +kernel
    rw [ha] at h1
    have hm := h1 (by decide) (by decide) 5005 (by simp)
    simp [m15OooDrop, mkRx] at hm
  · unfold RetainOutOfOrderSendOk at h
    have hs : receiveState agreed m15P1 =
        some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
      decide +kernel
    rw [hs] at h
    have hm := h (by decide) 5005 (by simp) (by decide)
    simp [m15AckDrop, mkTx] at hm

def receiveWithLaterText : List Event :=
  [.sent openSyn, .received peerSynAck, .sent synAckAck,
   .received (mkRx 15 5005 1001 fAck 5001 (data := [1, 2]) (queued := [5005, 5006]))]

def unretainedEarlyFin : Rx :=
  mkRx 16 5003 1001 fAckFin 5001 (queued := [5005, 5006])

/-- An out-of-order FIN that is discarded leaves already held text eligible
for the reported receive queue. It neither advances nor completes the FIN. -/
theorem discardedFin_preserves_queued_text :
    ReceiveQueueOk agreed receiveWithLaterText unretainedEarlyFin ∧
    receiveState agreed (receiveWithLaterText ++ [.received unretainedEarlyFin]) =
      some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
  have arrived : receiveArrival agreed receiveWithLaterText
      (receiveState agreed receiveWithLaterText) unretainedEarlyFin =
      some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
    decide +kernel
  refine ⟨?_, by decide +kernel⟩
  unfold ReceiveQueueOk
  rw [arrived]
  exact fun _ member => member

/-- Discarding a FIN does not authorize reporting unrelated receive positions. -/
theorem discardedFin_rejects_invented_queued_text :
    ¬ ReceiveQueueOk agreed receiveWithLaterText
      { unretainedEarlyFin with d := { unretainedEarlyFin.d with queued := [5005, 5006, 5009] } } := by
  intro queue
  have arrived : receiveArrival agreed receiveWithLaterText
      (receiveState agreed receiveWithLaterText)
      { unretainedEarlyFin with d := { unretainedEarlyFin.d with queued := [5005, 5006, 5009] } } =
      some { next := 5001, queued := [5005, 5006], fin := none, finDone := false } := by
    decide +kernel
  unfold ReceiveQueueOk at queue
  rw [arrived] at queue
  have invented := queue 5009 (by decide)
  exact (by decide : (5009 : UInt32) ∉ [5005, 5006]) invented

/-- An in-order FIN still completes when the reported queue omits its
position. A retained out-of-order FIN still bounds the queued data. -/
theorem fin_advancement_and_retained_boundary :
    receiveState agreed
      (receiveWithLaterText ++ [.received (mkRx 16 5001 1001 fAckFin 5001)]) =
      some { next := 5002, queued := [], fin := some 5001, finDone := true } ∧
    receiveState agreed
      (receiveWithLaterText ++ [.received (mkRx 16 5003 1001 fAckFin 5001 (queued := [5003]))]) =
      some { next := 5001, queued := [5003], fin := some 5003, finDone := false } := by
  decide +kernel

def receiveWithQueuedFin : List Event :=
  receiveWithLaterText ++
    [.received (mkRx 16 5007 1001 fAckFin 5001 (queued := [5005, 5006, 5007]))]

def unretainedFinBeforeQueuedFin : Rx :=
  mkRx 17 5003 1001 fAckFin 5001 (queued := [5005, 5006, 5007])

/-- Discarding an earlier FIN preserves a FIN that was already queued. -/
theorem discardedFin_preserves_queued_fin :
    ReceiveQueueOk agreed receiveWithQueuedFin unretainedFinBeforeQueuedFin ∧
    receiveState agreed (receiveWithQueuedFin ++ [.received unretainedFinBeforeQueuedFin]) =
      some { next := 5001, queued := [5005, 5006, 5007], fin := some 5007, finDone := false } := by
  have arrived : receiveArrival agreed receiveWithQueuedFin
      (receiveState agreed receiveWithQueuedFin) unretainedFinBeforeQueuedFin =
      some { next := 5001, queued := [5005, 5006, 5007], fin := some 5007, finDone := false } := by
    decide +kernel
  refine ⟨?_, by decide +kernel⟩
  unfold ReceiveQueueOk
  rw [arrived]
  exact fun _ member => member

/-! ## `LossDetectedOk` + per-position recovery exemption in `RetransmitTimingOk` -/

def sackRecoverySyn : Tx := mkTx 1 1000 0 fSyn (opts := [.sackPermitted])

def c2D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2])
def c2D2 : Tx := mkTx 13 1003 5001 fAck (data := [3, 4])
def c2D3 : Tx := mkTx 14 1005 5001 fAck (data := [5, 6])
def c2D4 : Tx := mkTx 15 1007 5001 fAck (data := [7, 8])
def c2Dup1 : Rx := mkRx 20 5001 1001 fAck 5001 (opts := [.sack [⟨1003, 1004⟩]])
def c2Dup2 : Rx := mkRx 21 5001 1001 fAck 5001 (opts := [.sack [⟨1005, 1006⟩]])
def c2Dup3 : Rx := mkRx 22 5001 1001 fAck 5001 (opts := [.sack [⟨1007, 1008⟩]])
def c2Retx1 : Tx := mkTx 23 1001 5001 fAck (data := [1, 2])
def c2Retx1Again : Tx := mkTx 24 1001 5001 fAck (data := [1, 2])
def c2PartAck : Rx := mkRx 25 5001 1003 fAck 5001

def c2PeerSynAck : Rx :=
  mkRx 10 5000 1001 fSynAck 0 (opts := [.sackPermitted])

def c2Base : List (Entry Unit) :=
  [.sent sackRecoverySyn (sMore), .received c2PeerSynAck (rMore), .sent synAckAck (sMore),
   .sent c2D1 (sMore), .sent c2D2 (sMore), .sent c2D3 (sMore), .sent c2D4 (sMore)]

def c2PosTr : List (Entry Unit) :=
  c2Base ++
  [.received c2Dup1 (rMore), .received c2Dup2 (rMore), .received c2Dup3 (rMore),
   .lossDetected 22 1001, .sent c2Retx1 (sMore),
   .received c2PartAck (rMore), .lossDetected 25 1003]

def c2NegUnbacked : List (Entry Unit) := c2Base ++ [.lossDetected 16 1001]

def c2NegPostRto : List (Entry Unit) :=
  c2Base ++ [.timerExpired 1020, .received c2Dup1 (rMore), .received c2Dup2 (rMore),
             .received c2Dup3 (rMore), .lossDetected 1025 1001]

def c2NegDoubleRetx : List (Entry Unit) :=
  c2Base ++ [.received c2Dup1 (rMore), .received c2Dup2 (rMore), .received c2Dup3 (rMore),
             .lossDetected 22 1001, .sent c2Retx1 (sMore), .sent c2Retx1Again (sMore)]

/-- **Positive:** Evidence-backed `.lossDetected` (3 dup-ACKs + SACK `IsLost`
at 1001, then partial ACK at 1003 inside the episode) satisfies `LossDetectedOk`,
and the first recovery retransmission of 1001 satisfies `RetransmitTimingOk`. -/
theorem claude_c2_pos :
    sackIsLost agreed (c2PosTr.take 10) 1001 = true ∧
    LossDetectedOk agreed c2PosTr ∧
    RetransmitTimingOk rtoStd agreed (c2PosTr.take 12) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · unfold LossDetectedOk
    have hpre : prefixes c2PosTr =
        [([], .sent sackRecoverySyn (sMore)),
         (c2PosTr.take 1, .received c2PeerSynAck (rMore)),
         (c2PosTr.take 2, .sent synAckAck (sMore)),
         (c2PosTr.take 3, .sent c2D1 (sMore)),
         (c2PosTr.take 4, .sent c2D2 (sMore)),
         (c2PosTr.take 5, .sent c2D3 (sMore)),
         (c2PosTr.take 6, .sent c2D4 (sMore)),
         (c2PosTr.take 7, .received c2Dup1 (rMore)),
         (c2PosTr.take 8, .received c2Dup2 (rMore)),
         (c2PosTr.take 9, .received c2Dup3 (rMore)),
         (c2PosTr.take 10, .lossDetected 22 1001),
         (c2PosTr.take 11, .sent c2Retx1 (sMore)),
         (c2PosTr.take 12, .received c2PartAck (rMore)),
         (c2PosTr.take 13, .lossDetected 25 1003)] := rfl
    rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, ?_, trivial, trivial, ?_⟩
    · refine ⟨by decide +kernel, Or.inl (by decide +kernel), fun _ => by decide +kernel⟩
    · refine ⟨by decide +kernel, Or.inr (Or.inr ?_),
              fun h => absurd h (by decide +kernel)⟩
      rw [show lastTrigger (c2PosTr.take 13) = some (12, .received c2PartAck (rMore)) from rfl]
      decide +kernel
  · unfold RetransmitTimingOk
    have hpre : prefixes (c2PosTr.take 12) =
        [([], .sent sackRecoverySyn (sMore)),
         (c2PosTr.take 1, .received c2PeerSynAck (rMore)),
         (c2PosTr.take 2, .sent synAckAck (sMore)),
         (c2PosTr.take 3, .sent c2D1 (sMore)),
         (c2PosTr.take 4, .sent c2D2 (sMore)),
         (c2PosTr.take 5, .sent c2D3 (sMore)),
         (c2PosTr.take 6, .sent c2D4 (sMore)),
         (c2PosTr.take 7, .received c2Dup1 (rMore)),
         (c2PosTr.take 8, .received c2Dup2 (rMore)),
         (c2PosTr.take 9, .received c2Dup3 (rMore)),
         (c2PosTr.take 10, .lossDetected 22 1001),
         (c2PosTr.take 11, .sent c2Retx1 (sMore))] := rfl
    rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, trivial, ?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, ?_⟩
    · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
    · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
    · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
    · intro _ y hy
      have hocc : occupies c2D2.seg y = true := by
        unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
      have hnot := forall_occupies c2D2.seg
        (fun y => outstanding (sndState agreed (proj (c2PosTr.take 4))) y = false)
        (by decide +kernel) y hocc
      unfold retransmits at hy; rw [hnot] at hy; simp at hy
    · intro _ y hy
      have hocc : occupies c2D3.seg y = true := by
        unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
      have hnot := forall_occupies c2D3.seg
        (fun y => outstanding (sndState agreed (proj (c2PosTr.take 5))) y = false)
        (by decide +kernel) y hocc
      unfold retransmits at hy; rw [hnot] at hy; simp at hy
    · intro _ y hy
      have hocc : occupies c2D4.seg y = true := by
        unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
      have hnot := forall_occupies c2D4.seg
        (fun y => outstanding (sndState agreed (proj (c2PosTr.take 6))) y = false)
        (by decide +kernel) y hocc
      unfold retransmits at hy; rw [hnot] at hy; simp at hy
    · intro _ y hy
      have hocc : occupies c2Retx1.seg y = true := by
        unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
      obtain ⟨k, hk, rfl⟩ := inRange32_some hocc
      have hk2 : k < 2 := hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inr ⟨by decide +kernel, Or.inl (by decide +kernel)⟩⟩⟩
      · exact Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inr ⟨by decide +kernel, Or.inl (by decide +kernel)⟩⟩⟩

/-- **Negative:** (a) Fabricating `.lossDetected` with no dup-ACKs and no SACK
violates `LossDetectedOk`; (b) initiating a new loss episode after RTO before
`SND.UNA ≥ RecoveryPoint` violates `LossDetectedOk` (RFC 6675 §5.1);
(c) retransmitting the same position a second time in one episode without waiting
an RTO violates `RetransmitTimingOk`. -/
theorem claude_c2_neg :
    ¬ LossDetectedOk agreed c2NegUnbacked ∧
    ¬ LossDetectedOk agreed c2NegPostRto ∧
    ¬ RetransmitTimingOk rtoStd agreed c2NegDoubleRetx := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := h (c2Base, .lossDetected 16 1001) (mem_prefixes_last _ _)
    rcases h1.2.1 with ⟨_, evidence⟩ | ⟨hnoSack, _⟩ | ⟨hep, _, _⟩
    · exact absurd evidence (by decide +kernel)
    · exact absurd hnoSack (by decide +kernel)
    · exact absurd hep (by decide +kernel)
  · have h1 := h (c2NegPostRto.take 11, .lossDetected 1025 1001) (mem_prefixes_last _ _)
    have hrp := h1.2.2 (by decide +kernel)
    exact absurd hrp (by decide +kernel)
  · have h1 := h (c2NegDoubleRetx.take 12, .sent c2Retx1Again (sMore)) (mem_prefixes_last _ _)
    rcases h1 (by decide +kernel) 1001 (by decide +kernel) with
      ⟨_, ⟨hnot, _⟩ | ⟨_, j0, r0', m0, hj0, hg0, hep0, _⟩⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, tj, nj, hj, _⟩ |
      ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
    · exact absurd hnot (by decide +kernel)
    · -- no ACK was received while the episode was open
      have key : ∀ j, j < 12 →
          (match (c2NegDoubleRetx.take 12)[j]? with
            | some (.received _ _) => (lossEpisode agreed ((c2NegDoubleRetx.take 12).take j)).1.isSome
            | _ => false) = false := by decide +kernel
      have hj0' : j0 < 12 := hj0
      have hg0' : (c2NegDoubleRetx.take 12)[j0]? = some (.received r0' m0) := hg0
      have hep0' : (lossEpisode agreed ((c2NegDoubleRetx.take 12).take j0)).1.isSome = true := hep0
      have hk := key j0 hj0'
      rw [hg0'] at hk
      rw [hep0'] at hk
      cases hk
    · have hls' : lastSend rtoStd agreed (c2NegDoubleRetx.take 12) 1001 = some (23, 1000) := by
        decide +kernel
      rw [hls'] at hls
      cases hls
      revert hle
      decide +kernel
    · exact absurd hj (getElem?_ne_pathMtuReduced (by decide +kernel) _ _ _)
    · exact absurd hsa (by decide +kernel)
    · exact absurd hsr (by decide +kernel)
    · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-! ## Fresh log without OPEN cannot take SYN or become live -/

def m3FreshSyn : List (Entry Unit) := [.received c1Syn (rMore)]
def m3ReopenedSyn : List (Entry Unit) :=
  [.received { c1Syn with d := { c1Syn.d with reopen := true } } (rMore)]
def m3FreshSend : List (Entry Unit) := [.received c1Syn (rMore), .user 2 (.send [65] false true)]
def m3PassiveSyn : List (Entry Unit) := [.user 0 (.openPassive none), .received c1Syn (rMore)]

/-- **Negative (C1 regression):** A fresh log (`reopened = false`) with no
OPEN that takes a SYN is NOT live, rejects SEND under `UserCallsStateOk`, and
rejects the processed SYN under `SynRequiresOpenOk`. -/
theorem claude_m3_neg :
    connectionLive agreed m3FreshSyn = false ∧
    ¬ UserCallsStateOk agreed m3FreshSend ∧
    ¬ SynRequiresOpenOk agreed m3FreshSyn := by
  refine ⟨by decide +kernel, fun h => ?_, fun h => ?_⟩
  · have h1 := h (m3FreshSyn, .user 2 (.send [65] false true)) (mem_prefixes_last _ _)
    revert h1
    decide +kernel
  · have h1 := (h ([], .received c1Syn (rMore)) (by simp [m3FreshSyn, prefixes, prefixesAux])).1
    have h2 := h1 (by decide +kernel) rfl
    revert h2
    decide +kernel

/-- **Positive:** After `openPassive`, processing the SYN satisfies
`SynRequiresOpenOk` (with `reopened = false`), and an explicitly reopened
incarnation (`reopened = true`) satisfies `SynRequiresOpenOk` and `UserCallsStateOk`. -/
theorem claude_m3_pos :
    SynRequiresOpenOk agreed m3PassiveSyn ∧
    SynRequiresOpenOk agreed m3ReopenedSyn true ∧
    UserCallsStateOk agreed m3FreshSend true := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SynRequiresOpenOk
    simp only [m3PassiveSyn, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨trivial, ⟨fun _ _ => Or.inl (by decide +kernel), fun _ _ _ => ⟨rfl, rfl⟩⟩⟩
  · unfold SynRequiresOpenOk
    simp only [m3ReopenedSyn, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq]
    exact ⟨fun _ _ => Or.inr (Or.inl ⟨trivial, rfl⟩), fun _ _ _ => ⟨rfl, rfl⟩⟩
  · unfold UserCallsStateOk
    simp only [m3FreshSend, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨trivial, by decide +kernel⟩


end TcpProtoSpec.TcpAuditClaudeWitnesses
