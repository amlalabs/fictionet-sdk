import TcpProtoSpec.TcpAuditR3Witnesses

/-!
# Independent Audit (Claude, 2026-11-23): Positive and Negative Witnesses

Permanent machine-checked positive (RFC-valid scenario satisfying the fixed
rule) and negative (RFC-violating scenario proved `¬ SpecRule ...`) witnesses
for all 23 `rfc/tcp` findings (`C1`, `C2`, `M1`–`M5`, `M7`–`M15`, `m2`–`m8`),
explicitly converting Claude's `F1`, `F2`, `F3`, and `C1` counterexamples into
permanent regression witnesses.
-/

namespace TcpProtoSpec.TcpAuditClaudeWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-! ## Local Helpers -/

private theorem withPrefixAux_snoc (acc l : List Event) (e : Event) :
    withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

private theorem mem_withPrefix_last (l : List Event) (e : Event) :
    (l, e) ∈ withPrefix (l ++ [e]) := by
  simp [withPrefix, withPrefixAux_snoc]

private theorem prefixesAux_snoc {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

private theorem mem_prefixes_last {α : Type} (l : List α) (e : α) :
    (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_snoc]

private theorem inRange32_some {lo : UInt32} {n : Nat} {y : UInt32}
    (h : inRange32 lo n y = true) : ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

private theorem forall_occupies (s : Segment) (P : UInt32 → Prop)
    (h : ∀ k < s.segLen, P (s.header.seq + UInt32.ofNat k)) :
    ∀ y, occupies s y = true → P y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := inRange32_some hy
  exact h k hk

private theorem not_outstanding_of_eq (st : SndState) (h : st.una = st.nxt) (y : UInt32) :
    outstanding st y = false := by
  unfold outstanding
  rw [h, UInt32.sub_self]
  cases st.iss.isSome
  · rfl
  · show inRange32 st.nxt (0 : UInt32).toNat y = false
    cases h' : inRange32 st.nxt (0 : UInt32).toNat y
    · rfl
    · obtain ⟨k, hk, _⟩ := inRange32_some h'
      simp at hk

private theorem not_outstanding_of_none (st : SndState) (h : st.iss = none) (y : UInt32) :
    outstanding st y = false := by
  simp [outstanding, h]

private theorem retransmits_none (a : Agreed) (p : List Event) (s : Segment)
    (h : (sndState a p).iss = none ∨ (sndState a p).una = (sndState a p).nxt) (y : UInt32) :
    retransmits a p s y = false := by
  unfold retransmits
  rcases h with h | h
  · rw [not_outstanding_of_none _ h]; simp
  · rw [not_outstanding_of_eq _ h]; simp

/-! ## C1 (Claude F1): `<SYN,ACK>` retransmission after CLOSE in SYN-RECEIVED -/

def c1Syn : Rx := mkRx 1 5000 0 fSyn 0
def c1SynAck : Tx := mkTx 2 1000 5001 fSynAck
def c1Fin : Tx := mkTx 3 1001 5001 fAckFin
def c1SynAckRetx : Tx := mkTx 1003 1000 5001 fSynAck
def c1PeerAckSyn : Rx := mkRx 1005 5001 1001 fAck 5001

def c1P2 : List Event := [.received c1Syn, .sent c1SynAck, .sent c1Fin]
def c1P3 : List Event := c1P2 ++ [.received c1PeerAckSyn]

/-- **C1 Positive (F1 regression):** After passive SYN + `<SYN,ACK>` + `<FIN,ACK>`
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

/-- **C1 Negative:** Once our SYN IS acknowledged (`synAcked = true`), sending
`<SYN,ACK>` again is still forbidden by `SendRules`. -/
theorem claude_c1_neg :
    (sndState agreed c1P3).synAcked = true ∧
    ¬ SendRules exNet exWireConfig agreed c1P3 c1SynAckRetx := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h6 := h.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
  exact absurd h6.2.1 (by decide +kernel)

/-! ## M1 (Claude F2): `owedStep` clears owed replies on `.reset`/`.toListen`/`.reopen` -/

def m1Oow : Rx :=
  mkRx 15 4000 1001 fAck 5001 (action := .replyAck) (verdict := .outsideWindow) (inWindow := false)
def m1Rst : Rx := mkRx 16 5001 0 fRst 5001 (action := .reset)
def m1Silent : Rx := mkRx 16 5001 1001 fAck 5001 (action := .dropSilent)

def m1P0 : List Event := [.sent openSyn, .received peerSynAck, .sent synAckAck]
def m1P1 : List Event := m1P0 ++ [.received m1Oow]
def m1Tr : List Event := m1P1 ++ [.received m1Rst]
def m1TrStillOwed : List Event := m1P1 ++ [.received m1Silent]

/-- **M1 Positive (F2 regression):** When an exact `<RST>` arrives while an ACK
reply is owed, `owedReplies` is flushed to `[]` and `ended = true`, so the log
can finish cleanly (RFC 9293 §3.10.7.4). -/
theorem claude_m1_pos :
    ActionOk exWireConfig agreed m1P0 m1Oow ∧
    ActionOk exWireConfig agreed m1P1 m1Rst ∧
    owedReplies agreed m1Tr = [] ∧
    ended m1Tr = true := by
  decide +kernel

/-- **M1 Negative:** A non-terminating arrival (`.dropSilent`) does NOT flush an
owed reply, so `owedReplies ≠ []` remains unfulfilled. -/
theorem claude_m1_neg :
    owedReplies agreed m1TrStillOwed = [.ack 5001] ∧
    ¬ (owedReplies agreed m1TrStillOwed = []) := by
  decide +kernel

/-! ## M2 (Claude F3): `effectiveRcvWnd` closes RFC 5961 bypass + `RecvWindowKeptOk` (SHLD-14) -/

def cfg5961 : LocalConfig := { exWireConfig with rfc5961Rst := true, ackThrottle := false }
def m2RstNarrowDrop : Rx :=
  { mkRx 16 5101 0 fRst 5001 (action := .dropSilent) with
    d := { (mkRx 16 5101 0 fRst 5001 (action := .dropSilent)).d with rcvWnd := 0 } }
def m2RstNarrowChallenge : Rx :=
  { m2RstNarrowDrop with d := { m2RstNarrowDrop.d with action := .replyAck } }
def m2RstFullChallenge : Rx := mkRx 16 5101 0 fRst 5001 (action := .replyAck)

/-- **M2 Negative (F3 regression):** Declaring `d.rcvWnd = 0` when the last ACK
announced `(5001, 65535)` no longer allows silently dropping an in-window RST at
5101 (MUST layer `ActionOk`), AND violates `RecvWindowKeptOk` (SHLD-14). -/
theorem claude_m2_neg :
    sentAcks agreed m1P0 = [(5001, 65535)] ∧
    effectiveRcvWnd agreed m1P0 m2RstNarrowDrop = 65535 ∧
    ¬ ActionOk cfg5961 agreed m1P0 m2RstNarrowDrop ∧
    ¬ RecvWindowKeptOk agreed m1P0 m2RstNarrowDrop := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have h1 := h (by decide +kernel) (5001, 65535) (by decide +kernel) (5001, 65535)
    (by decide +kernel) (by decide +kernel)
  revert h1
  decide +kernel

/-- **M2 Positive:** Sending the challenge ACK (`.replyAck`) with the retained
announced window satisfies both `ActionOk` (MUST) and `RecvWindowKeptOk` (SHLD-14). -/
theorem claude_m2_pos :
    ActionOk cfg5961 agreed m1P0 m2RstNarrowChallenge ∧
    ActionOk cfg5961 agreed m1P0 m2RstFullChallenge ∧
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

/-! ## M4: `IsnKeyedOk` requires genuine dependence on connection-id (RFC 6528 §3) -/

/-- **M4 Positive:** `exWireCfgOf` depends on both the secret and the connection
4-tuple `(net, lp, rp)` and satisfies `IsnKeyedOk`. -/
theorem claude_m4_pos : IsnKeyedOk exWireCfgOf := exWireKeyed

/-- **M4 Negative:** An `F()` that depends only on `secret` and ignores `(net, lp, rp)`
is now REJECTED by `IsnKeyedOk`. -/
theorem claude_m4_neg :
    ¬ IsnKeyedOk (fun (s : Nat) => { exWireConfig with isnOffset := fun _ _ _ => s % 2 ^ 32 }) := by
  rintro ⟨_, _, ⟨_, _, _, _, _, _, _, _, hne⟩⟩
  exact hne rfl

/-! ## M5: `SendOk` allows fast-connection TIME-WAIT reopen ISS; SHLD-1 in `IsnFormulaOk` -/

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

/-- **M5 Positive:** On a reopened incarnation where `ISN = M + F` would be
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

/-- **M5 Negative:** Deviating from `M + F` is still rejected by `IsnFormulaOk`
in the Recommended (SHLD-1) layer. -/
theorem claude_m5_neg :
    ¬ IsnFormulaOk net exWireConfig agreed m5ReopenP0 m5FastSynTx := by
  intro h
  have h1 := (h (by decide +kernel) (by decide +kernel)).2
  have hisn : UInt32.ofNat (exWireConfig.isnClock 100 + exWireConfig.isnOffset net lp rp) = 25750 := by
    have h0 : exWireOffset 0 exNet 12345 80 = 0 := exWireOffset_zero _ _ _
    change UInt32.ofNat (100 * 250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80) +
      exWireOffset 0 exNet 12345 80) = 25750
    rw [h0]
    decide
  change (1000000 : UInt32) = UInt32.ofNat (exWireConfig.isnClock 100 + exWireConfig.isnOffset net lp rp) at h1
  rw [hisn] at h1
  exact absurd h1 (by decide)

/-! ## M15: SHLD-31 `RetainOutOfOrderOk` and `RetainOutOfOrderSendOk` -/

def m15OooKeep : Rx := mkRx 15 5005 1001 fAck 5001 (data := [1, 2]) (queued := [5005, 5006])
def m15OooDrop : Rx := mkRx 15 5005 1001 fAck 5001 (data := [1, 2]) (queued := [])
def m15OooFullBuf : Rx :=
  { m15OooDrop with d := { m15OooDrop.d with rcvWnd := 1 } }
def m15P1 : List Event := m1P0 ++ [.received m15OooKeep]
def m15AckHold : Tx :=
  { mkTx 16 1001 5001 fAck with
    loc := { (mkTx 16 1001 5001 fAck).loc with held := fun y => y == 5005 || y == 5006 } }
def m15AckDrop : Tx := mkTx 16 1001 5001 fAck

/-- **M15 Positive:** Retaining in-window out-of-order bytes `[5005, 5006]` in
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

/-- **M15 Negative:** Silently discarding out-of-order bytes when `rcvWnd = 65535`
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

private def receiveWithLaterText : List Event :=
  [.sent openSyn, .received peerSynAck, .sent synAckAck,
   .received (mkRx 15 5005 1001 fAck 5001 (data := [1, 2]) (queued := [5005, 5006]))]

private def unretainedEarlyFin : Rx :=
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

private def receiveWithQueuedFin : List Event :=
  receiveWithLaterText ++
    [.received (mkRx 16 5007 1001 fAckFin 5001 (queued := [5005, 5006, 5007]))]

private def unretainedFinBeforeQueuedFin : Rx :=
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

#print axioms discardedFin_preserves_queued_text
#print axioms discardedFin_rejects_invented_queued_text
#print axioms fin_advancement_and_retained_boundary
#print axioms discardedFin_preserves_queued_fin

/-! ## C2: `LossDetectedOk` + per-position recovery exemption in `RetransmitTimingOk` -/

private def sackRecoverySyn : Tx := mkTx 1 1000 0 fSyn (opts := [.sackPermitted])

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

/-- **C2 Positive:** Evidence-backed `.lossDetected` (3 dup-ACKs + SACK `IsLost`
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

/-- **C2 Negative:** (a) Fabricating `.lossDetected` with no dup-ACKs and no SACK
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
      ⟨hsa, _⟩ | ⟨gk, gt, _, hgk, _⟩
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
    · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-! ## M3 (Claude C1 check): Fresh log without OPEN cannot take SYN or become live -/

def m3FreshSyn : List (Entry Unit) := [.received c1Syn (rMore)]
def m3FreshSend : List (Entry Unit) := [.received c1Syn (rMore), .user 2 (.send [65] false true)]
def m3PassiveSyn : List (Entry Unit) := [.user 0 (.openPassive none), .received c1Syn (rMore)]

/-- **M3 Negative (C1 regression):** A fresh log (`reopened = false`) with no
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

/-- **M3 Positive:** After `openPassive`, processing the SYN satisfies
`SynRequiresOpenOk` (with `reopened = false`), and an explicitly reopened
incarnation (`reopened = true`) satisfies `SynRequiresOpenOk` and `UserCallsStateOk`. -/
theorem claude_m3_pos :
    SynRequiresOpenOk agreed m3PassiveSyn ∧
    SynRequiresOpenOk agreed m3FreshSyn true ∧
    UserCallsStateOk agreed m3FreshSend true := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SynRequiresOpenOk
    simp only [m3PassiveSyn, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨trivial, ⟨fun _ _ => Or.inl (by decide +kernel), fun _ _ _ => rfl⟩⟩
  · unfold SynRequiresOpenOk
    simp only [m3FreshSyn, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq]
    exact ⟨fun _ _ => Or.inr (Or.inl ⟨trivial, rfl⟩), fun _ _ _ => rfl⟩
  · unfold UserCallsStateOk
    simp only [m3FreshSend, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨trivial, by decide +kernel⟩

/-! ## M7: `EcnResponseOk` (MUST) vs `EcnNoIncreaseOk` (Recommended) with fast-recovery inflation -/

def m7D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2]) (ect := true)
def m7Dup1 : Rx := mkRx 20 5001 1001 fAck 5001
def m7Dup2 : Rx := mkRx 21 5001 1001 fAck 5001
def m7Dup3 : Rx := mkRx 22 5001 1001 fAck 5001
def m7Dup4Ece : Rx := mkRx 23 5001 1001 fAckEce 5001
def m7AckEce : Rx := mkRx 20 5001 1003 fAckEce 5001

def m7CwndInit : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def m7CwndRec : CongestionVars := { cwnd := 7300, ssthresh := 2920, smss := 1460 }
def m7CwndInf : CongestionVars := { cwnd := 8760, ssthresh := 2920, smss := 1460 }
def m7CwndGrow : CongestionVars := { cwnd := 5840, ssthresh := 65535, smss := 1460 }

private def recoveryAdvance : Rx := mkRx 19 5001 1002 fAck 5001
private def recoveryDup (t : Nat) : Rx := mkRx t 5001 1002 fAck 5001
private def recoveryDupEce : Rx := mkRx 23 5001 1002 fAckEce 5001

def m7PosTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m7CwndInit, .sent m7D1 (sMore), .received recoveryAdvance rMore,
   .received (recoveryDup 20) rMore, .received (recoveryDup 21) rMore,
   .received (recoveryDup 22) rMore, .congestion 22 m7CwndRec,
   .received recoveryDupEce rMore, .congestion 23 m7CwndInf]

def m7NegTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m7CwndInit, .sent m7D1 (sMore),
   .received m7AckEce (rMore),
   .congestion 20 m7CwndGrow]

/-- **M7 Positive:** In fast recovery, the 4th duplicate ACK carrying `ECE = 1`
inflating `cwnd` by `SMSS` (RFC 5681 §3.2 step 4) is allowed by BOTH
`EcnResponseOk` (MUST) AND `EcnNoIncreaseOk` (Recommended). -/
theorem claude_m7_pos :
    EcnResponseOk agreed m7PosTr ∧ EcnNoIncreaseOk agreed m7PosTr := by
  refine ⟨?_, ?_⟩
  · intro i x m pc hi _ hece hest _ _ _ j s n hj hs
    have hlti : i < 12 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
                 i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m7PosTr] at hi; try cases hi)
    · exact absurd hest (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · have hltj : j < 12 := (List.getElem?_eq_some_iff.1 hs).1
      obtain rfl : j = 11 := by omega
      cases hs
  · intro i x m pc hi _ hece hest _ _ hnotRec
    have hlti : i < 12 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
                 i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m7PosTr] at hi; try cases hi)
    · exact absurd hest (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · exact absurd hece (by decide +kernel)
    · have hrec := (hnotRec (by decide +kernel)).1
      exact absurd hrec (by decide +kernel)

/-- **M7 Negative:** Outside fast recovery, increasing `cwnd` in response to an
`ECE = 1` ACK violates `EcnNoIncreaseOk` (RFC 3168 §6.1.2 SHOULD NOT). -/
theorem claude_m7_neg : ¬ EcnNoIncreaseOk agreed m7NegTr := by
  intro h
  have h1 := h 5 m7AckEce rMore m7CwndInit rfl rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun hd => absurd hd (by decide +kernel))
    6 20 m7CwndGrow (by omega) (by decide +kernel) rfl
  revert h1
  decide +kernel

/-! ## M8: Idle ECN timer expiry does not force `ssthresh = 2 * SMSS` -/

def m8CwndHighSst : CongestionVars := { cwnd := 1460, ssthresh := 20000, smss := 1460 }
def m8D2 : Tx := mkTx 1021 1005 5001 fAckCwr (data := [5, 6, 7, 8]) (ect := true)

def m8PosTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m8CwndHighSst, .sent r3c8D1 (sMore),
   .received r3c8EceAll (rMore),
   .timerExpired 1020,
   .congestion 1020 m8CwndHighSst,
   .sent m8D2 (sMore)]

def m8NegTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 m8CwndHighSst, .sent r3c8D1 (sMore),
   .timerExpired 1020,
   .congestion 1020 m8CwndHighSst]

/-- **M8 Positive:** After an ECN timer expiry with nothing outstanding
(`earliestOutstanding = none`), keeping `ssthresh = 20000` satisfies
`CongestionStepOk` and `CongestionRecordsOk`. -/
theorem claude_m8_pos :
    earliestOutstanding agreed (proj (m8PosTr.take 6)) = none ∧
    CongestionStepOk agreed (m8PosTr.take 7) (some m8CwndHighSst) m8CwndHighSst ∧
    CongestionRecordsOk exWireConfig rtoStd net agreed m8PosTr := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CongestionStepOk
    rw [show lastTrigger (m8PosTr.take 7) = some (6, .timerExpired 1020) from rfl]
    dsimp only
    decide +kernel
  · have hpre : prefixes m8PosTr =
        [([], .sent ecnSyn (sMore)),
         (m8PosTr.take 1, .received ecnSynAck (rMore)),
         (m8PosTr.take 2, .sent ecnAck (sMore)),
         (m8PosTr.take 3, .congestion 11 m8CwndHighSst),
         (m8PosTr.take 4, .sent r3c8D1 (sMore)),
         (m8PosTr.take 5, .received r3c8EceAll (rMore)),
         (m8PosTr.take 6, .timerExpired 1020),
         (m8PosTr.take 7, .congestion 1020 m8CwndHighSst),
         (m8PosTr.take 8, .sent m8D2 (sMore))] := rfl
    rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨trivial, trivial, trivial, ?_, trivial, trivial, trivial, ?_, trivial⟩
    · refine ⟨?_, by decide +kernel⟩
      unfold CongestionStepOk
      rw [show congestionNow (m8PosTr.take 3) = none from rfl]
      decide +kernel
    · refine ⟨?_, by decide +kernel⟩
      unfold CongestionStepOk
      rw [show congestionNow (m8PosTr.take 7) = some m8CwndHighSst from rfl,
          show lastTrigger (m8PosTr.take 7) = some (6, .timerExpired 1020) from rfl]
      dsimp only
      decide +kernel
  · intro i t hi _ _ hout
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m8PosTr] at hi; try cases hi)
    exact absurd (by decide +kernel) hout
  · intro i x m hi _ hrec
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m8PosTr] at hi; try cases hi)
    · exact absurd hrec (by decide +kernel)
    · exact absurd hrec (by decide +kernel)
  · intro i t n hi
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m8PosTr] at hi; cases hi)

/-- **M8 Negative:** When data IS outstanding at `.timerExpired`, keeping
`ssthresh = 20000` (> `lossThreshold 4 1460 = 2920`) violates `CongestionStepOk`. -/
theorem claude_m8_neg :
    ¬ CongestionStepOk agreed (m8NegTr.take 6) (some m8CwndHighSst) m8CwndHighSst := by
  unfold CongestionStepOk
  rw [show lastTrigger (m8NegTr.take 6) = some (5, .timerExpired 1020) from rfl]
  dsimp only
  decide +kernel

/-! ## M9: `TimerManagedOk` (a) & (b) disqualifiers + `EceTimerOk` early expiry ban -/

def m9D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2])
def m9Ack1 : Rx := mkRx 20 5001 1003 fAck 5001
def m9D2 : Tx := mkTx 5000 1003 5001 fAck (data := [3, 4])

def m9NegBranchA : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .sent m9D1 (sMore), .received m9Ack1 (rMore), .sent m9D2 (sMore),
   .timerExpired 5100]

def m9PosBranchA : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .sent m9D1 (sMore), .received m9Ack1 (rMore), .sent m9D2 (sMore),
   .timerExpired 6000]

def m9EceAck0 : Rx := mkRx 20 5001 1003 fAckEce 5001
def m9AdvAck600 : Rx := mkRx 620 5001 1005 fAck 5001

def m9NegBranchB : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 r3c3CwndOne, .sent r3c8D1 (sMore),
   .received m9EceAck0 (rMore),
   .received m9AdvAck600 (rMore),
   .timerExpired 1020]

def m9NegEceEarly : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 11 r3c3CwndOne, .sent r3c8D1 (sMore),
   .received r3c8EceAll (rMore),
   .timerExpired 500]

/-- **M9 Positive:** Expiry at `t = 6000 ≥ 5000 + 1000` after timer-starting
`.sent m9D2` at `t = 5000` satisfies `TimerManagedOk`, and `r3c8PosTr` satisfies
both clauses of `EceTimerOk`. -/
theorem claude_m9_pos :
    TimerManagedOk rtoStd agreed m9PosBranchA ∧
    EceTimerOk rtoStd agreed r3c8PosTr := by
  refine ⟨⟨?_, ?_⟩, r3_c8_pos.2.1⟩
  · intro i t hi
    have hlti : i < 7 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m9PosBranchA] at hi; try cases hi)
    left
    refine ⟨by decide +kernel, 5, .sent m9D2 (sMore), by omega, rfl, by decide +kernel,
      fun j hj1 hj2 => by omega, by decide +kernel⟩
  · intro i j t x m hij hi hj
    have hlti : i < 7 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m9PosBranchA] at hi; try cases hi)
    have hltj : j < 7 := (List.getElem?_eq_some_iff.1 hj).1
    omega

/-- **M9 Negative:** (a) Early expiry at 5100 after timer-starting `.sent` at 5000
violates `TimerManagedOk` branch (a); (b) early expiry at 1020 after an advancing
ACK at 620 violates `TimerManagedOk` branch (b); (c) early `.timerExpired 500`
after an `ECE = 1` ACK at `t = 20` with `cwnd = SMSS` violates `EceTimerOk` (MUST). -/
theorem claude_m9_neg :
    ¬ TimerManagedOk rtoStd agreed m9NegBranchA ∧
    ¬ TimerManagedOk rtoStd agreed m9NegBranchB ∧
    ¬ EceTimerOk rtoStd agreed m9NegEceEarly := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h.1 6 5100 rfl with ⟨_, k, e, hki, hk, hqual, hdisq, htime⟩ | ⟨k, x, m, c, hki, hk, _, hece, _⟩
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [m9NegBranchA] at hk; cases hk)
      · exact absurd (hdisq 5 (by omega) (by omega) (.sent m9D2 (sMore)) rfl) (by decide +kernel)
      · exact absurd (hdisq 5 (by omega) (by omega) (.sent m9D2 (sMore)) rfl) (by decide +kernel)
      · exact absurd hqual (by decide +kernel)
      · exact absurd (hdisq 5 (by omega) (by omega) (.sent m9D2 (sMore)) rfl) (by decide +kernel)
      · exact absurd (hdisq 5 (by omega) (by omega) (.sent m9D2 (sMore)) rfl) (by decide +kernel)
      · exact absurd htime (by decide +kernel)
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [m9NegBranchA] at hk; try cases hk)
      · exact absurd hece (by decide +kernel)
      · exact absurd hece (by decide +kernel)
  · rcases h.1 7 1020 rfl with ⟨hout, _⟩ | ⟨k, x, m, c, hki, hk, _, hece, hecn, _, _, hdisq, _⟩
    · exact absurd (by decide +kernel) hout
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [m9NegBranchB] at hk; try cases hk)
      · exact absurd hecn (by decide +kernel)
      · exact absurd (hdisq 6 (by omega) (by omega) (.received m9AdvAck600 (rMore)) rfl) (by decide +kernel)
      · exact absurd hece (by decide +kernel)
  · have h2 := h.2 5 r3c8EceAll rMore rfl rfl rfl (by decide +kernel) (by decide +kernel) r3c3CwndOne
      (by decide +kernel) (by decide +kernel) 6 500 (by omega) rfl (fun j hj1 hj2 _ _ => by omega)
    revert h2
    decide +kernel

/-! ## M10: `UserTimeoutOk` and `Report.userTimeout` (RFC 9293 §3.10.8) -/

def m10PosTr : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 10000)),
   .sent openSyn (sMore),
   .timerExpired 15000,
   .wire (.closed 15000 .timeout),
   .report 15000 .userTimeout]

def m10NegRetxTr : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 10000)),
   .sent openSyn (sMore),
   .timerExpired 15000,
   .sent { openSyn with t := 15000 } (sMore)]

def m10NegNoReportTr : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 10000)),
   .sent openSyn (sMore),
   .timerExpired 15000,
   .wire (.closed 15000 .timeout),
   .report 15000 .aborted]

/-- **M10 Positive:** Once user timeout elapses (`1 + 10000 ≤ 15000`), aborting
immediately with `.wire (.closed 15000 .timeout)` and signaling
`Report.userTimeout` satisfies `UserTimeoutOk` and `ReportSoundOk`. -/
theorem claude_m10_pos :
    UserTimeoutOk agreed m10PosTr ∧ ReportSoundOk ecfg agreed m10PosTr := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i t hi _
    have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m10PosTr] at hi; try cases hi)
    refine ⟨fun _ => ⟨3, 15000, by decide +kernel, rfl, fun j hj1 hj2 => by omega⟩,
            fun _ => ⟨4, 15000, by decide +kernel, rfl⟩⟩
  · intro i t hi _ _
    have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m10PosTr] at hi; try cases hi)
    exact ⟨4, 15000, rfl, Or.inl (by decide +kernel)⟩
  · intro i t r hi
    have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m10PosTr] at hi; try cases hi)
    exact Or.inl ⟨2, 15000, by decide +kernel, rfl, by decide +kernel⟩

/-- **M10 Negative:** Retransmitting instead of closing after user timeout expiry
violates `UserTimeoutOk`, and emitting `.aborted` instead of `.userTimeout` also
violates `UserTimeoutOk`. -/
theorem claude_m10_neg :
    ¬ UserTimeoutOk agreed m10NegRetxTr ∧
    ¬ UserTimeoutOk agreed m10NegNoReportTr := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, t', _, hkc, _⟩ := (h.1 2 15000 rfl (by decide +kernel)).1 (by decide)
    have hltk : k < 4 := (List.getElem?_eq_some_iff.1 hkc).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> cases hkc
  · obtain ⟨k, t', _, hkr⟩ := (h.1 2 15000 rfl (by decide +kernel)).2 (by decide)
    have hltk : k < 5 := (List.getElem?_eq_some_iff.1 hkr).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> cases hkr

/-! ## M11: `ReportSoundOk` reverse soundness for upward reports -/

def m11NegAborted : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .wire (.closed 50 .timeWaitDone), .report 50 .aborted]

def m11NegUrgent : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .report 15 (.urgent 4)]

def m11NegExcessive : List (Entry Unit) :=
  [.sent openSyn (sMore), .report 5 .excessiveRetransmission]

def m11PosTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .wire (.closed 50 .timeWaitDone), .report 50 .closedNormally]

/-- **M11 Positive:** `.report 50 .closedNormally` right after `.wire (.closed 50 .timeWaitDone)`
satisfies `ReportSoundOk`. -/
theorem claude_m11_pos : ReportSoundOk ecfg agreed m11PosTr := by
  intro i t r hi
  have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11PosTr] at hi; try cases hi)
  exact ⟨3, 50, .timeWaitDone, by decide +kernel, rfl, Or.inr rfl⟩

/-- **M11 Negative:** Spurious `.aborted` after a normal close, spurious `.urgent 4`
with no urgent segment, and spurious `.excessiveRetransmission` before R1 is
reached are all rejected by `ReportSoundOk`. -/
theorem claude_m11_neg :
    ¬ ReportSoundOk ecfg agreed m11NegAborted ∧
    ¬ ReportSoundOk ecfg agreed m11NegUrgent ∧
    ¬ ReportSoundOk ecfg agreed m11NegExcessive := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h 4 50 .aborted rfl with
      ⟨j, x, m, _, hj, ha⟩ | ⟨j, tc, _, hj⟩ | ⟨j, tc, _, hj⟩ | ⟨j, tu, _, hj⟩ | ⟨j, trc, _, hj⟩
    · have hltj : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11NegAborted] at hj; try cases hj)
      exact absurd ha (by decide +kernel)
    · have hltj : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11NegAborted] at hj; cases hj)
    · have hltj : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11NegAborted] at hj; cases hj)
    · have hltj : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11NegAborted] at hj; cases hj)
    · have hltj : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11NegAborted] at hj; cases hj)
  · obtain ⟨j, x, m, _, hre, hj, _, _, _, uOff, hu, _⟩ := h 3 15 (.urgent 4) rfl
    have hltj : j < 4 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with
      rfl | rfl | rfl | rfl <;> (dsimp only [m11NegUrgent] at hj; try cases hj)
    have hre1 : reactionEnd m11NegUrgent 1 = 2 := by decide +kernel
    omega
  · obtain ⟨y, hout, hreach, _⟩ := h 1 5 .excessiveRetransmission rfl
    have hst : sndState agreed (proj (m11NegExcessive.take 1)) =
        { iss := some 1000, nxt := 1001, una := 1000, synAcked := false, wnd := none, maxWnd := 0 } := by
      decide +kernel
    have equal : y = 1000 := by
      rcases hout with wire | waiting
      · rw [hst] at wire
        have hocc : inRange32 1000 1 y = true := by simpa [outstanding] using wire
        obtain ⟨k, hk, rfl⟩ := inRange32_some hocc
        obtain rfl : k = 0 := by omega
        rfl
      · have position : earliestRtoPosition agreed (m11NegExcessive.take 1) = some 1000 := by
          decide +kernel
        exact Option.some.inj (waiting.symm.trans position)
    subst y
    exact absurd hreach (by decide +kernel)

/-! ## M12 & m3: `IcmpRecommendedOk` PMTUD check (not PAWS) and `reportsOn` guard -/

def m12FragDf : IcmpError Unit :=
  { mkIcmp false 3 4 (some 1000) with
    originalHeader := [0x45, 0, 0, 40, 0, 0, 0x40, 0, 64, 6, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2] }
def m12FragNoDf : IcmpError Unit := mkIcmp false 3 4 (some 1000)
def m12SoftInFlight : IcmpError Unit := mkIcmp false 3 1 (some 1000)

def m12PosNoPawsTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .icmp 5 m12FragDf, .user 6 .status]

def m12NegNoPmtudTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .icmp 5 m12FragNoDf, .user 6 .status]

def m3PosReportsOffTr : List (Entry Unit) :=
  [.user 0 (.setReports false), .sent openSyn (sMore), .icmp 5 m12SoftInFlight, .user 6 .status]

def m3NegReportsOnTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .icmp 5 m12SoftInFlight, .user 6 .status]

def agreedNoPaws : Agreed := { agreed with pawsEnabled := false }

/-- **M12 Positive:** With PAWS OFF (`agreedNoPaws.pawsEnabled = false`), IPv4 Type 3
Code 4 with DF=1 in the quoted IPv4 header (`pmtudActive = true`) is treated as
a soft error and does NOT force abort under `IcmpRecommendedOk`. -/
theorem claude_m12_pos :
    agreedNoPaws.pawsEnabled = false ∧
    pmtudActive (m12PosNoPawsTr.take 1) m12FragDf = true ∧
    IcmpRecommendedOk ecfg agreedNoPaws m12PosNoPawsTr := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  intro i t e hi _ _
  have hlti : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> try cases hi
  exact ⟨fun hs _ => absurd hs (by decide +kernel), fun _ hn => absurd hn (by decide +kernel)⟩

/-- **M12 Negative:** When PMTUD is NOT active (`pmtudActive = false`, even with
`agreedTs.pawsEnabled = true`), failing to abort on IPv4 Type 3 Code 4 violates
`IcmpRecommendedOk`. -/
theorem claude_m12_neg :
    ¬ IcmpRecommendedOk ecfg agreedTs m12NegNoPmtudTr := by
  intro h
  have h2 := (h 1 5 m12FragNoDf rfl (by decide) (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel)
  rw [show established agreedTs (proj (m12NegNoPmtudTr.take 1)) = false from by decide +kernel] at h2
  simp only [↓reduceIte] at h2
  rcases h2 with ⟨_, hc⟩ | ⟨_, _, hc, _⟩ | ⟨_, _, hs, _⟩
  · cases hc
  · cases hc
  · cases hs

/-- **m3 Positive:** When `reportsOn = false` (`setReports false`), omitting the
soft ICMP report satisfies `IcmpRecommendedOk`. -/
theorem claude_m3_minor_pos : IcmpRecommendedOk ecfg agreed m3PosReportsOffTr := by
  intro i t e hi _ _
  have hlti : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> try cases hi
  exact ⟨fun _ hrep => absurd hrep (by decide +kernel), fun hh _ => absurd hh (by decide +kernel)⟩

/-- **m3 Negative:** When `reportsOn = true`, omitting the soft ICMP report
violates `IcmpRecommendedOk`. -/
theorem claude_m3_minor_neg : ¬ IcmpRecommendedOk ecfg agreed m3NegReportsOnTr := by
  intro h
  obtain ⟨_, hr⟩ := (h 1 5 m12SoftInFlight rfl (by decide) (by decide +kernel)).1
    (by decide +kernel) (by decide +kernel)
  cases hr

/-! ## M13: Answered zero-window probes do not accumulate toward R2 -/

def ecfgR2Count3 : EndpointConfig :=
  { ecfg with r1 := .count 2, r2 := some (.count 3) }

def m13Probe5 : Tx := mkTx 31040 1001 5001 fAck (data := [65])

def m13PosTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .received r3m7PeerZero (rMore),
   .sent r3m7Probe1 (sMore), .received r3m7ZAck1 (rMore),
   .sent r3m7Probe2 (sMore), .received r3m7ZAck2 (rMore),
   .sent r3m7Probe3 (sMore), .received r3m7ZAck3 (rMore),
   .sent r3m7Probe4 (sMore), -- 4th probe, its ACK is lost!
   .sent m13Probe5 (sMore)] -- 5th probe still allowed (< 3 unanswered!)

def m13NegTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .received r3m7PeerZero (rMore),
   .sent r3m7Probe1 (sMore),
   .sent r3m7Probe2 (sMore),
   .sent r3m7Probe3 (sMore),
   .sent r3m7Probe4 (sMore)] -- 4th consecutive UNANSWERED probe violates r2 = count 3!

/-- **M13 Positive:** After 3 answered probes and 1 lost probe ACK,
`effectiveTransmissions` counts only the 1 unanswered probe (`1 < 3`), so the
next probe is ALLOWED under `R2Ok` (RFC 9293 §3.8.6.1 MUST-37). -/
theorem claude_m13_pos :
    (effectiveTransmissions agreed (m13PosTr.take 11) 1001).1 = 1 ∧
    R2Ok ecfgR2Count3 agreed m13PosTr := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro j z n hz _ y hoz hout _ r2 hr2
    have hltj : j < 12 := (List.getElem?_eq_some_iff.1 hz).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
                 j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [m13PosTr] at hz; try cases hz)
    · rw [not_outstanding_of_none _ (by decide +kernel)] at hout; cases hout
    · rw [not_outstanding_of_eq _ (by decide +kernel)] at hout; cases hout
    · rw [not_outstanding_of_eq _ (by decide +kernel)] at hout; cases hout
    · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
      obtain rfl : k = 0 := by have : r3m7Probe2.seg.segLen = 1 := rfl; omega
      exact Or.inr (by decide +kernel)
    · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
      obtain rfl : k = 0 := by have : r3m7Probe3.seg.segLen = 1 := rfl; omega
      exact Or.inr (by decide +kernel)
    · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
      obtain rfl : k = 0 := by have : r3m7Probe4.seg.segLen = 1 := rfl; omega
      exact Or.inr (by decide +kernel)
    · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
      obtain rfl : k = 0 := by have : m13Probe5.seg.segLen = 1 := rfl; omega
      have hth : (thresholds ecfgR2Count3 agreed (m13PosTr.take 11) (m13Probe5.seg.header.seq + UInt32.ofNat 0)).2 =
          some (.count 3) := by decide +kernel
      rw [hth] at hr2; cases hr2
      exact Or.inl (by decide +kernel)
  · intro i t hi
    have hlti : i < 12 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hi

/-- **M13 Negative:** 3 consecutive UNANSWERED probes reach `r2 = .count 3`, so
sending a 4th unanswered probe violates `R2Ok`. -/
theorem claude_m13_neg : ¬ R2Ok ecfgR2Count3 agreed m13NegTr := by
  intro h
  rcases h.1 7 r3m7Probe4 sMore rfl (by decide +kernel) 1001 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (.count 3) (by decide +kernel) with hlt | hans
  · exact absurd hlt (by decide +kernel)
  · exact absurd hans (by decide +kernel)

/-! ## M14: `inRecovery` / `CongestionStepOk` with `.lossDetected` before `.congestion` -/

def m14Tr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .congestion 11 m7CwndInit, .sent c2D1 (sMore), .received recoveryAdvance rMore,
   .received (recoveryDup 20) rMore, .received (recoveryDup 21) rMore,
   .received (recoveryDup 22) rMore, .lossDetected 22 1002,
   .congestion 22 m7CwndRec, .received (recoveryDup 23) rMore]

/-- **M14 Positive:** Logging `.lossDetected` before `.congestion` on the 3rd
duplicate ACK still enters fast recovery (`inRecovery = true`), so the 4th
duplicate ACK's inflation by `SMSS` satisfies `CongestionStepOk`. -/
theorem claude_m14_pos :
    inRecovery agreed (m14Tr.take 11) = true ∧
    CongestionStepOk agreed m14Tr (some m7CwndRec) m7CwndInf := by
  refine ⟨by decide +kernel, ?_⟩
  unfold CongestionStepOk
  rw [show lastTrigger m14Tr = some (11, .received (recoveryDup 23) rMore) from rfl]
  dsimp only
  decide +kernel

/-- **M14 Negative:** Inflating `cwnd` by `2 * SMSS` on the 4th duplicate ACK
still violates `CongestionStepOk`. -/
theorem claude_m14_neg :
    ¬ CongestionStepOk agreed m14Tr (some m7CwndRec)
      { m7CwndRec with cwnd := m7CwndRec.cwnd + 2 * 1460 } := by
  unfold CongestionStepOk
  rw [show lastTrigger m14Tr = some (11, .received (recoveryDup 23) rMore) from rfl]
  dsimp only
  decide +kernel

private def timeoutWindow : CongestionVars := { cwnd := 1460, ssthresh := 2920, smss := 1460 }
private def recoveredWindow : CongestionVars := { cwnd := 2920, ssthresh := 2920, smss := 1460 }
private def eceWindow : CongestionVars := { cwnd := 1460, ssthresh := 256, smss := 128 }
private def dupAtRecoveryEnd : Rx := mkRx 1030 5001 1003 fAckEce 5001

private def eceAtRecoveryEnd : List (Entry Unit) :=
  [.sent ecnSyn sMore, .received ecnSynAck rMore, .sent ecnAck sMore,
   .congestion 11 m7CwndInit, .sent m7D1 sMore, .timerExpired 1012,
   .congestion 1012 timeoutWindow, .wire (.cwndReduced 1012),
   .sent { m7D1 with t := 1012 } sMore, .received (mkRx 1020 5001 1003 fAck 5001) rMore,
   .congestion 1020 recoveredWindow, .wire (.pathMtuReduced 1021 168),
   .sent (mkTx 1022 1003 5001 fAckCwr (data := [3, 4]) (ect := true)) sMore,
   .received (mkRx 1028 5001 1003 fAck 5001) rMore, .received (mkRx 1029 5001 1003 fAck 5001) rMore]

/-- At equality with the NewReno recovery boundary, a third duplicate ACK
can reduce the window for ECE without starting fast recovery. -/
theorem ece_third_duplicate_at_recovery_end :
    let before := eceAtRecoveryEnd
    let after := before ++ [.received dupAtRecoveryEnd rMore]
    newRenoRecoveryEnd agreed before = some (sndState agreed (proj before)).una ∧
    dupAcks agreed after = 3 ∧ entersFastRecovery agreed before dupAtRecoveryEnd = false ∧
    eceWindow.ssthresh + 3 * eceWindow.smss < eceWindow.cwnd ∧
    CongestionStepOk agreed after (some recoveredWindow) eceWindow ∧
    inRecovery agreed (after ++ [.congestion 1030 eceWindow]) = false := by
  dsimp only
  unfold CongestionStepOk
  rw [show lastTrigger (eceAtRecoveryEnd ++ [.received dupAtRecoveryEnd rMore]) =
    some (15, .received dupAtRecoveryEnd rMore) from rfl]
  dsimp only
  decide +kernel

private def excessiveInflation : CongestionVars := { m7CwndRec with cwnd := m7CwndRec.cwnd + 1 }
private def previousLargeWindow : CongestionVars := { m7CwndInit with cwnd := 14600 }

/-- With the NewReno guard satisfied, both ways of logging the same
congestion record enforce the three-segment inflation ceiling. -/
theorem eligible_third_duplicate_rejects_excess_inflation :
    let received := m7PosTr.take 9
    let notified := m14Tr.take 10
    entersFastRecovery agreed (received.take 8) (recoveryDup 22) = true ∧
    fastRetransmitLoss agreed (notified.take 9) 22 1002 = true ∧
    ¬ CongestionStepOk agreed received (some previousLargeWindow) excessiveInflation ∧
    ¬ CongestionStepOk agreed notified (some previousLargeWindow) excessiveInflation := by
  dsimp only
  unfold CongestionStepOk
  rw [show lastTrigger (m7PosTr.take 9) = some (8, .received (recoveryDup 22) rMore) from rfl,
    show lastTrigger (m14Tr.take 10) = some (9, .lossDetected 22 1002) from rfl]
  dsimp only
  decide +kernel

/-- A loss notification does not make a blocked duplicate start recovery. -/
theorem notification_preserves_blocked_recovery :
    inRecovery agreed (eceAtRecoveryEnd ++ [.received dupAtRecoveryEnd rMore,
      .lossDetected 1030 1003, .congestion 1030 eceWindow]) = false := by
  decide +kernel

#print axioms ece_third_duplicate_at_recovery_end
#print axioms eligible_third_duplicate_rejects_excess_inflation
#print axioms notification_preserves_blocked_recovery

/-! ## m2: `RefusedOk` allows `insufficientResources` for `.openActive` in LISTEN -/

def m2MinorPosTr : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .refused 1 (.openActive none false none) .insufficientResources]

def m2MinorNegTr : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .refused 1 (.openPassive none) .insufficientResources]

/-- **m2 Positive:** Refusing `.openActive` with `.insufficientResources` in
LISTEN satisfies `RefusedOk` (RFC 9293 §3.10.1). -/
theorem claude_m2_minor_pos : RefusedOk net agreed m2MinorPosTr := by
  unfold RefusedOk
  simp only [m2MinorPosTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨trivial, Or.inr (by decide +kernel)⟩

/-- **m2 Negative:** Refusing `.openPassive` with `.insufficientResources` while
already live in LISTEN still violates `RefusedOk`. -/
theorem claude_m2_minor_neg : ¬ RefusedOk net agreed m2MinorNegTr := by
  intro h
  have h1 := h ([.user 0 (.openPassive none)], .refused 1 (.openPassive none) .insufficientResources)
    (mem_prefixes_last _ _)
  exact h1 (by decide +kernel)

/-! ## m4: `DeliveryReportOk` fires when R2 is reached even with a user timeout set -/

def m4NegTr : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 500000)),
   .sent openSyn (sMore),
   .timerExpired 200000,
   .wire (.closed 200000 .timeout)]

def m4PosShortUtTr : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 10000)),
   .sent openSyn (sMore),
   .timerExpired 15000,
   .wire (.closed 15000 .timeout)]

def m4PosWithRepTr : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 500000)),
   .sent openSyn (sMore),
   .report 100000 .excessiveRetransmission,
   .timerExpired 200000,
   .wire (.closed 200000 .timeout)]

/-- **m4 Positive:** A shorter user-timeout close (before R2 is reached) passes
`DeliveryReportOk` without `.excessiveRetransmission`, and an R2 close with a
longer user timeout passes once `.excessiveRetransmission` was reported. -/
theorem claude_m4_minor_pos :
    DeliveryReportOk ecfg agreed m4PosShortUtTr ∧
    DeliveryReportOk ecfg agreed m4PosWithRepTr := by
  refine ⟨?_, ?_⟩
  · intro i t hi j te _ hte q y hy r2 hr2 hreach _
    have hlti : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> try cases hi
    have hltj : j < 4 := (List.getElem?_eq_some_iff.1 hte).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> try cases hte
    have hy0 : earliestRtoPosition agreed (m4PosShortUtTr.take 3) = some 1000 := by decide +kernel
    rw [hy0] at hy; cases hy
    have hr20 : (thresholds ecfg agreed (m4PosShortUtTr.take 3) 1000).2 = some (.elapsed 180000) := by
      decide +kernel
    rw [hr20] at hr2; cases hr2
    exact absurd hreach (by decide +kernel)
  · intro i t hi _ _ _ _ _ _ _ _ _ _ _
    have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> try cases hi
    exact ⟨2, 100000, by omega, rfl⟩

/-- **m4 Negative:** An R2 close when a longer user timeout (500 s) is also set,
with no `.excessiveRetransmission` report, now violates `DeliveryReportOk`. -/
theorem claude_m4_minor_neg : ¬ DeliveryReportOk ecfg agreed m4NegTr := by
  intro h
  obtain ⟨k, _, hk, hrep⟩ :=
    h 3 200000 rfl 2 200000 (by decide +kernel) rfl 1000 (by decide +kernel) (.elapsed 180000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases hrep

/-! ## m5: `IpFieldsOk` guards MUST-53 return-route saving to passive OPEN -/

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

/-! ## m6: Duplicate ACKs 1–2 allow lowering `cwnd` (`≤`) but forbid increasing it -/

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

/-! ## m7: NewReno partial-ACK deflations count as recovery deflations (no spurious CWR) -/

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

/-! ## m8: `TimeoutResendOk` across multiple post-RTO segments + index-based `resentByTimer` -/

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

/-! ## Axiom Verification -/

#print axioms claude_c1_pos
#print axioms claude_c1_neg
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

theorem f1_syn_ok : ActionOk exWireConfig agreed [] f1Syn := by decide +kernel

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
    ActionOk exWireConfig agreed f2P0 f2Oow ∧ ActionOk exWireConfig agreed f2P1 f2Rst := by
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

theorem f3_drop_refused_full_window : ¬ ActionOk f3Cfg5961 agreed f2P0 f3RstBase := by
  decide +kernel

/-- Closes `ClaudeAuditTcp.f3_drop_allowed_zero_window`: declaring `rcvWnd = 0`
against the announced window `65535` is rejected by `ActionOk` (RFC 9293 §3.8.6.2.2,
RFC 5961 §3.2). -/
theorem f3_drop_rejected_zero_window : ¬ ActionOk f3Cfg5961 agreed f2P0 f3RstNarrow := by
  decide +kernel

/-- Closes `ClaudeAuditTcp.f3_challenge_refused_zero_window`: even if `rcvWnd = 0`
is declared, the RST at `5101` is in the announced window `65535`, so the RFC 5961
challenge ACK (`.replyAck`) is now accepted by `ActionOk`. -/
theorem f3_challenge_allowed_zero_window :
    ActionOk f3Cfg5961 agreed f2P0 { f3RstNarrow with d := { f3RstNarrow.d with action := .replyAck } } := by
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
crossed handshake (`layers/tcp/tests/closing_syn_unacked.rs`,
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

#print axioms not_validOutgoing_of_not_sendRules
#print axioms crossing_synAck_synRcvd_pos
#print axioms crossing_synAck_closing_neg
#print axioms crossing_synAck_first_pos
#print axioms crossing_ack_syn_fin_pos
#print axioms crossing_ack_beyond_neg
#print axioms crossing_synAck_retransmit_neg
#print axioms f1_syn_ok
#print axioms f1_state
#print axioms f1_fin_allowed
#print axioms f1_retransmit_before_fin
#print axioms f1_retransmit_after_fin_allowed
#print axioms f2_actions
#print axioms f2_owed_cleared_after_reset
#print axioms f2_nothing_follows
#print axioms f3_announced
#print axioms f3_in_announced_window
#print axioms f3_drop_refused_full_window
#print axioms f3_drop_rejected_zero_window
#print axioms f3_challenge_allowed_zero_window
#print axioms c1_fresh_syn_not_live

#print axioms claude_m1_pos
#print axioms claude_m1_neg
#print axioms claude_m2_pos
#print axioms claude_m2_neg
#print axioms claude_m4_pos
#print axioms claude_m4_neg
#print axioms claude_m5_pos
#print axioms claude_m5_neg
#print axioms claude_m15_pos
#print axioms claude_m15_neg
#print axioms claude_c2_pos
#print axioms claude_c2_neg
#print axioms claude_m3_pos
#print axioms claude_m3_neg
#print axioms claude_m7_pos
#print axioms claude_m7_neg
#print axioms claude_m8_pos
#print axioms claude_m8_neg
#print axioms claude_m9_pos
#print axioms claude_m9_neg
#print axioms claude_m10_pos
#print axioms claude_m10_neg
#print axioms claude_m11_pos
#print axioms claude_m11_neg
#print axioms claude_m12_pos
#print axioms claude_m12_neg
#print axioms claude_m3_minor_pos
#print axioms claude_m3_minor_neg
#print axioms claude_m13_pos
#print axioms claude_m13_neg
#print axioms claude_m14_pos
#print axioms claude_m14_neg
#print axioms claude_m2_minor_pos
#print axioms claude_m2_minor_neg
#print axioms claude_m4_minor_pos
#print axioms claude_m4_minor_neg
#print axioms claude_m5_minor_pos
#print axioms claude_m5_minor_neg
#print axioms claude_m6_minor_pos
#print axioms claude_m6_minor_neg
#print axioms claude_m7_minor_pos
#print axioms claude_m7_minor_neg
#print axioms claude_m8_minor_pos
#print axioms claude_m8_minor_neg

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

#print axioms sack_episode_guard_below
#print axioms sack_episode_guard_equal
#print axioms sack_episode_guard_above
#print axioms sack_episode_admits_sack_at_equal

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

/-- Positive and negative `decide` witness for `ActionOk` at `Phase.start`
(RFC 9293 §3.10.7.3, §3.7.1): an initial `<SYN>` with MSS 12 and Timestamps
leaves `noSendRoom = true` when `timestampOffer = true` (`ActionOk` holds for
`.replyRst`), whereas it leaves send room when `timestampOffer = false` or when
MSS is 536 (rejecting `.replyRst`). -/
theorem start_zero_mss_action_pos_neg :
    ActionOk exWireConfig agreed [] (startTinySyn 12 true .replyRst) ∧
    ActionOk exWireConfig agreed [] (startTinySyn 0 false .replyRst) ∧
    ¬ ActionOk exWireConfig agreed [] (startTinySyn 12 false .replyRst) ∧
    ¬ ActionOk exWireConfig agreed [] (startTinySyn 536 true .replyRst) := by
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
    exact ⟨trivial, ⟨fun _ _ => Or.inr (Or.inr (by decide +kernel)), fun _ _ _ => rfl⟩,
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
    exact ⟨trivial, fun _ => rfl, ⟨fun hp => absurd hp (by decide +kernel), fun _ _ _ => rfl⟩⟩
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

#print axioms start_zero_mss_action_pos_neg
#print axioms start_timestamp_offer_pos_neg
#print axioms start_active_open_syn_pos_neg

/-! ## Restart after idle (RFC 5681 §4.1) is its own record -/

def irCwndBig : CongestionVars := { cwnd := 14600, ssthresh := 65535, smss := 1460 }
def irRestart : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def irAfter : CongestionVars := { cwnd := 2920, ssthresh := 2920, smss := 1460 }
def irQuench : IcmpError Unit := mkIcmp false 4 0 (some 1001)

/-- The Source Quench run (layers/tcp/tests/idle_restart_after_trigger.rs): data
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

#print axioms idle_restart_after_source_quench_pos
#print axioms idle_restart_keeps_pending_timeout_neg

end TcpProtoSpec.TcpAuditClaudeWitnesses
