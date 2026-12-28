import TcpProtoSpec.TcpAuditClaudeWitnesses.Core

namespace TcpProtoSpec.TcpAuditClaudeWitnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

/-! ## `EcnResponseOk` (MUST) vs `EcnNoIncreaseOk` (Recommended) with fast-recovery inflation -/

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

def recoveryAdvance : Rx := mkRx 19 5001 1002 fAck 5001
def recoveryDup (t : Nat) : Rx := mkRx t 5001 1002 fAck 5001
def recoveryDupEce : Rx := mkRx 23 5001 1002 fAckEce 5001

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

/-- **Positive:** In fast recovery, the 4th duplicate ACK carrying `ECE = 1`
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

/-- **Negative:** Outside fast recovery, increasing `cwnd` in response to an
`ECE = 1` ACK violates `EcnNoIncreaseOk` (RFC 3168 §6.1.2 SHOULD NOT). -/
theorem claude_m7_neg : ¬ EcnNoIncreaseOk agreed m7NegTr := by
  intro h
  have h1 := h 5 m7AckEce rMore m7CwndInit rfl rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun hd => absurd hd (by decide +kernel))
    6 20 m7CwndGrow (by omega) (by decide +kernel) rfl
  revert h1
  decide +kernel

/-! ## Idle ECN timer expiry does not force `ssthresh = 2 * SMSS` -/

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

/-- **Positive:** After an ECN timer expiry with nothing outstanding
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

/-- **Negative:** When data IS outstanding at `.timerExpired`, keeping
`ssthresh = 20000` (> `lossThreshold 4 1460 = 2920`) violates `CongestionStepOk`. -/
theorem claude_m8_neg :
    ¬ CongestionStepOk agreed (m8NegTr.take 6) (some m8CwndHighSst) m8CwndHighSst := by
  unfold CongestionStepOk
  rw [show lastTrigger (m8NegTr.take 6) = some (5, .timerExpired 1020) from rfl]
  dsimp only
  decide +kernel

/-! ## `TimerManagedOk` (a) & (b) disqualifiers + `EceTimerOk` early expiry ban -/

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

/-- **Positive:** Expiry at `t = 6000 ≥ 5000 + 1000` after timer-starting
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

/-- **Negative:** (a) Early expiry at 5100 after timer-starting `.sent` at 5000
violates `TimerManagedOk` branch (a); (b) early expiry at 1020 after an advancing
ACK at 620 violates `TimerManagedOk` branch (b); (c) early `.timerExpired 500`
after an `ECE = 1` ACK at `t = 20` with `cwnd = SMSS` violates `EceTimerOk` (MUST). -/
theorem claude_m9_neg :
    ¬ TimerManagedOk rtoStd agreed m9NegBranchA ∧
    ¬ TimerManagedOk rtoStd agreed m9NegBranchB ∧
    ¬ EceTimerOk rtoStd agreed m9NegEceEarly := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h.1 6 5100 rfl with ⟨_, k, e, hki, hk, hqual, hdisq, htime⟩ | ⟨_, k, x, m, c, hki, hk, _, hece, _⟩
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
  · rcases h.1 7 1020 rfl with ⟨hout, _⟩ | ⟨_, k, x, m, c, hki, hk, _, hece, hecn, _, _, hdisq, _⟩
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

/-! ## `UserTimeoutOk` and `Report.userTimeout` (RFC 9293 §3.10.8) -/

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

/-- **Positive:** Once user timeout elapses (`1 + 10000 ≤ 15000`), aborting
immediately with `.wire (.closed 15000 .timeout)` and signaling
`Report.userTimeout` satisfies `UserTimeoutOk` and `ReportSoundOk`. -/
theorem claude_m10_pos :
    UserTimeoutOk agreed m10PosTr ∧ ReportSoundOk ecfg agreed m10PosTr := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i t hi' _
    obtain hi | hi := hi'
    swap
    · exact (noProbeExpired_absurd (by decide +kernel) hi).elim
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
    exact Or.inl ⟨2, 15000, by decide +kernel, Or.inl rfl, by decide +kernel⟩

/-- **Negative:** Retransmitting instead of closing after user timeout expiry
violates `UserTimeoutOk`, and emitting `.aborted` instead of `.userTimeout` also
violates `UserTimeoutOk`. -/
theorem claude_m10_neg :
    ¬ UserTimeoutOk agreed m10NegRetxTr ∧
    ¬ UserTimeoutOk agreed m10NegNoReportTr := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, t', _, hkc, _⟩ := (h.1 2 15000 (Or.inl rfl) (by decide +kernel)).1 (by decide)
    have hltk : k < 4 := (List.getElem?_eq_some_iff.1 hkc).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> cases hkc
  · obtain ⟨k, t', _, hkr⟩ := (h.1 2 15000 (Or.inl rfl) (by decide +kernel)).2 (by decide)
    have hltk : k < 5 := (List.getElem?_eq_some_iff.1 hkr).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> cases hkr

/-! ## `ReportSoundOk` reverse soundness for upward reports -/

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

/-- **Positive:** `.report 50 .closedNormally` right after `.wire (.closed 50 .timeWaitDone)`
satisfies `ReportSoundOk`. -/
theorem claude_m11_pos : ReportSoundOk ecfg agreed m11PosTr := by
  intro i t r hi
  have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> (dsimp only [m11PosTr] at hi; try cases hi)
  exact .inl ⟨3, 50, .timeWaitDone, by decide +kernel, rfl, Or.inr (Or.inl rfl)⟩

/-- **Negative:** Spurious `.aborted` after a normal close, spurious `.urgent 4`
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
  · rcases h 1 5 .excessiveRetransmission rfl with ⟨y, hout, hreach, _⟩ | ⟨waits, _⟩
    swap
    · exact absurd waits (by decide +kernel)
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

/-! ## `IcmpRecommendedOk` PMTUD check (not PAWS) and `reportsOn` guard -/

def m12FragDf : IcmpError Unit := mkIcmp false 3 4 (some 1000)
def m12FragNoDf : IcmpError Unit := mkIcmp false 3 4 (some 1000)
def m12SoftInFlight : IcmpError Unit := mkIcmp false 3 1 (some 1000)

def m12PosNoPawsTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .icmp 5 m12FragDf, .user 6 .status]

def m12NegNoPmtudTr : List (Entry Unit) :=
  [.sent { openSyn with dontFragment := false } (sMore), .icmp 5 m12FragNoDf, .user 6 .status]

def m3PosReportsOffTr : List (Entry Unit) :=
  [.user 0 (.setReports false), .sent openSyn (sMore), .icmp 5 m12SoftInFlight, .user 6 .status]

def m3NegReportsOnTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .icmp 5 m12SoftInFlight, .user 6 .status]

def agreedNoPaws : Agreed := { agreed with pawsEnabled := false }

/-- **Positive:** With PAWS OFF (`agreedNoPaws.pawsEnabled = false`), IPv4 Type 3
Code 4 quoting a segment sent asking for path MTU discovery (`pmtudActive = true`) is treated as
a soft error and does NOT force abort under `IcmpRecommendedOk`. -/
theorem claude_m12_pos :
    agreedNoPaws.pawsEnabled = false ∧
    pmtudActive agreedNoPaws (m12PosNoPawsTr.take 1) m12FragDf = true ∧
    IcmpRecommendedOk ecfg agreedNoPaws m12PosNoPawsTr := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  intro i t e hi _ _
  have hlti : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> try cases hi
  exact ⟨fun hs _ => absurd hs (by decide +kernel), fun _ hn => absurd hn (by decide +kernel)⟩

/-- **Negative:** When PMTUD is NOT active (`pmtudActive = false`: the quoted
segment went without asking for path MTU discovery, even with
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

/-! ## Answered zero-window probes do not accumulate toward R2 -/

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

/-- **Positive:** After 3 answered probes and 1 lost probe ACK,
`effectiveTransmissions` counts only the 1 unanswered probe (`1 < 3`), so the
next probe is ALLOWED under `R2Ok` (RFC 9293 §3.8.6.1 MUST-37). -/
theorem claude_m13_pos :
    (effectiveTransmissions agreed (m13PosTr.take 11) 1001).1 = 1 ∧
    R2Ok ecfgR2Count3 agreed m13PosTr := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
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
  · refine ⟨?_, ⟨fun _ _ _ sent probe => (by
        rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
      fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩⟩
    have none : (prefixes m13PosTr).all (fun pe => match pe.2 with
        | .sent x _ => !retryAckForm agreed (proj pe.1) x.seg (owedReplies agreed (proj pe.1))
        | _ => true) = true := by decide +kernel
    intro pe member
    have each := List.all_eq_true.mp none pe member
    split
    · rename_i x _ event
      rw [event] at each
      intro form
      simp [form] at each
    · trivial

/-- **Negative:** 3 consecutive UNANSWERED probes reach `r2 = .count 3`, so
sending a 4th unanswered probe violates `R2Ok`. -/
theorem claude_m13_neg : ¬ R2Ok ecfgR2Count3 agreed m13NegTr := by
  intro h
  rcases h.1 7 r3m7Probe4 sMore rfl (by decide +kernel) 1001 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (.count 3) (by decide +kernel) with hlt | hans
  · exact absurd hlt (by decide +kernel)
  · exact absurd hans (by decide +kernel)

/-! ## `inRecovery` / `CongestionStepOk` with `.lossDetected` before `.congestion` -/

def m14Tr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .congestion 11 m7CwndInit, .sent c2D1 (sMore), .received recoveryAdvance rMore,
   .received (recoveryDup 20) rMore, .received (recoveryDup 21) rMore,
   .received (recoveryDup 22) rMore, .lossDetected 22 1002,
   .congestion 22 m7CwndRec, .received (recoveryDup 23) rMore]

/-- **Positive:** Logging `.lossDetected` before `.congestion` on the 3rd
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

/-- **Negative:** Inflating `cwnd` by `2 * SMSS` on the 4th duplicate ACK
still violates `CongestionStepOk`. -/
theorem claude_m14_neg :
    ¬ CongestionStepOk agreed m14Tr (some m7CwndRec)
      { m7CwndRec with cwnd := m7CwndRec.cwnd + 2 * 1460 } := by
  unfold CongestionStepOk
  rw [show lastTrigger m14Tr = some (11, .received (recoveryDup 23) rMore) from rfl]
  dsimp only
  decide +kernel

def timeoutWindow : CongestionVars := { cwnd := 1460, ssthresh := 2920, smss := 1460 }
def recoveredWindow : CongestionVars := { cwnd := 2920, ssthresh := 2920, smss := 1460 }
def eceWindow : CongestionVars := { cwnd := 1460, ssthresh := 256, smss := 128 }
def dupAtRecoveryEnd : Rx := mkRx 1030 5001 1003 fAckEce 5001

def eceAtRecoveryEnd : List (Entry Unit) :=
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

def excessiveInflation : CongestionVars := { m7CwndRec with cwnd := m7CwndRec.cwnd + 1 }
def previousLargeWindow : CongestionVars := { m7CwndInit with cwnd := 14600 }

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

/-! ## `RefusedOk` allows `insufficientResources` for `.openActive` in LISTEN -/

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

/-! ## `DeliveryReportOk` fires when R2 is reached even with a user timeout set -/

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
  · refine ⟨?_, fun _ _ _ _ _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
    intro i t hi j te _ hte q y hy r2 hr2 hreach _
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
  · refine ⟨?_, fun _ _ _ _ _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
    intro i t hi _ _ _ _ _ _ _ _ _ _ _
    have hlti : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> try cases hi
    exact ⟨2, 100000, by omega, rfl⟩

/-- **m4 Negative:** An R2 close when a longer user timeout (500 s) is also set,
with no `.excessiveRetransmission` report, now violates `DeliveryReportOk`. -/
theorem claude_m4_minor_neg : ¬ DeliveryReportOk ecfg agreed m4NegTr := by
  intro h
  obtain ⟨k, _, hk, hrep⟩ :=
    h.1 3 200000 rfl 2 200000 (by decide +kernel) rfl 1000 (by decide +kernel) (.elapsed 180000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases hrep


end TcpProtoSpec.TcpAuditClaudeWitnesses
