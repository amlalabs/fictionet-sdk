import TcpProtoSpec.TcpAuditR3Witnesses.Helpers

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide


/-- Common active-open handshake prefix (non-ECN, no timestamps). -/
def openSyn : Tx := mkTx 1 1000 0 fSyn

/-- Each decision about a future offer sees the latest request, including
one made after the local SYN. -/
theorem timestamp_offer_follows_mutable_settings :
    let enabled : List (Entry Unit) := [.user 0 (.setTimestampOffer true)]
    timestampOfferNow agreed enabled = true ∧
    timestampOfferNow agreed (enabled ++ [.user 1 (.setTimestampOffer false)]) = false ∧
    timestampOfferNow agreed
      (enabled ++ [.sent openSyn sMore, .user 2 (.setTimestampOffer false)]) = false := by
  decide
def peerSynAck : Rx := mkRx 10 5000 1001 fSynAck 0
def synAckAck : Tx := mkTx 11 1001 5001 fAck

/-- Common ECN-capable active-open handshake prefix. -/
def ecnSyn : Tx := mkTx 1 1000 0 fEcnSyn
def ecnSynAck : Rx := mkRx 10 5000 1001 fEcnSynAck 0
def ecnAck : Tx := mkTx 11 1001 5001 fAck

/-! ## `connectionLive` / `UserCallsStateOk` / `RefusedOk` / `CloseCallOk` on TIME-WAIT Reopen -/

def r3c1Syn : Rx := mkRx 1 5000 0 fSyn 0

def r3c1Carried : List (Entry Unit) := [.received r3c1Syn (rMore)]

def r3c1PosTr : List (Entry Unit) :=
  [.received r3c1Syn (rMore),
   .refused 2 (.openActive none false none) .connectionAlreadyExists,
   .user 3 .status,
   .user 4 (.send [65, 66] false true),
   .user 5 .close]

def r3c1NegTr : List (Entry Unit) :=
  [.received r3c1Syn (rMore),
   .user 2 (.openActive none false none)]

/-- **Positive:** A TIME-WAIT reopened trace (`carried = [.received syn]`, no `openCall`)
has `connectionLive = true`, allows `STATUS`, `SEND`, `CLOSE` under `UserCallsStateOk`,
allows refusing `openActive` with `.connectionAlreadyExists` under `RefusedOk`, and satisfies
`CloseCallOk`. -/
theorem r3_c1_pos :
    connectionLive agreed r3c1Carried true = true ∧
    UserCallsStateOk agreed r3c1PosTr true ∧
    RefusedOk net agreed r3c1PosTr true ∧
    CloseCallOk agreed r3c1PosTr true := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · unfold UserCallsStateOk
    simp only [r3c1PosTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold RefusedOk
    simp only [r3c1PosTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨trivial, by decide +kernel, trivial, trivial, trivial⟩
  · refine ⟨fun i t h => ?_, fun i t h _ hph => ?_⟩
    · have hlt : i < 5 := (List.getElem?_eq_some_iff.1 h).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        cases h
    · have hlt : i < 5 := (List.getElem?_eq_some_iff.1 h).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        try cases h
      exact absurd hph (by decide +kernel)

/-- **Negative:** On the same TIME-WAIT reopened trace, accepting `.user _ (.openActive ...)`
violates `UserCallsStateOk`. -/
theorem r3_c1_neg : ¬ UserCallsStateOk agreed r3c1NegTr true := by
  intro h
  have h1 := h (r3c1Carried, .user 2 (.openActive none false none)) (mem_prefixes_last _ _)
  revert h1
  decide +kernel

/-! ## `ReplyOk (.ack _)` × `SendUrgentOk` × `SendRules` -/

def r3c2OofRx : Rx :=
  mkRx 15 4000 1001 fAck 5001 (action := .replyAck) (verdict := .outsideWindow) (inWindow := false)

def r3c2Pre : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .user 12 (.send [1, 2, 3, 4] true true),
   .received r3c2OofRx (rMore)]

def r3c2UrgAck : Tx :=
  mkTx 16 1001 5001 fAckUrg (data := []) (sndUp := some 1005) (urgent := 4)

def r3c2BadAck : Tx :=
  mkTx 16 1001 5001 fAck (data := []) (sndUp := none) (urgent := 0)

def r3c2PosTr : List (Entry Unit) := r3c2Pre ++ [.sent r3c2UrgAck (sMore)]
def r3c2NegTr : List (Entry Unit) := r3c2Pre ++ [.sent r3c2BadAck (sMore)]

/-- **Positive:** With urgent data queued (`urgentEndOffset = some 4`, `ackedStreamOffset = 0`,
`SND.NXT = 1001 < 1005`), an owed `.ack` reply with `URG = 1`, `urgent = 4`, `loc.sndUp = some 1005`
simultaneously satisfies `ReplyOk`, `SendUrgentOk`, and `SendRules` (including its urgent-flag
and urgent-pointer clauses). -/
theorem r3_c2_pos :
    owedReplies agreed (proj r3c2Pre) = [.ack 5001] ∧
    ReplyOk agreed (proj r3c2Pre) r3c2UrgAck.seg (.ack 5001) ∧
    SendUrgentOk agreed r3c2PosTr ∧
    SendRules exNet exWireConfig agreed (proj r3c2Pre) r3c2UrgAck := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have hpre : prefixes r3c2PosTr =
        [([], .sent openSyn (sMore)),
         (r3c2PosTr.take 1, .received peerSynAck (rMore)),
         (r3c2PosTr.take 2, .sent synAckAck (sMore)),
         (r3c2PosTr.take 3, .user 12 (.send [1, 2, 3, 4] true true)),
         (r3c2PosTr.take 4, .received r3c2OofRx (rMore)),
         (r3c2Pre, .sent r3c2UrgAck (sMore))] := rfl
    unfold SendUrgentOk
    rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, trivial, ?_, trivial, trivial, ?_⟩
    · intro _ hsyn; cases hsyn
    · intro _ _ _ _ _; rfl
    · intro _ _ _ iss hiss
      have hiss0 : (sndState agreed (proj r3c2Pre)).iss = some 1000 := by decide +kernel
      rw [hiss0] at hiss
      cases hiss
      have hurg : urgentEndOffset r3c2Pre = some 4 := by decide +kernel
      rw [hurg]
      decide +kernel
  · have h1 : r3c2UrgAck.loc.held = fun _ => false := rfl
    have h2 : r3c2UrgAck.seg.sackValues = [] := rfl
    have h3 : r3c2UrgAck.seg.tsValues = [] := rfl
    have h4 : owedReplies agreed (proj r3c2Pre) = [.ack 5001] := by decide +kernel
    simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
      List.not_mem_nil, IsEmpty.forall_iff, true_and]
    and_intros
    all_goals decide +kernel

/-- **Negative:** Forging `loc.sndUp = none` (`URG = 0`) on that owed `.ack` reply while
urgent data is unacked ahead of `SEG.SEQ` violates `SendUrgentOk`. -/
theorem r3_c2_neg : ¬ SendUrgentOk agreed r3c2NegTr := by
  intro h
  have h1 := h (r3c2Pre, .sent r3c2BadAck (sMore)) (mem_prefixes_last _ _)
  have h2 := h1 rfl rfl (by decide +kernel) 1000 (by decide +kernel)
  have hurg : urgentEndOffset r3c2Pre = some 4 := by decide +kernel
  dsimp only at h2
  rw [hurg] at h2
  revert h2
  decide +kernel

/-! ## `reducedThisWindow` / `EcnResponseOk` / `CwndReducedOk` -/

def r3c3D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4]) (ect := true)
def r3c3D2 : Tx := mkTx 13 1005 5001 fAck (data := [5, 6, 7, 8]) (ect := true)
def r3c3Ece1 : Rx := mkRx 20 5001 1005 fAckEce 5001
def r3c3Ece2 : Rx := mkRx 21 5001 1009 fAckEce 5001
def r3c3D3 : Tx := mkTx 22 1009 5001 fAckCwr (data := [9, 10]) (ect := true)

def r3c3CwndInit : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def r3c3CwndHalf : CongestionVars := { cwnd := 2190, ssthresh := 2920, smss := 1460 }
def r3c3CwndOne : CongestionVars := { cwnd := 1460, ssthresh := 65535, smss := 1460 }

def r3c3PosTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore),           -- 0
   .received ecnSynAck (rMore),    -- 1
   .sent ecnAck (sMore),           -- 2
   .congestion 11 r3c3CwndInit,    -- 3
   .sent r3c3D1 (sMore),           -- 4
   .sent r3c3D2 (sMore),           -- 5
   .received r3c3Ece1 (rMore),     -- 6
   .congestion 20 r3c3CwndHalf,    -- 7 (halves cwnd BEFORE .wire (.cwndReduced _))
   .received r3c3Ece2 (rMore),     -- 8 (second ECE=1 ACK in same window)
   .wire (.cwndReduced 21),        -- 9
   .sent r3c3D3 (sMore)]           -- 10 (no double halving)

/-- **Positive:** Back-to-back `ECE = 1` ACKs in the same window where ACK #1 halves `cwnd`
via `.congestion` before `.wire (.cwndReduced _)` is emitted yields `reducedThisWindow = true`
at ACK #2 and satisfies `EcnResponseOk` without double halving. -/
theorem r3_c3_pos :
    reducedThisWindow agreed (r3c3PosTr.take 8) = true ∧
    EcnResponseOk agreed r3c3PosTr := by
  refine ⟨by decide +kernel, ?_⟩
  intro i x m pc hi hact hece hest hecn hpc hred j s n hj hs _ _
  have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
               i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try cases hi
  · -- i = 1: ecnSynAck (not yet established)
    exact absurd hest (by decide +kernel)
  · -- i = 6: r3c3Ece1
    have hpcEq : pc = r3c3CwndInit := by
      have : congestionNow (r3c3PosTr.take 6) = some r3c3CwndInit := by decide +kernel
      rw [this] at hpc; cases hpc; rfl
    subst hpcEq
    have hltj : j < 11 := (List.getElem?_eq_some_iff.1 hs).1
    rcases (show j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with rfl | rfl | rfl | rfl <;>
      try cases hs
    exact ⟨7, 20, r3c3CwndHalf, by omega, by omega, rfl, by decide +kernel, by decide +kernel⟩
  · -- i = 8: r3c3Ece2 (reducedThisWindow = true)
    exact absurd hred (by decide +kernel)

def r3c3NegFakeCwrTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore),           -- 0
   .received ecnSynAck (rMore),    -- 1
   .sent ecnAck (sMore),           -- 2
   .congestion 11 r3c3CwndInit,    -- 3
   .sent r3c3D1 (sMore),           -- 4
   .sent r3c3D2 (sMore),           -- 5
   .received r3c3Ece1 (rMore),     -- 6
   .congestion 20 r3c3CwndHalf,    -- 7
   .wire (.cwndReduced 20),        -- 8
   .received r3c3Ece2 (rMore),     -- 9 (reducedThisWindow = true)
   .wire (.cwndReduced 21)]        -- 10 (second fake cwndReduced!)

/-- **Negative (a):** Emitting a second fake `.wire (.cwndReduced _)` justified only by a
repeated `ECE = 1` ACK in the same already-reduced window violates `CwndReducedOk`. -/
theorem r3_c3_neg_fake_cwr : ¬ CwndReducedOk agreed r3c3NegFakeCwrTr := by
  intro h
  obtain ⟨j, hjlt, hnoMid, hjust⟩ := h.2.2.2 10 21 rfl
  have hjGe8 : 8 ≤ j := by
    by_contra hlt8
    have := hnoMid 8 (by omega) (by omega) 20
    exact this rfl
  rcases (show j = 8 ∨ j = 9 by omega) with rfl | rfl
  · rcases hjust with ⟨_, _, _, h1, _⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1, _⟩ <;> cases h1
  · rcases hjust with ⟨_, _, _, h1, _⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨x, m, h1, _, _, _, hred⟩ <;>
      try cases h1
    exact absurd hred (by decide +kernel)

def r3c3NegSkipTimerTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore),           -- 0
   .received ecnSynAck (rMore),    -- 1
   .sent ecnAck (sMore),           -- 2
   .congestion 11 r3c3CwndOne,     -- 3 (cwnd = smss)
   .sent r3c3D1 (sMore),           -- 4 (ect = true)
   .timerExpired 1020,             -- 5
   .user 1021 .status,             -- 6 (intervening non-cwndReduced entry)
   .sent r3c3D2 (sMore)]           -- 7 (new non-probe data without cwndReduced)

/-- **Negative (b):** Skipping `.wire (.cwndReduced _)` after `.timerExpired` at
`cwnd ≤ smss` with an intervening entry before new data violates `CwndReducedOk`. -/
theorem r3_c3_neg_skip_timer_cwr : ¬ CwndReducedOk agreed r3c3NegSkipTimerTr := by
  intro h
  obtain ⟨k, t', hk1, hk2, hkc⟩ :=
    h.2.1 5 1020 rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      7 r3c3D2 (sMore) (by omega) rfl rfl (by decide +kernel) (by decide +kernel)
  obtain rfl : k = 6 := by omega
  cases hkc

/-! ## Reaction Burst (`RttSamplesOk`, `RttPerRttOk`, `UrgentReportOk`, `CongestionStepOk`) & `IW = 1` -/

def r3c4Cwnd1 : CongestionVars := { cwnd := 1460, ssthresh := 65535, smss := 1460 }
def r3c4Cwnd2 : CongestionVars := { cwnd := 2920, ssthresh := 65535, smss := 1460 }
def r3c4Cwnd3 : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }

def r3c4D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4])
def r3c4AckUrg : Rx := mkRx 25 5001 1005 fAckUrg 5001 (data := [10, 20, 30]) (urgent := 2)

def r3c4PosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),       -- 0
   .received peerSynAck (rMore),-- 1
   .rtt 10 9,                   -- 2
   .sent synAckAck (sMore),     -- 3
   .congestion 11 r3c4Cwnd1,    -- 4 (IW = 1 * smss)
   .sent r3c4D1 (sMore),        -- 5
   .received r3c4AckUrg (rMore),-- 6 (single ACK: RTT + URG + slow-start growth)
   .rtt 25 13,                  -- 7
   .report 25 (.urgent 2),      -- 8
   .congestion 25 r3c4Cwnd2,    -- 9 (1 * smss -> 2 * smss)
   .user 26 .status]            -- 10 (closes reaction burst)

/-- **Positive:** A single ACK simultaneously triggers an `.rtt` sample, an `.urgent` report,
and slow-start `.congestion` growth at `IW = 1` (`smss → 2 * smss`), satisfying `RttSamplesOk`,
`RttPerRttOk`, `UrgentReportOk`, and `CongestionStepOk` together. -/
theorem r3_c4_pos :
    RttSamplesOk agreed r3c4PosTr ∧
    RttPerRttOk agreed r3c4PosTr ∧
    UrgentReportOk agreed r3c4PosTr ∧
    CongestionStepOk agreed (r3c4PosTr.take 9) (congestionNow (r3c4PosTr.take 9)) r3c4Cwnd2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- RttSamplesOk
    intro k t r hk
    have hlt : k < 11 := (List.getElem?_eq_some_iff.1 hk).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
                 k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try cases hk
    · refine ⟨1, peerSynAck, rMore, by omega, rfl, by decide +kernel,
        by decide +kernel, Or.inl ⟨0, openSyn, sMore, by omega, rfl, by decide +kernel,
        ⟨1000, by decide +kernel⟩, rfl, ?_⟩⟩
      intro j hj _ _ _ _ _
      have : j < 1 := hj
      omega
    · refine ⟨6, r3c4AckUrg, rMore, by omega, rfl, by decide +kernel,
        by decide +kernel, Or.inl ⟨5, r3c4D1, sMore, by omega, rfl, by decide +kernel,
        ⟨1001, by decide +kernel⟩, rfl, ?_⟩⟩
      intro j hj hji z m hz _
      have hj6 : j < 6 := hj
      rw [List.getElem?_take_of_lt hj6] at hz
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [r3c4PosTr] at hz; try cases hz)
      · exact fun y hy _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y hy
      · exact fun y hy _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y hy
      · exact absurd rfl hji
  · -- RttPerRttOk
    intro i j s n x m hij _ hs hx _ _ _ _
    have hlti : i < 11 := (List.getElem?_eq_some_iff.1 hs).1
    have hltj : j < 11 := (List.getElem?_eq_some_iff.1 hx).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [r3c4PosTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hs; try cases hs)
    all_goals
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
                   j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (exfalso; omega)) <;>
        (simp only [r3c4PosTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hx; try cases hx)
    · exact ⟨2, by omega, by decide +kernel, 10, 9, rfl⟩
    · exact ⟨7, by omega, by decide +kernel, 25, 13, rfl⟩
    · exact ⟨7, by omega, by decide +kernel, 25, 13, rfl⟩
    · exact ⟨7, by omega, by decide +kernel, 25, 13, rfl⟩
  · -- UrgentReportOk
    unfold UrgentReportOk
    dsimp only
    intro i x m hi _ _ _ _ uOff hu _ _
    have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c4PosTr] at hi; try cases hi)
    · have : rxUrgentOffset agreed (proj (r3c4PosTr.take 1)) peerSynAck = none := by decide +kernel
      rw [this] at hu; cases hu
    · have hu2 : uOff = 2 := by
        have : rxUrgentOffset agreed (proj (r3c4PosTr.take 6)) r3c4AckUrg = some 2 := by decide +kernel
        rw [this] at hu; cases hu; rfl
      subst hu2
      exact ⟨8, 25, 2, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · -- CongestionStepOk
    have hpc : congestionNow (r3c4PosTr.take 9) = some r3c4Cwnd1 := rfl
    have hlt : lastTrigger (r3c4PosTr.take 9) = some (6, .received r3c4AckUrg rMore) := rfl
    unfold CongestionStepOk
    rw [hpc, hlt]
    dsimp only
    decide +kernel

/-- **Negative:** Emitting a second `.congestion` increase in the same reaction burst after
a single ACK violates `CongestionStepOk`. -/
theorem r3_c4_neg :
    ¬ CongestionStepOk agreed (r3c4PosTr.take 10) (congestionNow (r3c4PosTr.take 10)) r3c4Cwnd3 := by
  have hpc : congestionNow (r3c4PosTr.take 10) = some r3c4Cwnd2 := rfl
  have hlt : lastTrigger (r3c4PosTr.take 10) = some (6, .received r3c4AckUrg rMore) := rfl
  unfold CongestionStepOk
  rw [hpc, hlt]
  dsimp only
  decide +kernel

/-! ## `DsackBlockOk` / `sackTrigger` -/

@[irreducible] def r3c5Payload : Bytes := List.replicate 500 65

def r3c5DupRx : Rx :=
  mkRx 20 1000 1001 fAck 1500 (data := r3c5Payload)
    (action := .replyAck) (verdict := .outsideWindow) (inWindow := false)

def r3c5DupLog : List Event := [.received r3c5DupRx]

def r3c5Ack1 : Tx := mkTx 21 1001 1500 fAck
def r3c5RepeatLog : List Event := [.received r3c5DupRx, .sent r3c5Ack1]

def r3c5NewTrigger : AckTrigger :=
  { firstSeq := 1500, len := 500, advancedAck := true,
    rawFirstSeq := 1500, rawLen := 500, taken := true,
    priorRcvNxt := 1500, alreadyAcked := false }

theorem r3c5_dup_len : r3c5DupRx.seg.data.length = 500 := by
  simp only [r3c5DupRx, mkRx, mkSeg]
  unfold r3c5Payload
  exact List.length_replicate

theorem r3c5_dup_trigger :
    sackTrigger agreed r3c5DupLog =
      some { firstSeq := 1000, len := 0, advancedAck := true,
             rawFirstSeq := 1000, rawLen := 500, taken := false,
             priorRcvNxt := 1500, alreadyAcked := false } := by
  unfold sackTrigger
  simp only [r3c5DupLog, withPrefix, withPrefixAux, List.filterMap_cons, List.filterMap_nil,
    Event.rx?, Option.map_some, List.getLast?_singleton, List.length_nil, List.drop_succ_cons,
    List.drop_zero, List.any_nil, r3c5_dup_len]
  rfl

theorem r3c5_repeat_trigger :
    sackTrigger agreed r3c5RepeatLog =
      some { firstSeq := 1000, len := 0, advancedAck := true,
             rawFirstSeq := 1000, rawLen := 500, taken := false,
             priorRcvNxt := 1500, alreadyAcked := true } := by
  unfold sackTrigger
  simp only [r3c5RepeatLog, withPrefix, withPrefixAux, List.filterMap_cons, List.filterMap_nil,
    Event.rx?, Option.map_some, Option.map_none, List.getLast?_singleton, List.length_nil,
    List.drop_succ_cons, List.drop_zero, List.any_cons, List.any_nil, r3c5_dup_len]
  rfl

/-- **Positive:** A genuine below-ACK duplicate segment `[1000..1499]` when
`priorRcvNxt = 1500` (with `alreadyAcked = false`) produces a valid `sackTrigger` and satisfies
`DsackBlockOk`. -/
theorem r3_c5_pos :
    DsackBlockOk { held := fun _ => false, trigger := sackTrigger agreed r3c5DupLog,
                   priorHeld := fun _ => false } 1500 ⟨1000, 1500⟩ := by
  unfold DsackBlockOk
  rw [r3c5_dup_trigger]
  refine ⟨rfl, by decide +kernel, ?_, Or.inl ⟨by decide +kernel, ?_⟩⟩
  · intro y hy
    exact hy
  · intro y hy
    left
    obtain ⟨k, hk, rfl⟩ := inRange32_some hy
    have hk500 : k < 500 := hk
    dsimp only
    apply lt32_of_toNat
    · rw [UInt32.toNat_add, UInt32.toNat_ofNat']
      have h1000 : (1000 : UInt32).toNat = 1000 := rfl
      have h1500 : (1500 : UInt32).toNat = 1500 := rfl
      have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
      omega
    · rw [UInt32.toNat_add, UInt32.toNat_ofNat']
      have h1000 : (1000 : UInt32).toNat = 1000 := rfl
      have h1500 : (1500 : UInt32).toNat = 1500 := rfl
      have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
      omega

/-- **Negative (a):** D-SACKing brand-new in-order data `[1500..1999]` when
`priorRcvNxt = 1500`, `ack = 2000` violates `DsackBlockOk`. -/
theorem r3_c5_neg_new_data :
    ¬ DsackBlockOk { held := fun _ => false, trigger := some r3c5NewTrigger,
                     priorHeld := fun _ => false } 2000 ⟨1500, 2000⟩ := by
  intro h
  rcases h with ⟨_, _, _, ⟨_, hle⟩ | ⟨hlt, _⟩⟩
  · have h0 := hle 1500 (by decide +kernel)
    revert h0; decide +kernel
  · revert hlt; decide +kernel

/-- **Negative (b):** Repeating a D-SACK block on a second ACK (`alreadyAcked = true`)
violates `DsackBlockOk`. -/
theorem r3_c5_neg_repeat :
    ¬ DsackBlockOk { held := fun _ => false, trigger := sackTrigger agreed r3c5RepeatLog,
                     priorHeld := fun _ => false } 1500 ⟨1000, 1500⟩ := by
  intro h
  unfold DsackBlockOk at h
  rw [r3c5_repeat_trigger] at h
  exact Bool.noConfusion h.1

/-! ## `LossRecoveryOk` / `lossEpisode` -/

def r3c6D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4])
def r3c6D2 : Tx := mkTx 31 1005 5001 fAck (data := [5, 6, 7, 8])
def r3c6Ack1 : Rx := mkRx 30 5001 1005 fAck 5001

def r3c6CwndInit : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def r3c6CwndInfl : CongestionVars := { cwnd := 7300, ssthresh := 2920, smss := 1460 }
def r3c6CwndRed : CongestionVars := { cwnd := 2920, ssthresh := 2920, smss := 1460 }

def r3c6PosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),         -- 0
   .received peerSynAck (rMore),  -- 1
   .sent synAckAck (sMore),       -- 2
   .congestion 11 r3c6CwndInit,   -- 3 (cwnd = 4380)
   .sent r3c6D1 (sMore),          -- 4
   .lossDetected 20 1001,         -- 5 (first loss: ep.2 = none)
   .congestion 20 r3c6CwndInfl,   -- 6 (ssthresh = 2*smss, cwnd = ssthresh + 3*smss = 7300 > 4380)
   .user 21 .status]              -- 7

/-- **Positive:** On the very first loss of a connection (`ep.2 = none`), RFC 5681 §3.2 /
NewReno inflating `cwnd := ssthresh + 3 * smss > pc.cwnd` (with `ssthresh = 2 * smss`) satisfies
`LossRecoveryOk`. -/
theorem r3_c6_pos :
    (lossEpisode agreed (r3c6PosTr.take 5)).2 = none ∧
    r3c6CwndInit.cwnd < r3c6CwndInfl.cwnd ∧
    LossRecoveryOk agreed r3c6PosTr := by
  refine ⟨rfl, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: first lossDetected sets ssthresh ≤ lossThreshold
    intro i t y hi _ _
    have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c6PosTr] at hi; try cases hi)
    exact ⟨6, 20, r3c6CwndInfl, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · unfold RecoveryRoundOk; decide +kernel
  · -- Clause 3: no repairing ACK
    intro i x m hi hrep _
    have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c6PosTr] at hi; try cases hi)
    exact absurd hrep (by decide +kernel)
  · -- Clause 4: no repairing ACK
    intro i x m hi hrep
    have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c6PosTr] at hi; try cases hi)
    exact absurd hrep (by decide +kernel)
  · -- Clause 5: no repairing ACK
    intro i j s n x m hi hrep
    have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c6PosTr] at hi; try cases hi)
    exact absurd hrep (by decide +kernel)
  · -- Clause 6: ep = (none, none) at i = 5, so second-loss antecedent is false
    refine ⟨?_, ?_⟩
    · intro i t y hi _
      dsimp only
      intro h2
      have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [r3c6PosTr] at hi; try cases hi)
      have hep : lossEpisode agreed (r3c6PosTr.take 5) = (none, none) := rfl
      rw [hep] at h2
      rcases h2 with ⟨h1, _⟩ | ⟨_, w, hw, _⟩
      · cases h1
      · cases hw
    · -- Clause 7: no RTT samples in r3c6PosTr
      intro i _ _ _ r hi _ _ hr
      have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [r3c6PosTr] at hi; try cases hi) <;>
        (have h1 := congrArg Option.isSome hr; simp only [Option.isSome_some] at h1; exact absurd h1 (by decide +kernel))

def r3c6NegTr : List (Entry Unit) :=
  [.sent openSyn (sMore),         -- 0
   .received peerSynAck (rMore),  -- 1
   .sent synAckAck (sMore),       -- 2
   .congestion 11 r3c6CwndInit,   -- 3
   .sent r3c6D1 (sMore),          -- 4 (window 1: [1001, 1005))
   .lossDetected 20 1001,         -- 5
   .congestion 20 r3c6CwndRed,    -- 6 (cwnd = 2920 > 1460)
   .sent { r3c6D2 with t := 29 } (sMore),  -- the next flight is already outstanding
   .received r3c6Ack1 (rMore),
   .congestion 30 r3c6CwndRed,
   .lossDetected 40 1005,         -- 10 (loss in second successive window!)
   .congestion 40 r3c6CwndRed,    -- 11 (cwnd = pc.cwnd = 2920 > smss: NOT reduced!)
   .user 41 .status]              -- 12

/-- **Negative:** On a loss in two successive windows (`y = 1005 ∈ [1005, 1009)`), keeping
`cwnd` unreduced (`c.cwnd = pc.cwnd > smss`) violates `LossRecoveryOk`. -/
theorem r3_c6_neg : ¬ LossRecoveryOk agreed r3c6NegTr := by
  intro h
  have hcond :
      ((lossEpisode agreed (r3c6NegTr.take 10)).1.isSome ∧
        1 < sendCount agreed (proj (r3c6NegTr.take 10)) 1005) ∨
      ((lossEpisode agreed (r3c6NegTr.take 10)).1.isNone ∧
        ∃ w, (lossEpisode agreed (r3c6NegTr.take 10)).2 = some w ∧
          le32 w.start 1005 = true ∧ lt32 1005 w.windowEnd = true) := by
    right
    exact ⟨rfl, ⟨{ start := 1005, windowEnd := 1009 }, rfl,
      by decide +kernel, by decide +kernel⟩⟩
  obtain ⟨k, t', c, pc, hk1, hk2, hkc, hpc, hcwnd, _⟩ :=
    h.2.2.2.2.2.1 10 40 1005 rfl (by decide +kernel) hcond
  have hre : reactionEnd r3c6NegTr 10 = 12 := by decide +kernel
  rw [hre] at hk2
  obtain rfl : k = 11 := by omega
  cases hkc
  have hpcEq : pc = r3c6CwndRed := by
    have : congestionNow (r3c6NegTr.take 10) = some r3c6CwndRed := rfl
    rw [this] at hpc; cases hpc; rfl
  subst hpcEq
  revert hcwnd
  decide +kernel

/-- Repairing the full flight ends the previous loss window before any new send. -/
theorem loss_episode_clears_after_draining_flight :
    lossEpisode agreed (r3c6NegTr.take 7 ++
      [.received r3c6Ack1 rMore, .sent r3c6D2 sMore]) = (none, none) := by
  rfl

/-! ## `inRecovery` / `dupAcks` Reset on `.timerExpired` & DupACK Guard -/

def r3c7D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4])
def r3c7Dup1 : Rx := mkRx 20 5001 1001 fAck 5001
def r3c7Dup2 : Rx := mkRx 21 5001 1001 fAck 5001
def r3c7Dup3 : Rx := mkRx 22 5001 1001 fAck 5001
def r3c7Dup4 : Rx := mkRx 23 5001 1001 fAck 5001
def r3c7AckAdv : Rx := mkRx 1030 5001 1005 fAck 5001

def r3c7Cwnd10 : CongestionVars := { cwnd := 14600, ssthresh := 65535, smss := 1460 }
def r3c7CwndFR : CongestionVars := { cwnd := 18980, ssthresh := 14600, smss := 1460 }
def r3c7CwndTO : CongestionVars := { cwnd := 1460, ssthresh := 14600, smss := 1460 }
def r3c7CwndSS : CongestionVars := { cwnd := 2920, ssthresh := 14600, smss := 1460 }
def r3c7CwndJump : CongestionVars := { cwnd := 14600, ssthresh := 14600, smss := 1460 }

def r3c7AfterTo : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
   .congestion 11 r3c7Cwnd10, .sent r3c7D1 sMore,
   .received (mkRx 19 5001 1002 fAck 5001) rMore,
   .received (mkRx 20 5001 1002 fAck 5001) rMore,
   .received (mkRx 21 5001 1002 fAck 5001) rMore,
   .received (mkRx 22 5001 1002 fAck 5001) rMore,
   .congestion 22 r3c7CwndFR, .timerExpired 1020, .congestion 1020 r3c7CwndTO]

def r3c7PosPre : List (Entry Unit) := r3c7AfterTo ++ [.received r3c7AckAdv (rMore)]

/-- **Positive:** After entering fast recovery and hitting `.timerExpired`, `inRecovery`
resets to `false` and `dupAcks` resets to `0`, and slow-start growth `cwnd = smss → 2 * smss` on
the next advancing ACK satisfies `CongestionStepOk`. -/
theorem r3_c7_pos :
    inRecovery agreed (r3c7AfterTo.take 10) = true ∧
    inRecovery agreed r3c7AfterTo = false ∧
    dupAcks agreed r3c7AfterTo = 0 ∧
    CongestionStepOk agreed r3c7PosPre (congestionNow r3c7PosPre) r3c7CwndSS := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hpc : congestionNow r3c7PosPre = some r3c7CwndTO := rfl
  have hlt : lastTrigger r3c7PosPre = some (12, .received r3c7AckAdv rMore) := rfl
  unfold CongestionStepOk
  rw [hpc, hlt]
  dsimp only
  decide +kernel

/-- **Negative (a):** Jumping `cwnd` from `1 * smss` straight to `ssthresh = 10 * smss`
on the advancing ACK after `.timerExpired` during fast recovery violates `CongestionStepOk`. -/
theorem r3_c7_neg_jump :
    ¬ CongestionStepOk agreed r3c7PosPre (congestionNow r3c7PosPre) r3c7CwndJump := by
  have hpc : congestionNow r3c7PosPre = some r3c7CwndTO := rfl
  have hlt : lastTrigger r3c7PosPre = some (12, .received r3c7AckAdv rMore) := rfl
  unfold CongestionStepOk
  rw [hpc, hlt]
  dsimp only
  decide +kernel

def r3c7Dup4NoFrPre : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .congestion 11 { cwnd := 4380, ssthresh := 65535, smss := 1460 },
   .sent r3c7D1 (sMore),
   .received r3c7Dup1 (rMore),
   .received r3c7Dup2 (rMore),
   .received r3c7Dup3 (rMore),
   .received r3c7Dup4 (rMore)]

/-- **Negative (b):** Inflating `cwnd` on dupACK #4 when `inRecovery = false` violates
`CongestionStepOk`. -/
theorem r3_c7_neg_dup4 :
    inRecovery agreed r3c7Dup4NoFrPre = false ∧
    dupAcks agreed r3c7Dup4NoFrPre = 4 ∧
    ¬ CongestionStepOk agreed r3c7Dup4NoFrPre (congestionNow r3c7Dup4NoFrPre)
        { cwnd := 5840, ssthresh := 65535, smss := 1460 } := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hpc : congestionNow r3c7Dup4NoFrPre = some { cwnd := 4380, ssthresh := 65535, smss := 1460 } := rfl
  have hlt : lastTrigger r3c7Dup4NoFrPre = some (8, .received r3c7Dup4 rMore) := rfl
  unfold CongestionStepOk
  rw [hpc, hlt]
  dsimp only
  decide +kernel

/-! ## `EceTimerOk` × `TimerManagedOk` -/

def r3c8D1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4]) (ect := true)
def r3c8EceAll : Rx := mkRx 20 5001 1005 fAckEce 5001
def r3c8D2 : Tx := mkTx 1021 1005 5001 fAckCwr (data := [5, 6, 7, 8]) (ect := true)
def r3c8D2Early : Tx := mkTx 30 1005 5001 fAckCwr (data := [5, 6, 7, 8]) (ect := true)

def r3c8PosTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore),          -- 0
   .received ecnSynAck (rMore),   -- 1
   .sent ecnAck (sMore),          -- 2
   .congestion 11 r3c3CwndOne,    -- 3 (cwnd = 1 * smss)
   .sent r3c8D1 (sMore),          -- 4
   .received r3c8EceAll (rMore),  -- 5 (ECE=1 ACK acks ALL in-flight data)
   .timerExpired 1020,            -- 6 (earliestOutstanding = none, t = 20 + 1000)
   .sent r3c8D2 (sMore)]          -- 7 (new data after RTO timer expiry)

/-- **Positive:** With `cwnd = 1 * smss` and `ecnMayMark = true`, an `ECE = 1` ACK
acknowledging all in-flight data (`earliestOutstanding = none`), followed by `.timerExpired`
after one RTO and then a new data segment, satisfies both `EceTimerOk` and `TimerManagedOk`
simultaneously. -/
theorem r3_c8_pos :
    earliestOutstanding agreed (proj (r3c8PosTr.take 6)) = none ∧
    EceTimerOk rtoStd agreed r3c8PosTr ∧
    TimerManagedOk rtoStd agreed r3c8PosTr := by
  refine ⟨by decide +kernel, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- EceTimerOk clause 1
    intro i x m hi _ _ hecn _ c _ _ j s n hj hs _
    have hlti : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c8PosTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · have hltj : j < 8 := (List.getElem?_eq_some_iff.1 hs).1
      rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl <;>
        (dsimp only [r3c8PosTr] at hs; try cases hs)
      exact ⟨6, 1020, by omega, by omega, rfl, by decide +kernel⟩
  · -- EceTimerOk clause 2
    intro i x m hi _ _ hecn _ c _ _ k t hk htk _
    have hlti : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c8PosTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · obtain ⟨e, he, hte⟩ := Option.bind_eq_some_iff.1 htk
      have hltk : k < 8 := (List.getElem?_eq_some_iff.1 he).1
      rcases (show k = 6 ∨ k = 7 by omega) with rfl | rfl <;>
        (dsimp only [r3c8PosTr] at he; cases he; dsimp only [Entry.ecnHoldExpiry?] at hte; cases hte)
      decide +kernel
  · -- TimerManagedOk clause 1
    intro i t hi
    have hlti : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c8PosTr] at hi; try cases hi)
    right
    refine ⟨5, r3c8EceAll, rMore, r3c3CwndOne, by omega, rfl, rfl, rfl, by decide +kernel,
      rfl, by decide +kernel, ?_, by decide +kernel⟩
    intro j hj1 hj2 _ _
    omega
  · -- TimerManagedOk clause 2
    intro i j t x m hij hi hj _ _ _
    have hlti : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c8PosTr] at hi; try cases hi)
    have hltj : j < 8 := (List.getElem?_eq_some_iff.1 hj).1
    obtain rfl : j = 7 := by omega
    dsimp only [r3c8PosTr] at hj
    cases hj
    decide +kernel

def r3c8NegTr : List (Entry Unit) :=
  r3c8PosTr.take 6 ++ [.sent r3c8D2Early (sMore)]

/-- **Negative:** Sending new data before `.timerExpired` after an `ECE = 1` ACK at
`cwnd = 1 * smss` violates `EceTimerOk`. -/
theorem r3_c8_neg : ¬ EceTimerOk rtoStd agreed r3c8NegTr := by
  intro h
  obtain ⟨k, _, hk1, hk2, _⟩ :=
    h.1 5 r3c8EceAll rMore rfl rfl rfl (by decide +kernel) (by decide +kernel) r3c3CwndOne
      (by decide +kernel) (by decide +kernel) 6 r3c8D2Early (sMore)
      (by omega) rfl (by decide +kernel)
  omega

/-! ## `RecvOk` CE Handling on Dropped/Rejected and RST Segments -/

def r3m1Log : List Event := [.sent ecnSyn, .received ecnSynAck, .sent ecnAck]

def r3m1NoAckBytes : Bytes := mkWire rp lp 5001 1001 0 65535 0 [1, 2, 3, 4]

def r3m1NoAckCeRx : Rx :=
  { t := 20, bytes := r3m1NoAckBytes,
    arrival := { segment := { header := parseHeader r3m1NoAckBytes, options := [], data := payload r3m1NoAckBytes },
                 ce := true },
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .dropSilent,
           ceHonored := false } }

def r3m1RstCeRx : Rx :=
  mkRx 20 5001 1001 fRst 5001 (ce := true) (ceHonored := true) (action := .reset)

/-- **Positive:** An in-window segment with `CE = 1`, `data ≠ []`, and `ACK = 0`
(`action = .dropSilent`) with `ceHonored = false` satisfies `RecvOk` even when `ecnRequired = true`. -/
theorem r3_m1_pos :
    ecnRequired r3m1Log = true ∧
    RecvOk net exWireConfig agreed r3m1Log r3m1NoAckCeRx := by
  refine ⟨by decide +kernel, ?_⟩
  unfold RecvOk Received
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
           by decide +kernel, rfl, rfl, OptionsTolerated.nil⟩,
    rfl, by decide +kernel, Or.inl (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, (fun h => by cases h),
    (fun h => absurd h (by decide +kernel)),
    (fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel,
               fun _ _ hact => by cases hact⟩)⟩

/-- **Negative:** An `<RST>` segment with `CE = 1` and `ceHonored = true` violates `RecvOk`. -/
theorem r3_m1_neg : ¬ RecvOk net exWireConfig agreed r3m1Log r3m1RstCeRx := by
  intro h
  have hce := h.2.2.2.2.2.2.2.2.1 rfl
  revert hce
  decide +kernel


end TcpProtoSpec.TcpAuditR3Witnesses
