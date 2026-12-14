import TcpProtoSpec.TcpAuditR3Witnesses.Core

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide

/-! ## Item 29: `LossRecoveryOk` Clause 2 `max (e.segments / 2) 1` floor -/

def i29S1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4])
def i29S2 : Tx := mkTx 13 1005 5001 fAck (data := [5, 6, 7, 8])
def i29S3 : Tx := mkTx 14 1009 5001 fAck (data := [9, 10, 11, 12])
def i29S4 : Tx := mkTx 15 1013 5001 fAck (data := [13, 14, 15, 16])
def i29Retx1 : Tx := mkTx 21 1001 5001 fAck (data := [1, 2, 3, 4])
def i29New1 : Tx := mkTx 22 1005 5001 fAck (data := [5, 6, 7, 8])
def i29New4a : Tx := mkTx 22 1017 5001 fAck (data := [17, 18, 19, 20])
def i29New4b : Tx := mkTx 23 1021 5001 fAck (data := [21, 22, 23, 24])
def i29Ack1 : Rx := mkRx 30 5001 1005 fAck 5001
def i29Ack4 : Rx := mkRx 30 5001 1017 fAck 5001

def i29Pos1Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),         -- 0
   .received peerSynAck (rMore),  -- 1
   .sent synAckAck (sMore),       -- 2
   .congestion 11 r3c6CwndInit,   -- 3
   .sent i29S1 (sMore),           -- 4 (1 outstanding segment: e.segments = 1)
   .lossDetected 20 1001,         -- 5
   .congestion 20 r3c6CwndRed,    -- 6
   .sent i29Retx1 (sMore),        -- 7 (1 fast retransmit allowed by floor 1)
   .received i29Ack1 (rMore),     -- 8 (repairs episode)
   .congestion 30 r3c6CwndRed,    -- 9
   .user 31 .status]              -- 10

def i29Neg1Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),         -- 0
   .received peerSynAck (rMore),  -- 1
   .sent synAckAck (sMore),       -- 2
   .congestion 11 r3c6CwndInit,   -- 3
   .sent i29S1 (sMore),           -- 4 (e.segments = 1)
   .lossDetected 20 1001,         -- 5
   .congestion 20 r3c6CwndRed,    -- 6
   .sent i29Retx1 (sMore),        -- 7 (seg 1)
   .sent i29New1 (sMore),         -- 8 (seg 2 -> 2 > max (1 / 2) 1 = 1!)
   .received i29Ack1 (rMore),     -- 9
   .congestion 30 r3c6CwndRed,    -- 10
   .user 31 .status]              -- 11

def i29Neg4Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),         -- 0
   .received peerSynAck (rMore),  -- 1
   .sent synAckAck (sMore),       -- 2
   .congestion 11 r3c6CwndInit,   -- 3
   .sent i29S1 (sMore),           -- 4
   .sent i29S2 (sMore),           -- 5
   .sent i29S3 (sMore),           -- 6
   .sent i29S4 (sMore),           -- 7 (4 outstanding segments: e.segments = 4)
   .lossDetected 20 1001,         -- 8
   .congestion 20 r3c6CwndRed,    -- 9
   .sent i29Retx1 (sMore),        -- 10 (seg 1)
   .sent i29New4a (sMore),        -- 11 (seg 2)
   .sent i29New4b (sMore),        -- 12 (seg 3 -> 3 > max (4 / 2) 1 = 2!)
   .received i29Ack4 (rMore),     -- 13
   .congestion 30 r3c6CwndRed,    -- 14
   .user 31 .status]              -- 15

/-- **Item 29 Positive:** With `e.segments = 1`, retransmitting 1 segment during
recovery satisfies `LossRecoveryOk` (including Clause 2 `1 ≤ max (1 / 2) 1`). -/
theorem item29_loss_recovery_floor_pos :
    (lossEpisode agreed (i29Pos1Tr.take 7)).1 = some { recover := 1005, flight := 4, segments := 1 } ∧
    LossRecoveryOk agreed i29Pos1Tr := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1
    intro i t y hi _ _
    have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hi; try cases hi)
    exact ⟨6, 20, r3c6CwndRed, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · unfold RecoveryRoundOk; decide +kernel
  · -- Clause 3
    intro i x m hi hrep _
    have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hi; try cases hi)
    · exact absurd hrep (by decide +kernel)
    · exact ⟨9, 30, r3c6CwndRed, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · -- Clause 4
    intro i x m hi hrep k t c hrek hk _ _ pc hpc
    have hlti : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
    have hltk : k < 11 := (List.getElem?_eq_some_iff.1 hk).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hi; try cases hi)
    · exact absurd hrep (by decide +kernel)
    · have hre : reactionEnd i29Pos1Tr 8 = 10 := by decide +kernel
      rw [hre] at hrek
      rcases (show k = 10 by omega) with rfl
      cases hk
  · -- Clause 5
    intro i j s n x m hi hrep i' hii' hi'j hi'
    have hlti : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hi; try cases hi)
    · exact absurd hrep (by decide +kernel)
    · have hlti' : i' < 11 := (List.getElem?_eq_some_iff.1 hi').1
      rcases (show i' = 9 ∨ i' = 10 by omega) with rfl | rfl <;> cases hi'
  · -- Clause 6 + Clause 7
    refine ⟨?_, ?_⟩
    · intro i t y hi _
      dsimp only
      intro h2
      have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [i29Pos1Tr] at hi; try cases hi)
      have hep : lossEpisode agreed (i29Pos1Tr.take 5) = (none, none) := rfl
      rw [hep] at h2
      rcases h2 with ⟨h1, _⟩ | ⟨_, w, hw, _⟩
      · cases h1
      · cases hw
    · intro i _ _ _ r hi _ _ hr
      have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [i29Pos1Tr] at hi; try cases hi) <;>
        (have h1 := congrArg Option.isSome hr; simp only [Option.isSome_some] at h1; exact absurd h1 (by decide +kernel))

/-- **Item 29 Negative (a):** With `e.segments = 1`, sending 2 segments in one RTT
during recovery violates `LossRecoveryOk` Clause 2 (`2 > max (1 / 2) 1 = 1`). -/
theorem item29_loss_recovery_floor_neg_seg1 : ¬ LossRecoveryOk agreed i29Neg1Tr := by
  intro h
  have round := h.2.1
  revert round
  unfold RecoveryRoundOk
  decide +kernel

/-- **Item 29 Negative (b):** With `e.segments = 4`, sending 3 segments in one RTT
during recovery violates `LossRecoveryOk` Clause 2 (`3 > max (4 / 2) 1 = 2`). -/
theorem item29_loss_recovery_floor_neg_seg4 : ¬ LossRecoveryOk agreed i29Neg4Tr := by
  intro h
  have round := h.2.1
  revert round
  unfold RecoveryRoundOk
  decide +kernel

/-! ## Consecutive loss recovery budgets -/

def recoveryCwnd : CongestionVars := { cwnd := 1460, ssthresh := 2920, smss := 1460 }
def laterRetransmission : Tx := { i29Retx1 with t := 32 }
def finalRecoveryAck : Rx := mkRx 40 5001 1005 fAck 5001

def twoRecoveryEpisodes : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
   .congestion 11 r3c6CwndInit, .sent i29S1 sMore,
   .lossDetected 20 1001, .congestion 20 r3c6CwndRed, .sent i29Retx1 sMore,
   .timerExpired 30, .congestion 30 r3c6CwndRed,
   .lossDetected 31 1001, .congestion 31 recoveryCwnd, .sent laterRetransmission sMore,
   .received finalRecoveryAck rMore, .congestion 40 recoveryCwnd, .user 41 .status]

theorem sentRecoveryIndices {i : Nat} {s : Tx} {n : SendMore}
    (h : twoRecoveryEpisodes[i]? = some (.sent s n)) :
    i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 7 ∨ i = 12 := by
  have hBound : i < 16 := (List.getElem?_eq_some_iff.1 h).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [twoRecoveryEpisodes]

theorem receivedRecoveryIndices {i : Nat} {x : Rx} {m : RecvMore}
    (h : twoRecoveryEpisodes[i]? = some (.received x m)) : i = 1 ∨ i = 13 := by
  have hBound : i < 16 := (List.getElem?_eq_some_iff.1 h).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [twoRecoveryEpisodes]

theorem lossRecoveryIndices {i t : Nat} {y : UInt32}
    (h : twoRecoveryEpisodes[i]? = some (.lossDetected t y)) : i = 5 ∨ i = 10 := by
  have hBound : i < 16 := (List.getElem?_eq_some_iff.1 h).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [twoRecoveryEpisodes]

/-- The timeout ends the first episode without changing the outstanding
position. The two episode records match but retain distinct opening indices. -/
theorem consecutive_recovery_openings_distinct :
    (lossEpisode agreed (twoRecoveryEpisodes.take 7)).1 =
      (lossEpisode agreed (twoRecoveryEpisodes.take 12)).1 ∧
    lossEpisodeStart agreed (twoRecoveryEpisodes.take 7) = some 5 ∧
    lossEpisodeStart agreed (twoRecoveryEpisodes.take 12) = some 10 := by
  exact ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- The ACK covering the earlier retransmission follows a second episode with
the same outstanding flight. Each episode sends one segment against its cap. -/
theorem consecutive_recovery_budget_arithmetic : LossRecoveryOk agreed twoRecoveryEpisodes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t y h _ _
    rcases lossRecoveryIndices h with rfl | rfl
    · exact ⟨6, 20, r3c6CwndRed, by omega, by decide +kernel, rfl, by decide +kernel⟩
    · exact ⟨11, 31, recoveryCwnd, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · unfold RecoveryRoundOk; decide +kernel
  · intro i x m hi hRepair _
    rcases receivedRecoveryIndices hi with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hi)
      exact absurd hRepair (by decide +kernel)
    · exact ⟨14, 40, recoveryCwnd, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · intro i x m hi hRepair k t c hAfter hk _ _ pc hPc
    rcases receivedRecoveryIndices hi with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hi)
      exact absurd hRepair (by decide +kernel)
    · change 15 ≤ k at hAfter
      have hBound : k < 16 := (List.getElem?_eq_some_iff.1 hk).1
      have : k = 15 := by omega
      subst k
      cases hk
  · intro i _ _ _ x m hi hRepair k hik _ hk
    rcases receivedRecoveryIndices hi with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hi)
      exact absurd hRepair (by decide +kernel)
    · rcases sentRecoveryIndices hk with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i t y hi _
    dsimp only
    intro hLoss
    rcases lossRecoveryIndices hi with rfl | rfl
    · change ((none : Option LossEpisode).isSome = true ∧ _) ∨
        ((none : Option LossEpisode).isNone = true ∧
          ∃ w, (none : Option PrevLossWindow) = some w ∧ _) at hLoss
      rcases hLoss with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    · obtain ⟨rfl, rfl⟩ := Entry.lossDetected.inj (Option.some.inj hi)
      have hBefore : lossEpisode agreed (twoRecoveryEpisodes.take 10) =
          (none, some { start := 1005, windowEnd := 1009 }) := rfl
      rw [hBefore] at hLoss
      rcases hLoss with ⟨h, _⟩ | ⟨_, w, hw, hStart, _⟩
      · cases h
      · cases hw
        exact absurd hStart (by decide +kernel)
  · intro i _ _ _ r hi _ _ hr
    have hSample := congrArg Option.isSome hr
    simp only [Option.isSome_some] at hSample
    rcases sentRecoveryIndices hi with rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hSample (by decide +kernel)

local instance : DecidableEq LossEpisode := fun a b =>
  if h : a.recover = b.recover ∧ a.segments = b.segments ∧ a.flight = b.flight then
    isTrue (by cases a; cases b; obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
  else isFalse (fun e => by cases e; exact h ⟨rfl, rfl, rfl⟩)

/-- Comparing recovery state values would still charge both transmissions
against the earlier episode's one-segment cap. -/
theorem consecutive_recovery_equal_value_count_exceeds_cap :
    1 < ((List.range twoRecoveryEpisodes.length).filter fun k =>
      decide (7 ≤ k) && decide (k < 13) &&
      match twoRecoveryEpisodes[k]? with
      | some (Entry.sent tx _) =>
        streamSend agreed (proj (twoRecoveryEpisodes.take k)) tx.seg &&
          decide (0 < tx.seg.segLen) &&
          decide ((lossEpisode agreed (twoRecoveryEpisodes.take k)).1 =
            (lossEpisode agreed (twoRecoveryEpisodes.take 7)).1)
      | _ => false).length := by decide +kernel

def overBudgetRecovery : List (Entry Unit) :=
  twoRecoveryEpisodes.take 13 ++
    [.sent (mkTx 33 1005 5001 fAck (data := [9, 10, 11, 12])) sMore] ++
    twoRecoveryEpisodes.drop 13

/-- A second transmission in the later episode exceeds that episode's own
one-segment cap, even with the earlier episode excluded from the count. -/
theorem consecutive_recovery_excess_rejected : ¬ LossRecoveryOk agreed overBudgetRecovery := by
  intro h
  have round := h.2.1
  revert round
  unfold RecoveryRoundOk
  decide +kernel

/-! ## Windows, ISN, RTT sampling, loss recovery and close -/

/-! ### `receivePositions` trims `SYN,ACK` text to our SYN's unscaled window -/

def h2s1SynWnd4 : Tx := mkTx 1 1000 0 fSyn (window := 4)
def h2s1SynWnd0 : Tx := mkTx 1 1000 0 fSyn (window := 0)
def h2s1SynAck6 : Rx := mkRx 10 5000 1001 fSynAck 0 (data := [65, 66, 67, 68, 69, 70])

/-- **Positive & Negative:** When our SYN advertised window 4, `receivePositions`
keeps the first 4 bytes `[5001, 5002, 5003, 5004]` and trims bytes 5–6 (`5005, 5006`);
when our SYN advertised window 0, `receivePositions` keeps `[]`. -/
theorem h2_s1_receivePositions_syn_ack_trim :
    receivePositions agreed [.sent h2s1SynWnd4] h2s1SynAck6 = [5001, 5002, 5003, 5004] ∧
    (5005 : UInt32) ∉ receivePositions agreed [.sent h2s1SynWnd4] h2s1SynAck6 ∧
    receivePositions agreed [.sent h2s1SynWnd0] h2s1SynAck6 = [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Structural `IsnKeyedOk` vs cryptographic assumption `IsnPrfOk` -/

def h2LinearCfgOf (s : Nat) : LocalConfig :=
  { exWireConfig with isnOffset := fun _ lp _ => (s + lp.toNat) % 2 ^ 32 }

/-- **Positive:** `exWireCfgOf` satisfies both structural `IsnKeyedOk`
and the named cryptographic PRF assumption `IsnPrfOk`. -/
theorem h2_wall2_isn_pos : IsnKeyedOk exWireCfgOf ∧ IsnPrfOk exWireCfgOf :=
  ⟨exWireKeyed, exWirePrf⟩

/-- **Negative:** An offset `F(s, net, lp, rp) = (s + lp) mod 2^32`
depends on both secret and 4-tuple (so it passes structural `IsnKeyedOk`), yet
leaks other 4-tuples from one observation and is REJECTED by `IsnPrfOk`. -/
theorem h2_wall2_linear_passes_keyed_fails_prf :
    IsnKeyedOk h2LinearCfgOf ∧ ¬ IsnPrfOk h2LinearCfgOf := by
  constructor
  · refine ⟨fun _ _ => rfl, ⟨0, 1, exNet, 12345, 80, by decide⟩,
      ⟨0, exNet, exNet, 12345, 80, 12346, 80, by decide, by decide⟩⟩
  · intro hprf
    obtain ⟨s', heq, hne⟩ := hprf.unpredictable 0 exNet exNet 12345 80 12346 80 (by decide)
    dsimp [h2LinearCfgOf] at heq hne
    have h1 : (s' + 12345) % 4294967296 = 12345 := by simpa using heq
    have h2 : (s' + 12346) % 4294967296 = 12346 := by omega
    exact hne (by simpa using h2)

/-! ### `RttPerRttOk` Karn exemption without Timestamps -/

def f1Data1 : Tx := mkTx 20 1001 5001 fAck (data := [1, 2, 3, 4])
def f1Data2 : Tx := mkTx 21 1005 5001 fAck (data := [5, 6, 7, 8])
def f1Retx1 : Tx := mkTx 1020 1001 5001 fAck (data := [1, 2, 3, 4])
def f1AckAll : Rx := mkRx 1030 5001 1009 fAck 5001
def f1Ack1 : Rx := mkRx 30 5001 1005 fAck 5001

def f1PosKarnTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .rtt 10 9,
   .sent synAckAck (sMore),
   .sent f1Data1 (sMore),
   .sent f1Data2 (sMore),
   .sent f1Retx1 (sMore),
   .received f1AckAll (rMore),
   .user 1035 .status]

def f1NegNoRetxTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent f1Data1 (sMore),
   .received f1Ack1 (rMore),
   .user 35 .status]

def f1TsSyn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 1 0])
def f1TsSynAck : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.timestamps 10 1])
def f1TsAck : Tx := mkTx 11 1001 5001 fAck (opts := [.timestamps 11 10])
def f1TsData1 : Tx := mkTx 20 1001 5001 fAck (data := [1, 2, 3, 4]) (opts := [.timestamps 20 10])
def f1TsData2 : Tx := mkTx 21 1005 5001 fAck (data := [5, 6, 7, 8]) (opts := [.timestamps 21 10])
def f1TsRetx1 : Tx := mkTx 1020 1001 5001 fAck (data := [1, 2, 3, 4]) (opts := [.timestamps 1020 10])
def f1TsAckAll : Rx := mkRx 1030 5001 1009 fAck 5001 (opts := [.timestamps 1030 1020])

def f1NegTsTr : List (Entry Unit) :=
  [.sent f1TsSyn (sMore),
   .received f1TsSynAck (rMore),
   .sent f1TsAck (sMore),
   .sent f1TsData1 (sMore),
   .sent f1TsData2 (sMore),
   .sent f1TsRetx1 (sMore),
   .received f1TsAckAll (rMore),
   .user 1035 .status]

/-- **Positive:** Without Timestamps, a cumulative ACK covering a
retransmitted segment (`f1Retx1`) plus a sent-once segment (`f1Data2`) without
an `.rtt` sample satisfies `RttPerRttOk` per Karn's algorithm (RFC 6298 §3). -/
theorem h2_f1_rtt_per_rtt_karn_pos : RttPerRttOk agreed f1PosKarnTr := by
  intro i j s n x m hij hre hs hr hss hso hocc hkarn
  have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hs).1
  have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [f1PosKarnTr] at hr; try cases hr)
  · rcases (show i = 0 by omega) with rfl
    exact ⟨2, by omega, by decide +kernel, 10, 9, rfl⟩
  · exfalso
    have ⟨hnoRetx, hnoEv⟩ := hkarn.1 (by decide +kernel)
    have h4so := hnoRetx 4 f1Data1 sMore (by omega) rfl (by decide +kernel)
      ⟨1001, by decide +kernel, by decide +kernel, by decide +kernel⟩
    have hbad := h4so 6 (by decide) (by omega) f1Retx1 sMore rfl (by decide +kernel) 1001
      (by decide +kernel)
      (by
        intro l hl1 hl2
        rcases (show l = 5 ∨ l = 6 by omega) with rfl | rfl <;> decide +kernel)
    revert hbad; decide +kernel

/-- **Negative (a):** Without Timestamps and with NO retransmission/loss,
omitting `.rtt` on an ACK of a sent-once segment FAILS `RttPerRttOk`. -/
theorem h2_f1_rtt_per_rtt_no_retx_neg : ¬ RttPerRttOk agreed f1NegNoRetxTr := by
  intro h
  have ⟨k, hk1, hk2, t, r, hk⟩ := h 3 4 f1Data1 sMore f1Ack1 rMore
    (by omega) (by decide +kernel) rfl rfl (by decide +kernel)
    (by
      intro j hj hne z m hz _ y hy _
      have hlt : j < 4 := (List.getElem?_eq_some_iff.1 hz).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (dsimp only [f1NegNoRetxTr, List.take] at hz; try cases hz)
      · exact forall_occupies f1Data1.seg (fun y => occupies openSyn.seg y = false) (by decide +kernel) y hy
      · exact forall_occupies f1Data1.seg (fun y => occupies synAckAck.seg y = false) (by decide +kernel) y hy
      · exact absurd rfl hne)
    ⟨1001, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by
      refine ⟨?_, fun hts => absurd hts (by decide +kernel)⟩
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro i' s' n' hi' hs' hss' hocc'
        rcases (show i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 by omega) with rfl | rfl | rfl | rfl <;>
          (dsimp only [f1NegNoRetxTr] at hs'; try cases hs')
        · exfalso; rcases hocc' with ⟨y', hy1, hy2, _⟩
          have hno := forall_occupies openSyn.seg
            (fun y => outstanding (sndState agreed (proj (f1NegNoRetxTr.take 4))) y = false)
            (by decide +kernel) y' hy1
          rw [hno] at hy2; cases hy2
        · exfalso; rcases hocc' with ⟨y', hy1, _, _⟩
          exact forall_occupies synAckAck.seg (fun _ => False) (by decide +kernel) y' hy1
        · intro j hj hne z m hz _ y hy _
          have hltj : j < 4 := (List.getElem?_eq_some_iff.1 hz).1
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (dsimp only [f1NegNoRetxTr, List.take] at hz; try cases hz)
          · exact forall_occupies f1Data1.seg (fun y => occupies openSyn.seg y = false) (by decide +kernel) y hy
          · exact forall_occupies f1Data1.seg (fun y => occupies synAckAck.seg y = false) (by decide +kernel) y hy
          · exact absurd rfl hne
      · intro k e h1 h2; exfalso; omega
      · intro s' n' hs' y hy
        dsimp only [f1NegNoRetxTr, List.take] at hs'; cases hs'
        exact forall_occupies f1Data1.seg
          (fun y => lt32 y (sndState agreed (proj (f1NegNoRetxTr.take (4 + 1)))).una = true)
          (by decide +kernel) y hy)
  have hre : reactionEnd f1NegNoRetxTr 4 = 5 := by decide +kernel
  rw [hre] at hk2
  rcases (show k = 4 by omega) with rfl
  cases hk

/-- The retransmission trace also has no pending RTT sample when its
cumulative ACK covers the retransmitted and once-sent data. -/
theorem pending_rtt_samples_karn_pos : PendingRttSamplesOk agreed f1PosKarnTr := by
  intro i j s n x m hij hs hr hss hso hocc hkarn
  have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hr).1
  have hclosed : reactionEnd f1PosKarnTr j < f1PosKarnTr.length := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide +kernel | (dsimp only [f1PosKarnTr] at hr; cases hr)
  exact h2_f1_rtt_per_rtt_karn_pos i j s n x m hij hclosed hs hr hss hso hocc hkarn

/-- A quiet round of once-sent data still owes an RTT sample. -/
theorem pending_rtt_samples_no_retx_neg :
    ¬ PendingRttSamplesOk agreed f1NegNoRetxTr :=
  fun h => h2_f1_rtt_per_rtt_no_retx_neg h.rttPerRttOk

/-! ### RFC 6298 §3: the timed segment is measured once it is acknowledged

Without Timestamps, 500 octets `[ISS+1, ISS+501)` (ISS = 1000) go once. A
partial ACK of `ISS+251` does not acknowledge the segment and owes no
sample; the ACK of `ISS+501` does and owes one. -/

def f1Data500 : Tx := mkTx 20 1001 5001 fAck (data := List.replicate 500 7)
def f1AckPart : Rx := mkRx 50 5001 1251 fAck 5001
def f1AckWhole : Rx := mkRx 50 5001 1501 fAck 5001

/-- The handshake (its SYN sampled), the 500 octets, then the ACK `ack`. -/
def f1CoverTr (ack : Rx) : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .rtt 10 9,
   .sent synAckAck (sMore),
   .sent f1Data500 (sMore),
   .received ack (rMore),
   .user 55 .status]

/-- The partial ACK of `ISS+251` makes no Karn sample of the 500 octets
possible: its last octets `ISS+251 ..` stay unacknowledged. -/
theorem f1_partial_ack_no_sampling : ¬ RttSamplingPossible agreed (f1CoverTr f1AckPart) 4 5 := by
  intro h
  have whole := (h.1 (by decide +kernel)).2.2 f1Data500 sMore rfl 1251 (by decide +kernel)
  revert whole; decide +kernel

/-- **Partial ACK, positive:** the log with no sample after the partial ACK
of `ISS+251` meets `RttPerRttOk`. -/
theorem f1_partial_ack_owes_none : RttPerRttOk agreed (f1CoverTr f1AckPart) := by
  intro i j s n x m hij hre hs hr hss hso hocc hkarn
  have hltj : j < 7 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [f1CoverTr] at hr; try cases hr)
  · rcases (show i = 0 by omega) with rfl
    exact ⟨2, by omega, by decide +kernel, 10, 9, rfl⟩
  · exfalso
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [f1CoverTr] at hs; try cases hs)
    · rcases hocc with ⟨y, hy1, hy2, _⟩
      have hno := forall_occupies openSyn.seg
        (fun y => outstanding (sndState agreed (proj ((f1CoverTr f1AckPart).take 5))) y = false)
        (by decide +kernel) y hy1
      rw [hno] at hy2; cases hy2
    · rcases hocc with ⟨y, hy1, _, _⟩
      exact forall_occupies synAckAck.seg (fun _ => False) (by decide +kernel) y hy1
    · exact f1_partial_ack_no_sampling hkarn

/-- **Whole ACK, negative:** the ACK of `ISS+501` acknowledges every octet of
the once-sent 500; a log with no sample after it fails `RttPerRttOk`. -/
theorem f1_whole_ack_owes_one : ¬ RttPerRttOk agreed (f1CoverTr f1AckWhole) := by
  intro h
  have ⟨k, hk1, hk2, t, r, hk⟩ := h 4 5 f1Data500 sMore f1AckWhole rMore
    (by omega) (by decide +kernel) rfl rfl (by decide +kernel)
    (by
      intro j hj hne z m hz _ y hy _
      have hlt : j < 5 := (List.getElem?_eq_some_iff.1 hz).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [f1CoverTr, List.take] at hz; try cases hz)
      · exact forall_occupies f1Data500.seg (fun y => occupies openSyn.seg y = false)
          (by decide +kernel) y hy
      · exact forall_occupies f1Data500.seg (fun y => occupies synAckAck.seg y = false)
          (by decide +kernel) y hy
      · exact absurd rfl hne)
    ⟨1001, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by
      refine ⟨?_, fun hts => absurd hts (by decide +kernel)⟩
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro i' s' n' hi' hs' hss' hocc'
        rcases (show i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 ∨ i' = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [f1CoverTr] at hs'; try cases hs')
        · exfalso; rcases hocc' with ⟨y', hy1, hy2, _⟩
          have hno := forall_occupies openSyn.seg
            (fun y => outstanding (sndState agreed (proj ((f1CoverTr f1AckWhole).take 5))) y = false)
            (by decide +kernel) y' hy1
          rw [hno] at hy2; cases hy2
        · exfalso; rcases hocc' with ⟨y', hy1, _, _⟩
          exact forall_occupies synAckAck.seg (fun _ => False) (by decide +kernel) y' hy1
        · intro j hj hne z m hz _ y hy _
          have hltj : j < 5 := (List.getElem?_eq_some_iff.1 hz).1
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [f1CoverTr, List.take] at hz; try cases hz)
          · exact forall_occupies f1Data500.seg (fun y => occupies openSyn.seg y = false)
              (by decide +kernel) y hy
          · exact forall_occupies f1Data500.seg (fun y => occupies synAckAck.seg y = false)
              (by decide +kernel) y hy
          · exact absurd rfl hne
      · intro k e h1 h2; exfalso; omega
      · intro s' n' hs' y hy
        dsimp only [f1CoverTr, List.take] at hs'; cases hs'
        exact forall_occupies f1Data500.seg
          (fun y => lt32 y (sndState agreed (proj ((f1CoverTr f1AckWhole).take (5 + 1)))).una = true)
          (by decide +kernel) y hy)
  have hre : reactionEnd (f1CoverTr f1AckWhole) 5 = 6 := by decide +kernel
  rw [hre] at hk2
  rcases (show k = 5 by omega) with rfl
  cases hk

/-- With Timestamps, the cumulative ACK of `f1NegTsTr` echoes `1020`, the
TSval of the retransmission sent 10 ms before it: a sample is possible and
owed (RFC 7323 §4.1). -/
theorem f1_ts_echo_recent : RttSamplingPossible agreedTs f1NegTsTr 4 6 :=
  ⟨fun hts => absurd hts (by decide +kernel), fun _ =>
    ⟨f1TsAckAll, rMore, rfl, (1030, 1020), by decide +kernel, 5, f1TsRetx1, sMore, by omega, rfl,
      by decide +kernel, by decide, by decide, (1020, 10), by decide +kernel, rfl⟩⟩

/-- **Negative (b):** WITH Timestamps (`agreedTs`), Karn's exemption does
NOT apply, so omitting `.rtt` after a retransmission FAILS `RttPerRttOk`. -/
theorem h2_f1_rtt_per_rtt_ts_neg : ¬ RttPerRttOk agreedTs f1NegTsTr := by
  intro h
  have ⟨k, hk1, hk2, t, r, hk⟩ := h 4 6 f1TsData2 sMore f1TsAckAll rMore
    (by omega) (by decide +kernel) rfl rfl (by decide +kernel)
    (by
      intro j hj hne z m hz _ y hy _
      have hlt : j < 6 := (List.getElem?_eq_some_iff.1 hz).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [f1NegTsTr, List.take] at hz; try cases hz) <;>
        (try exact absurd rfl hne) <;>
        exact forall_occupies f1TsData2.seg (fun y => occupies _ y = false) (by decide +kernel) y hy)
    ⟨1005, by decide +kernel, by decide +kernel, by decide +kernel⟩
    f1_ts_echo_recent
  have hre : reactionEnd f1NegTsTr 6 = 7 := by decide +kernel
  rw [hre] at hk2
  rcases (show k = 5 ∨ k = 6 by omega) with rfl | rfl <;> cases hk

/-- The cumulative ACK of `f1NegTsTr` with TSecr `echo`, arriving at `t`. -/
def f1TsAckEcho (t : Nat) (echo : UInt32) : Rx :=
  mkRx t 5001 1009 fAck 5001 (opts := [.timestamps 1030 echo])

/-- `f1NegTsTr` with that ACK in place of `f1TsAckAll`. -/
def f1TsEchoTr (t : Nat) (echo : UInt32) : List (Entry Unit) :=
  [.sent f1TsSyn (sMore),
   .received f1TsSynAck (rMore),
   .sent f1TsAck (sMore),
   .sent f1TsData1 (sMore),
   .sent f1TsData2 (sMore),
   .sent f1TsRetx1 (sMore),
   .received (f1TsAckEcho t echo) (rMore),
   .user (t + 5) .status]

/-- No TSval this end sent before index 6 is `echo` (they are `1`, `11`,
`20`, `21` and `1020`), or none was sent less than 2^31 ms before `t`:
`RttSamplingPossible` fails at the ACK, so no sample is owed. -/
theorem f1_ts_echo_not_recent (t : Nat) (echo : UInt32)
    (stale : ∀ k (s : Tx) (n : SendMore), k < 6 → (f1TsEchoTr t echo)[k]? = some (.sent s n) →
      s.t ≤ t → t - s.t < 2147483648 → ∀ v ∈ s.seg.tsValues, v.1 ≠ echo) :
    ¬ RttSamplingPossible agreedTs (f1TsEchoTr t echo) 4 6 := by
  intro h
  have prefix7 : (f1TsEchoTr t echo).take (6 + 1) =
      f1NegTsTr.take 6 ++ [.received (f1TsAckEcho t echo) (rMore)] := rfl
  obtain ⟨x, m, hx, q, hq, k, s, n, hk, hs, -, hle, hage, v, hv, heq⟩ :=
    h.2 (by
      rw [prefix7]
      unfold proj
      rw [List.filterMap_append]
      exact tsOkNow_append_of_true _ (by decide +kernel))
  obtain ⟨rfl, rfl⟩ : x = f1TsAckEcho t echo ∧ m = rMore := by
    simp only [f1TsEchoTr, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Entry.received.injEq] at hx
    exact ⟨hx.1.symm, hx.2.symm⟩
  have hq' : q = (1030, echo) := by
    have h := hq
    simp [f1TsAckEcho, mkRx, mkSeg, Segment.tsValues] at h
    exact h.symm
  subst hq'
  exact stale k s n hk hs hle hage v (List.mem_of_mem_head? hv) heq

/-- **Positive (echo of no sent TSval):** the ACK at `t = 1030` echoes
`999`, which this end never sent; it gives no valid measurement and owes no
sample. -/
theorem h2_f1_ts_echo_unsent_exempt :
    ¬ RttSamplingPossible agreedTs (f1TsEchoTr 1030 999) 4 6 := by
  refine f1_ts_echo_not_recent 1030 999 ?_
  intro k s n hk hs _ _
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [f1TsEchoTr] at hs; try cases hs) <;>
    decide +kernel

/-- **Positive (echo 2^31 ms old):** the ACK echoes `1020`, the TSval of
the retransmission sent at `1020`, but arrives at `1020 + 2^31`; that echo
is not before the clock in 32-bit order and owes no sample. -/
theorem h2_f1_ts_echo_old_exempt :
    ¬ RttSamplingPossible agreedTs (f1TsEchoTr (1020 + 2147483648) 1020) 4 6 := by
  refine f1_ts_echo_not_recent _ 1020 ?_
  intro k s n hk hs _ hage
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [f1TsEchoTr] at hs; try cases hs) <;>
    first
    | decide +kernel
    | (exfalso; revert hage; decide +kernel)

/-! ### `RttSamplesOk` Timestamps disjunct: RFC 7323 §4.1 `TSclock - TSecr` -/

/- RFC 7323 §4.1, verbatim:

   These TSval values are echoed in TSecr values in the reverse
   direction.  The difference between a received TSecr value and the
   current timestamp clock value provides an RTT measurement.
-/

def f3DataD : Tx := mkTx 200 1001 5001 fAck (data := [65, 66]) (opts := [.timestamps 200 10])
def f3PeerData : Rx := mkRx 300 5001 1001 fAck 5001 (data := [67, 68]) (opts := [.timestamps 300 200])
def f3PureAck : Tx := mkTx 300 1003 5003 fAck (opts := [.timestamps 300 300])

/-- The advancing ACK of `D` at `t = 500` with TSecr `echo`; `exWireConfig`'s
timestamp clock reads `500` then, so the decision's sample is `500 - echo`
in 32-bit arithmetic. -/
def f3Ack (echo : UInt32) : Rx :=
  mkRx 500 5003 1003 fAck 5003 (opts := [.timestamps 500 echo]) (tsVal := some 500)
    (rttSampleTicks := some (500 - echo))

def f3Prefix : List (Entry Unit) :=
  [.sent f1TsSyn (sMore),
   .received f1TsSynAck (rMore),
   .sent f1TsAck (sMore),
   .sent f3DataD (sMore),
   .received f3PeerData (rMore),
   .sent f3PureAck (sMore)]

/-- The log: the prefix, the ACK echoing `echo`, and the sample `r`. -/
def f3Tr (echo : UInt32) (r : Nat) : List (Entry Unit) :=
  f3Prefix ++ [.received (f3Ack echo) (rMore), .rtt 500 r]

/-- **Positive (echo of a TSval we sent):** in a 1-lost-ACK
bidirectional trace with Timestamps, the advancing ACK echoes the TSval
(`300`) of our earlier pure ACK (`f3PureAck` at `t = 300`); the sample
`.rtt 500 200` is the clock (`500`) less the echo, and meets `RttmOk` and
`RttSamplesOk` (RFC 7323 §4.1). -/
theorem h2_f3_rtt_samples_pure_ack_ts_pos :
    RttmOk exNet exWireConfig agreedTs (proj f3Prefix) (f3Ack 300) ∧
    RttSamplesOk agreedTs (f3Tr 300 200) := by
  refine ⟨by decide +kernel, ?_⟩
  intro k t r hk
  have hlt : k < 8 := (List.getElem?_eq_some_iff.1 hk).1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [f3Tr, f3Prefix] at hk; try cases hk)
  refine ⟨6, f3Ack 300, rMore, by omega, rfl, by decide +kernel, by decide +kernel, ?_⟩
  right
  exact ⟨by decide +kernel, 500 - 300, rfl, by decide, by decide⟩

/-- **Positive (an echo we never sent):** this end sent the TSvals
`1`, `11`, `200` and `300`, never `495`; an advancing ACK echoing `495` at
`t = 500` gives the sample `500 - 495 = 5`, which meets `RttmOk` and
`RttSamplesOk`: the measurement is the clock less the echo, whatever the
echo, while its age is below 2^31. -/
theorem h2_f3_rtt_samples_unsent_echo_pos :
    (∀ (i : Nat) (s : Tx) (n : SendMore), f3Prefix[i]? = some (Entry.sent s n) →
      ∀ v ∈ s.seg.tsValues, v.1 ≠ 495) ∧
    RttmOk exNet exWireConfig agreedTs (proj f3Prefix) (f3Ack 495) ∧
    RttSamplesOk agreedTs (f3Tr 495 5) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro i s n hi
    have hlt : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [f3Prefix] at hi; try cases hi) <;>
      decide +kernel
  · intro k t r hk
    have hlt : k < 8 := (List.getElem?_eq_some_iff.1 hk).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [f3Tr, f3Prefix] at hk; try cases hk)
    refine ⟨6, f3Ack 495, rMore, by omega, rfl, by decide +kernel, by decide +kernel, ?_⟩
    right
    exact ⟨by decide +kernel, 500 - 495, rfl, by decide, by decide⟩

/-- **Negative (age at or above 2^31):** an advancing ACK echoing
`501` at `t = 500` (an echo after the clock) has the 32-bit difference
`2^32 - 1`. `RttmOk` alone allows that update, but it is no RTT sample:
`RttSamplesOk` rejects `.rtt 500 (2^32 - 1)`. -/
theorem h2_f3_rtt_samples_old_echo_neg :
    RttmOk exNet exWireConfig agreedTs (proj f3Prefix) (f3Ack 501) ∧
    ¬ RttSamplesOk agreedTs (f3Tr 501 4294967295) := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  obtain ⟨j, x, m, hj, hlt, _, _, hdisj⟩ := h 7 500 4294967295 rfl
  have hj6 : j = 6 ∧ x = f3Ack 501 := by
    have hlt' : lastTrigger ((f3Tr 501 4294967295).take 7) =
        some (6, .received (f3Ack 501) rMore) := rfl
    rw [hlt'] at hlt
    have := Option.some.inj hlt
    exact ⟨(Prod.mk.inj this).1.symm, by cases (Prod.mk.inj this).2; rfl⟩
  rcases hj6 with ⟨rfl, rfl⟩
  rcases hdisj with ⟨i, s, n, hi, hs, _, _, hr, _⟩ | ⟨_, ticks, hticks, hage, _⟩
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [f3Tr, f3Prefix] at hs; try cases hs) <;>
      (simp [f3Ack, f1TsSyn, f1TsAck, f3DataD, f3PureAck, mkTx, mkRx] at hr)
  · have : ticks = 500 - 501 := (Option.some.inj hticks).symm
    subst this
    revert hage
    decide

/-! ### the <SYN,ACK>'s timestamp sample

RFC 7323 §3.2: a <SYN,ACK> carrying TSopt answering our TSopt SYN agrees
Timestamps; §4.1: its TSecr echoes our SYN's TSval. Timestamps are read over
the log through the <SYN,ACK>, as `RttmOk` reads them. -/

def f3bSyn1 : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 1 0])
def f3bSyn2 : Tx := mkTx 1001 1000 0 fSyn (opts := [.timestamps 1001 0])

/-- The <SYN,ACK> at `t`, echoing `echo`, with the sample `t - echo`. -/
def f3bSynAck (t : Nat) (echo : UInt32) : Rx :=
  mkRx t 5000 1001 fSynAck 0 (opts := [.timestamps (UInt32.ofNat t) echo])
    (tsVal := some (UInt32.ofNat t)) (rttSampleTicks := some (UInt32.ofNat t - echo))

/-- Our SYN, its retransmission, the <SYN,ACK> echoing the first SYN's TSval
`1` at `1010`, and the sample `1009`. -/
def f3bRetxTr : List (Entry Unit) :=
  [.sent f3bSyn1 (sMore), .sent f3bSyn2 (sMore), .received (f3bSynAck 1010 1) (rMore),
   .rtt 1010 1009]

/-- **Positive (retransmitted SYN, echoed):** Timestamps are not yet in
force before the <SYN,ACK> (no peer SYN), and Karn rules out the
retransmitted SYN; the <SYN,ACK> agrees Timestamps and its TSecr gives the
sample `1009`, which meets `RttSamplesOk` (RFC 7323 §3.2, §4.1). -/
theorem h2_f3b_synack_retx_echo_pos :
    tsOkNow agreedTs (proj (f3bRetxTr.take 2)) = false ∧
    RttSamplesOk agreedTs f3bRetxTr := by
  refine ⟨by decide +kernel, ?_⟩
  intro k t r hk
  have hlt : k < 4 := (List.getElem?_eq_some_iff.1 hk).1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (dsimp only [f3bRetxTr] at hk; try cases hk)
  refine ⟨2, f3bSynAck 1010 1, rMore, by omega, rfl, by decide +kernel, by decide +kernel, ?_⟩
  right
  exact ⟨by decide +kernel, UInt32.ofNat 1010 - 1, rfl, by decide, by decide⟩

/-- Our SYN, sent once with TSval `1`, and a <SYN,ACK> echoing it `2^31` ms
later, with no sample after it. -/
def f3bOldTr : List (Entry Unit) :=
  [.sent f3bSyn1 (sMore), .received (f3bSynAck (1 + 2147483648) 1) (rMore),
   .user (2 + 2147483648) .status]

/-- **Positive (echo 2^31 ms old):** the <SYN,ACK> agrees Timestamps,
and its echo of our once-sent SYN's TSval is `2^31` ms old: no valid
measurement, so no sample is owed (`PendingRttSamplesOk` holds with no `.rtt`
entry), although Karn alone would owe one. -/
theorem h2_f3b_synack_old_echo_exempt :
    tsOkNow agreedTs (proj (f3bOldTr.take 1)) = false ∧
    ¬ RttSamplingPossible agreedTs f3bOldTr 0 1 ∧
    PendingRttSamplesOk agreedTs f3bOldTr := by
  have hno : ∀ i, ¬ RttSamplingPossible agreedTs f3bOldTr i 1 := by
    intro i h
    obtain ⟨x, m, hx, q, hq, k, s, n, hk, hs, -, hle, hage, v, hv, heq⟩ :=
      h.2 (by decide +kernel)
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨rfl, rfl⟩ : x = f3bSynAck (1 + 2147483648) 1 ∧ m = rMore := by
      simp only [f3bOldTr, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hx
      exact ⟨hx.1.symm, hx.2.symm⟩
    simp only [f3bOldTr, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    revert hage
    decide +kernel
  refine ⟨by decide +kernel, hno 0, ?_⟩
  intro i j s n x m hij hs hr _ _ _ hsamp
  have hltj : j < 3 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · omega
  · exact absurd hsamp (hno i)
  · dsimp only [f3bOldTr] at hr; cases hr


end TcpProtoSpec.TcpAuditR3Witnesses
