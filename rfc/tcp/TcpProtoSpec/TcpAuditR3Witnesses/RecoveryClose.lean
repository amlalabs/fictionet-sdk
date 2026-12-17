import TcpProtoSpec.TcpAuditR3Witnesses.RetransR1
import TcpProtoSpec.TcpAuditR3Witnesses.LossRtt

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide

/-! ### `LossRecoveryOk` Clauses 4 & 5 end at a post-repair `cwnd` reduction -/

def f5PostCwnd : CongestionVars := { cwnd := 4380, ssthresh := 17520, smss := 1460 }
def f5Slow1 : CongestionVars := { cwnd := 5840, ssthresh := 17520, smss := 1460 }
def f5Slow2 : CongestionVars := { cwnd := 7300, ssthresh := 17520, smss := 1460 }
def f5Slow3 : CongestionVars := { cwnd := 8760, ssthresh := 17520, smss := 1460 }
def f5RepairCwnd : CongestionVars := { cwnd := 17520, ssthresh := 17520, smss := 1460 }
def f5BigJump : CongestionVars := { cwnd := 20440, ssthresh := 17520, smss := 1460 }
def f5PostS1 : Tx := mkTx 10000 1005 5001 fAck (data := [1, 2, 3, 4])
def f5PostS2 : Tx := mkTx 10001 1009 5001 fAck (data := [5, 6, 7, 8])
def f5PostS3 : Tx := mkTx 10002 1013 5001 fAck (data := [9, 10, 11, 12])
def f5PostA1 : Rx := mkRx 10010 5001 1009 fAck 5001
def f5PostA2 : Rx := mkRx 10011 5001 1013 fAck 5001
def f5PostA3 : Rx := mkRx 10012 5001 1017 fAck 5001

def f5IdlePosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent i29S1 (sMore),
   .congestion 10 { cwnd := 35040, ssthresh := 65535, smss := 1460 },
   .lossDetected 20 1001,
   .congestion 20 { cwnd := 21900, ssthresh := 17520, smss := 1460 },
   .sent i29Retx1 (sMore),
   .received i29Ack1 (rMore),
   .congestion 30 f5RepairCwnd,
   -- Idle restart at t = 10000 lowers cwnd 17520 -> 4380 (< ssthresh), after reactionEnd!
   .user 10000 .status,
   .congestion 10000 f5PostCwnd,
   .sent f5PostS1 (sMore),
   .sent f5PostS2 (sMore),
   .sent f5PostS3 (sMore),
   .received f5PostA1 (rMore),
   .congestion 10010 f5Slow1,
   .received f5PostA2 (rMore),
   .congestion 10011 f5Slow2,
   .received f5PostA3 (rMore),
   .congestion 10012 f5Slow3,
   .user 10020 .status]

def f5JumpNegTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent i29S1 (sMore),
   .congestion 10 { cwnd := 35040, ssthresh := 65535, smss := 1460 },
   .lossDetected 20 1001,
   .congestion 20 { cwnd := 21900, ssthresh := 17520, smss := 1460 },
   .sent i29Retx1 (sMore),
   .received i29Ack1 (rMore),
   .congestion 30 f5RepairCwnd,
   .sent f5PostS1 (sMore),
   .received f5PostA1 (rMore),
   .congestion 10010 f5BigJump,
   .user 10020 .status]

/-- **Positive:** After a repairing ACK (`i = 8`), an idle restart at
index 11 (past `reactionEnd f5IdlePosTr 8 = 10`) lowers `cwnd` from `17520` to
`4380 < ssthresh`; subsequent ACKs growing `cwnd` in slow start (`+1460` per
ACK, `+4380` in one RTT) satisfy `LossRecoveryOk` Clauses 4 & 5. -/
theorem h2_f5_post_repair_idle_restart_pos :
    (∀ i x m, f5IdlePosTr[i]? = some (.received x m) → repairs agreed (f5IdlePosTr.take i) x = true →
      ∀ k t c, reactionEnd f5IdlePosTr i ≤ k → f5IdlePosTr[k]? = some (.congestion t c) →
      cubicOn (f5IdlePosTr.take k) = false →
      (∀ j, i < j → j < k → ∀ e, f5IdlePosTr[j]? = some e →
        (match e with
         | .lossDetected _ _ | .timerExpired _ => False
         | .congestion _ c' =>
             reactionEnd f5IdlePosTr i ≤ j →
             ∀ pc', congestionNow (f5IdlePosTr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      ∀ pc, congestionNow (f5IdlePosTr.take k) = some pc → c.cwnd ≤ pc.cwnd + c.smss) ∧
    (∀ i j s n x m, f5IdlePosTr[i]? = some (.received x m) → repairs agreed (f5IdlePosTr.take i) x = true →
      ∀ i', i < i' → i' < j → f5IdlePosTr[i']? = some (.sent s n) →
      streamSend agreed (proj (f5IdlePosTr.take i')) s.seg = true →
      ∀ x' m', f5IdlePosTr[j]? = some (.received x' m') →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState agreed (proj (f5IdlePosTr.take j))) y = true ∧
        lt32 y (sndState agreed (proj (f5IdlePosTr.take (j + 1)))).una = true) →
      let hi := reactionEnd f5IdlePosTr j - 1
      (∀ k, i < k → k ≤ hi → ∀ e, f5IdlePosTr[k]? = some e →
        (match e with
         | .lossDetected _ _ | .timerExpired _ => False
         | .congestion _ c' =>
             reactionEnd f5IdlePosTr i ≤ k →
             ∀ pc', congestionNow (f5IdlePosTr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range f5IdlePosTr.length).filter (fun k => i' < k ∧ k ≤ hi)).map fun k =>
        match f5IdlePosTr[k]?, congestionNow (f5IdlePosTr.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (f5IdlePosTr.take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange f5IdlePosTr i' hi) := by
  constructor
  · intro i x m hi hrep k t c hrek hk _ hno pc hpc
    have hlti : i < 22 := (List.getElem?_eq_some_iff.1 hi).1
    have hltk : k < 22 := (List.getElem?_eq_some_iff.1 hk).1
    have hi8 : i = 8 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
        i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [f5IdlePosTr] at hi; try cases hi) <;>
        (try exact absurd hrep (by decide +kernel)); rfl
    subst hi8
    have hre8 : reactionEnd f5IdlePosTr 8 = 10 := by decide +kernel
    rw [hre8] at hrek
    by_cases hk11 : k = 11
    · subst hk11
      cases hk
      have hpc' : congestionNow (f5IdlePosTr.take 11) = some f5RepairCwnd := by decide +kernel
      rw [hpc'] at hpc; cases hpc; decide +kernel
    · have hkgt : 11 < k := by
        rcases (show k = 10 ∨ k = 11 ∨ 11 < k by omega) with rfl | rfl | hgt
        · cases hk
        · exact absurd rfl hk11
        · exact hgt
      exfalso
      have h11 := hno 11 (by omega) hkgt (.congestion 10000 f5PostCwnd) rfl
        (by rw [hre8]; omega) f5RepairCwnd (by decide +kernel)
      revert h11; decide +kernel
  · intro i j s n x m hi hrep i' hii' hi'j hi' _ x' m' hj _
    dsimp only
    intro hno
    have hlti : i < 22 := (List.getElem?_eq_some_iff.1 hi).1
    have hltj : j < 22 := (List.getElem?_eq_some_iff.1 hj).1
    have hi8 : i = 8 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
        i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [f5IdlePosTr] at hi; try cases hi) <;>
        (try exact absurd hrep (by decide +kernel)); rfl
    subst hi8
    have hre8 : reactionEnd f5IdlePosTr 8 = 10 := by decide +kernel
    have hjge : 15 ≤ j := by
      rcases (show j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ 15 ≤ j by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
        (try (dsimp only [f5IdlePosTr] at hj; cases hj)); exact hge
    have hjlt : j < 22 := (List.getElem?_eq_some_iff.1 hj).1
    have hre_ge : 16 ≤ reactionEnd f5IdlePosTr j := by
      rcases (show j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exfalso
    have h11 := hno 11 (by omega) (by omega) (.congestion 10000 f5PostCwnd) rfl
    have h11' := h11 (by rw [hre8]; omega) f5RepairCwnd (by decide +kernel)
    revert h11'; decide +kernel

/-- **Negative:** After a repairing ACK with no intervening loss, timeout,
or `cwnd` reduction, growing `cwnd` by `2 * SMSS` in a single ACK (`17520 -> 20440`)
FAILS `LossRecoveryOk` Clause 4. -/
theorem h2_f5_post_repair_big_jump_neg : ¬ LossRecoveryOk agreed f5JumpNegTr := by
  intro h
  have hcl := h.2.2.2.1 8 i29Ack1 rMore rfl (by decide +kernel) 12 10010 f5BigJump
    (by decide +kernel) rfl (by decide +kernel)
    (by
      intro j hj1 hj2 e he
      rcases (show j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl <;>
        (dsimp only [f5JumpNegTr] at he; cases he)
      · intro hre; exfalso; revert hre; decide +kernel
      · trivial
      · trivial)
    f5RepairCwnd (by decide +kernel)
  revert hcl
  decide +kernel

/-! ### `RetransmitTimingOk` episode exemption requires loss evidence -/

def f7Data2 : Tx := mkTx 11 1005 5001 fAck (data := [5, 6, 7, 8])
def f7BogusHoleRetx : Tx := mkTx 25 1005 5001 fAck (data := [5, 6, 7, 8])

def f7NegUnbackedHoleTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent i29S1 (sMore),
   .sent f7Data2 (sMore),
   .lossDetected 20 1001,
   .sent f7BogusHoleRetx (sMore)]

def f7DupAck : Rx := mkRx 15 5001 1001 fAck 5001
def f7FastRetxUna : Tx := mkTx 25 1001 5001 fAck (data := [1, 2, 3, 4])

def f7PosBackedUnaTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent i29S1 (sMore),
   .sent f7Data2 (sMore),
   .received f7DupAck (rMore),
   .received f7DupAck (rMore),
   .received f7DupAck (rMore),
   .lossDetected 20 1001,
   .sent f7FastRetxUna (sMore)]

/-- **Positive:** Retransmitting `SND.UNA` (`1001`) during a loss episode
after 3 duplicate ACKs satisfies `RetransmitTimingOk`. -/
theorem h2_f7_retrans_backed_una_pos : RetransmitTimingOk rtoStd agreed f7PosBackedUnaTr := by
  intro pe hmem
  simp only [f7PosBackedUnaTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _ y hret; exfalso; exact absurd hret (by rw [retransmits_none _ _ _ (Or.inl rfl)]; decide)
  · trivial
  · intro _ y hret; exfalso
    simp only [retransmits, Bool.and_eq_true] at hret
    obtain ⟨k, hk, _⟩ := inRange32_some hret.1.2
    have : synAckAck.seg.segLen = 0 := rfl
    omega
  · intro _ y hret; exfalso
    simp only [retransmits, Bool.and_eq_true] at hret
    have hnot : outstanding (sndState agreed (proj ([] ++ [Entry.sent openSyn sMore] ++ [Entry.received peerSynAck rMore] ++ [Entry.sent synAckAck sMore]))) y = false :=
      forall_occupies i29S1.seg
        (fun z => outstanding (sndState agreed (proj (f7PosBackedUnaTr.take 3))) z = false)
        (by decide +kernel) y hret.1.2
    rw [hnot] at hret; cases hret.2
  · intro _ y hret; exfalso
    simp only [retransmits, Bool.and_eq_true] at hret
    have hnot : outstanding (sndState agreed (proj ([] ++ [Entry.sent openSyn sMore] ++ [Entry.received peerSynAck rMore] ++ [Entry.sent synAckAck sMore] ++ [Entry.sent i29S1 sMore]))) y = false :=
      forall_occupies f7Data2.seg
        (fun z => outstanding (sndState agreed (proj (f7PosBackedUnaTr.take 4))) z = false)
        (by decide +kernel) y hret.1.2
    rw [hnot] at hret; cases hret.2
  · trivial
  · trivial
  · trivial
  · trivial
  · intro _ y _
    left
    refine ⟨by decide +kernel, Or.inl ⟨?_, Or.inr ⟨by decide +kernel, Or.inl (by decide +kernel)⟩⟩⟩
    unfold episodeRetransmitted
    have hld : (prefixes (f7PosBackedUnaTr.take 9)).foldl (fun (acc : Option (LossEpisode × List UInt32)) pe =>
        match pe.2 with
        | .lossDetected _ _ =>
          match (lossEpisode agreed pe.1).1 with
          | some _ => acc
          | none =>
            match (lossEpisode agreed (pe.1 ++ [pe.2])).1 with
            | some ep => some (ep, [])
            | none => none
        | _ => acc) none = none ∨ True := Or.inr trivial
    simp only [prefixes, prefixesAux, List.foldl_cons, List.foldl_nil,
      List.nil_append, List.cons_append]
    have h1 : (lossEpisode agreed (([Entry.sent openSyn sMore, Entry.received peerSynAck rMore,
        Entry.sent synAckAck sMore, Entry.sent i29S1 sMore, Entry.sent f7Data2 sMore,
        Entry.received f7DupAck rMore, Entry.received f7DupAck rMore, Entry.received f7DupAck rMore]) : List (Entry Unit))).1 = none := by
      decide +kernel
    simp [h1]

/-- **Negative:** Retransmitting a non-`SND.UNA` hole (`seq = 1005` while
`SND.UNA = 1001`) during a loss episode with NO `sackIsLost` evidence and before
1 RTO FAILS `RetransmitTimingOk`. -/
theorem h2_f7_retrans_unbacked_hole_neg : ¬ RetransmitTimingOk rtoStd agreed f7NegUnbackedHoleTr := by
  intro h
  have hmem : (f7NegUnbackedHoleTr.take 6, Entry.sent f7BogusHoleRetx sMore) ∈
      prefixes f7NegUnbackedHoleTr := by
    have heq : f7NegUnbackedHoleTr = f7NegUnbackedHoleTr.take 6 ++ [.sent f7BogusHoleRetx sMore] := rfl
    rw [heq]; exact mem_prefixes_last _ _
  have hcl := h _ hmem (by decide +kernel) 1005 (by decide +kernel)
  rcases hcl with ⟨_, ⟨_, hev⟩ | ⟨hpart, _⟩⟩ | ⟨t0, r0, hls, htime, _⟩ | ⟨j, tj, nj, hj, _⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ |
    ⟨gk, gt, _, hgk, _⟩
  · rcases hev with hsack | ⟨huna, _⟩
    · revert hsack; decide +kernel
    · revert huna; decide +kernel
  · revert hpart; decide +kernel
  · have hls' : lastSend rtoStd agreed (f7NegUnbackedHoleTr.take 6) 1005 = some (11, 1000) := by
      decide +kernel
    rw [hls'] at hls
    have := Option.some.inj hls
    rcases Prod.mk.inj this with ⟨rfl, rfl⟩
    revert htime; decide +kernel
  · exact absurd hj (getElem?_ne_pathMtuReduced (by decide +kernel) _ _ _)
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-! ### Active close starts at `CLOSE` call (even while FIN is queued) -/

def c4PeerFin : Rx := mkRx 20 5001 1001 fAckFin 5001
def c4OurFin : Tx := mkTx 25 1001 5002 fAckFin
def c4PeerAck : Rx := mkRx 30 5002 1002 fAck 5002

def c4ActiveTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .user 15 .close,
   .received c4PeerFin (rMore),
   .sent c4OurFin (sMore),
   .received c4PeerAck (rMore)]

def c4PassiveTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .received c4PeerFin (rMore),
   .user 22 .close,
   .sent c4OurFin (sMore)]

/-- **Positive & Negative:** Calling `CLOSE` before peer's FIN arrives
(even before our FIN goes on the wire) makes `activeClose = true`, enters
`closing = true` on peer's FIN, and enters `timeWait = true` (not `lastAck`)
once our FIN is acknowledged; calling `CLOSE` after peer's FIN makes
`activeClose = false` and enters `lastAck = true` once our FIN is sent. -/
theorem h2_c4_active_vs_passive_close :
    activeClose agreed (proj (c4ActiveTr.take 5)) = true ∧
    closing agreed (proj (c4ActiveTr.take 5)) = true ∧
    lastAck agreed (proj (c4ActiveTr.take 5)) = false ∧
    timeWait agreed (proj c4ActiveTr) = true ∧
    lastAck agreed (proj c4ActiveTr) = false ∧
    activeClose agreed (proj c4PassiveTr) = false ∧
    closing agreed (proj c4PassiveTr) = false ∧
    lastAck agreed (proj c4PassiveTr) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### `RECEIVE` in `CLOSE-WAIT` after `CLOSE` while FIN is queued -/

def c6PeerDataFin : Rx := mkRx 15 5001 1001 fAckFin 5001 (data := [65, 66])

def c6PosReceiveTr : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none),
   .sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .received c6PeerDataFin (rMore),
   .user 20 .close,
   .user 21 (.receive [65, 66])]

def c6NegRefuseTr : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none),
   .sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .received c6PeerDataFin (rMore),
   .user 20 .close,
   .refused 21 (.receive [65, 66]) .connectionClosing]

def c6PosLastAckUnreadTr : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none),
   .sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .received c6PeerDataFin (rMore),
   .user 20 .close,
   .sent (mkTx 21 1001 5004 fAckFin) (sMore),
   .user 22 (.receive [65, 66])]

def c6NegDrainedReceiveTr : List (Entry Unit) :=
  c6PosLastAckUnreadTr ++ [.user 23 (.receive [])]

/-- **Positive & Negative (RFC 9293 §3.6, §3.10.3):**
After `CLOSE` (whether FIN is queued in `CLOSE-WAIT` or sent in `LAST-ACK`/
`CLOSING`/`TIME-WAIT`), `RECEIVE` of unread buffered data satisfies
`UserCallsStateOk` and refusing it with `.connectionClosing` FAILS `RefusedOk`;
once all received data has been delivered, a further `RECEIVE` FAILS
`UserCallsStateOk`. -/
theorem h2_c6_close_wait_receive_after_close :
    UserCallsStateOk agreed c6PosReceiveTr false ∧
    UserCallsStateOk agreed c6PosLastAckUnreadTr false ∧
    ¬ RefusedOk net agreed c6NegRefuseTr false ∧
    ¬ UserCallsStateOk agreed c6NegDrainedReceiveTr false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold UserCallsStateOk
    simp only [c6PosReceiveTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨by decide +kernel, trivial, trivial, trivial, trivial, by decide +kernel,
      Or.inl ⟨by decide +kernel, Or.inr (by decide +kernel)⟩⟩
  · unfold UserCallsStateOk
    simp only [c6PosLastAckUnreadTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨by decide +kernel, trivial, trivial, trivial, trivial, by decide +kernel, trivial,
      Or.inl ⟨by decide +kernel, Or.inr (by decide +kernel)⟩⟩
  · intro h
    have hmem : (c6NegRefuseTr.take 6, Entry.refused 21 (.receive [65, 66]) .connectionClosing) ∈
        prefixes c6NegRefuseTr := by
      have heq : c6NegRefuseTr = c6NegRefuseTr.take 6 ++
          [.refused 21 (.receive [65, 66]) .connectionClosing] := rfl
      rw [heq]; exact mem_prefixes_last _ _
    have hcl := h _ hmem
    exact absurd hcl.2.2 (by decide +kernel)
  · intro h
    have hmem : (c6NegDrainedReceiveTr.take 8, Entry.user 23 (.receive [])) ∈
        prefixes c6NegDrainedReceiveTr := by
      have heq : c6NegDrainedReceiveTr = c6NegDrainedReceiveTr.take 8 ++
          [.user 23 (.receive [])] := rfl
      rw [heq]; exact mem_prefixes_last _ _
    have hcl := h _ hmem
    rcases hcl with ⟨-, hnone | hlt⟩ | ⟨-, hlt⟩
    · revert hnone; decide +kernel
    · revert hlt; decide +kernel
    · revert hlt; decide +kernel

/-! ### `IcmpRecommendedOk` synchronized-state hard errors are reported, not aborted -/

def i4HardInFlight : IcmpError Unit := mkIcmp false 3 3 (some 1001)

def i4EstabReportPosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent i29S1 (sMore),
   .icmp 15 i4HardInFlight,
   .report 15 (.icmp false 3 3)]

def i4EstabAbortNegTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent i29S1 (sMore),
   .icmp 15 i4HardInFlight,
   .wire (.closed 15 .abort)]

/-- **Positive:** In ESTABLISHED (synchronized state), an in-flight ICMP
hard error (Type 3 Code 3) reported to the application without aborting
satisfies `IcmpRecommendedOk` (RFC 9293 SHLD-26 / RFC 5927 §5.2). -/
theorem h2_i4_estab_hard_report_pos : IcmpRecommendedOk ecfg agreed i4EstabReportPosTr := by
  intro i t e hi hlt hseq
  have hlti : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [i4EstabReportPosTr] at hi; try cases hi)
  refine ⟨fun hs _ => absurd hs (by decide +kernel), fun _ _ => ?_⟩
  rw [show established agreed (proj (i4EstabReportPosTr.take 4)) = true from by decide +kernel]
  simp only [Bool.true_eq_false, ↓reduceIte]
  exact ⟨fun _ => ⟨15, rfl⟩, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- **Negative:** In ESTABLISHED (synchronized state), aborting on an
in-flight ICMP hard error FAILS `IcmpRecommendedOk` (RFC 5927 §5.2 blind-reset
protection). -/
theorem h2_i4_estab_hard_abort_neg : ¬ IcmpRecommendedOk ecfg agreed i4EstabAbortNegTr := by
  intro h
  have h2 := (h 4 15 i4HardInFlight rfl (by decide) (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel)
  rw [show established agreed (proj (i4EstabAbortNegTr.take 4)) = true from by decide +kernel] at h2
  simp only [Bool.true_eq_false, ↓reduceIte] at h2
  exact h2.2.1 15 rfl

theorem established_hard_icmp_is_not_an_opening_close :
    let tr := i4EstabAbortNegTr.dropLast ++ [.wire (.closed 15 (.hardIcmp false))]
    ¬ IcmpRecommendedOk ecfg agreed tr := by
  intro tr h
  have rule := (h 4 15 i4HardInFlight rfl (by decide) (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel)
  rw [show established agreed (proj (tr.take 4)) = true from by decide +kernel] at rule
  simp only [Bool.true_eq_false, ↓reduceIte] at rule
  exact rule.2.2 15 false rfl

/-! ### `thresholds` enforces `R2 > R1` (RFC 9293 §3.8.3 (c)/(e)) -/

def u3LowR2Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .user 10 (.setR2 (some (.elapsed 2000))),
   .sent i29S1 (sMore)]

/-- **Positive:** When `setR2 (some (.elapsed 2000))` is below `r1 = 3000`,
`thresholds` keeps effective `R2 = 3001 > R1 = 3000` so at `t = 3012` R1 is reached
while R2 is not yet reached (allowing the excessive-retransmission report before R2). -/
theorem h2_u3_r2_clamped_above_r1_pos :
    thresholds ecfgElapsedR1R2 agreed u3LowR2Tr 1001 = (.elapsed 3000, some (.elapsed 3001)) ∧
    reached agreed u3LowR2Tr 1001 3012 (thresholds ecfgElapsedR1R2 agreed u3LowR2Tr 1001).1 = true ∧
    reached agreed u3LowR2Tr 1001 3012 (.elapsed 3001) = false := by
  decide +kernel

/-- **Negative:** Closing for R2 at `t = 2012` (when the requested `setR2 2000`
elapsed, before effective `R2 = 3001`) has `reached ... r2 = false` and fails `TimeoutCloseOk`. -/
theorem h2_u3_r2_below_r1_early_close_neg :
    reached agreed u3LowR2Tr 1001 2012
      ((thresholds ecfgElapsedR1R2 agreed u3LowR2Tr 1001).2.getD (.elapsed 0)) = false := by
  decide +kernel

/-! ### `ActionOk` zero-window allowance accepts valid ACK at `RCV.NXT + 1` -/

def r2ZwAckNextPlus1 : Rx :=
  { mkRx 25 5002 1005 fAck 5001 with
    d := { rcvNxt := 5001, rcvWnd := 0, inWindow := false, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

def r2ZwAckNextPlus2 : Rx :=
  { mkRx 25 5003 1005 fAck 5001 with
    d := { rcvNxt := 5001, rcvWnd := 0, inWindow := false, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

def r2EstabPrefix : List Event :=
  [.sent openSyn, .received peerSynAck, .sent synAckAck, .sent i29S1]

/-- **Positive:** At `RCV.WND = 0`, processing a non-SYN ACK at `SEG.SEQ = RCV.NXT + 1`
satisfies `ActionOk` (RFC 9293 §3.10.7.4 special allowance). -/
theorem h2_r2_zw_ack_next_plus_1_pos :
    ActionOk TcpProtoSpec.exNet exWireConfig agreed r2EstabPrefix r2ZwAckNextPlus1 := by
  unfold ActionOk
  rw [show phase agreed r2EstabPrefix = .synchronized from by decide +kernel]
  dsimp only
  rw [show (bne Phase.synchronized Phase.start && r2ZwAckNextPlus1.seg.header.flags.rst &&
      !rstEchoAccepted exWireConfig agreed r2EstabPrefix r2ZwAckNextPlus1) = false from by decide +kernel]
  simp only [Bool.false_eq_true, ↓reduceIte]
  right
  simp only [show r2ZwAckNextPlus1.d.verdict ≠ .rejectSendAck from by decide,
    show r2ZwAckNextPlus1.d.verdict ≠ .dropMissingTs from by decide,
    show ¬ (r2ZwAckNextPlus1.seg.header.flags.rst = true ∧ exWireConfig.rfc5961Rst = true) from by decide,
    show ¬ (r2ZwAckNextPlus1.d.inWindow = true) from by decide,
    show ¬ (r2ZwAckNextPlus1.d.rcvWnd = 0 ∧ r2ZwAckNextPlus1.seg.header.flags.syn = false ∧
      r2ZwAckNextPlus1.seg.header.seq = r2ZwAckNextPlus1.d.rcvNxt ∧
      (r2ZwAckNextPlus1.seg.header.flags.rst = true ∨ r2ZwAckNextPlus1.seg.header.flags.urg = true)) from by decide,
    ↓reduceIte]
  right; right
  refine ⟨rfl, rfl, Or.inr ⟨rfl, by decide +kernel⟩, ?_⟩
  unfold SyncedActionOk
  decide +kernel

/-- **Negative:** At `RCV.WND = 0`, processing an ACK at `SEG.SEQ = RCV.NXT + 2`
FAILS `ActionOk`. -/
theorem h2_r2_zw_ack_next_plus_2_neg :
    ¬ ActionOk TcpProtoSpec.exNet exWireConfig agreed r2EstabPrefix r2ZwAckNextPlus2 := by
  intro h
  unfold ActionOk at h
  rw [show phase agreed r2EstabPrefix = .synchronized from by decide +kernel] at h
  dsimp only at h
  rw [show (bne Phase.synchronized Phase.start && r2ZwAckNextPlus2.seg.header.flags.rst &&
      !rstEchoAccepted exWireConfig agreed r2EstabPrefix r2ZwAckNextPlus2) = false from by decide +kernel] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rcases h with ⟨htw, _⟩ | h2
  · exact absurd htw (by decide +kernel)
  · simp only [show r2ZwAckNextPlus2.d.verdict ≠ .rejectSendAck from by decide,
      show r2ZwAckNextPlus2.d.verdict ≠ .dropMissingTs from by decide,
      show ¬ (r2ZwAckNextPlus2.seg.header.flags.rst = true ∧ exWireConfig.rfc5961Rst = true) from by decide,
      show ¬ (r2ZwAckNextPlus2.d.inWindow = true) from by decide,
      show ¬ (r2ZwAckNextPlus2.d.rcvWnd = 0 ∧ r2ZwAckNextPlus2.seg.header.flags.syn = false ∧
        r2ZwAckNextPlus2.seg.header.seq = r2ZwAckNextPlus2.d.rcvNxt ∧
        (r2ZwAckNextPlus2.seg.header.flags.rst = true ∨ r2ZwAckNextPlus2.seg.header.flags.urg = true)) from by decide,
      ↓reduceIte] at h2
    rcases h2 with hact | ⟨hsyn, _⟩ | ⟨_, _, hseq, _⟩
    · revert hact; decide +kernel
    · revert hsyn; decide +kernel
    · rcases hseq with h1 | ⟨_, h1⟩ <;> revert h1 <;> decide +kernel

/-! ### `CeInWindowOk` ignores CE on out-of-window / PAWS-rejected segments -/

def r3OowIgnored : Rx :=
  { mkRx 25 99999 1001 fAck 5001 with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := false, tsVal := none,
           invalidate := false, verdict := .accept, action := .replyAck, ceHonored := false } }

def r3OowHonored : Rx :=
  { r3OowIgnored with d := { r3OowIgnored.d with ceHonored := true } }

/-- **Positive:** Ignoring CE (`ceHonored = false`) on an out-of-window segment
satisfies `CeInWindowOk` (RFC 3168 §6.1.5). -/
theorem h2_r3_ce_oow_ignored_pos : CeInWindowOk agreed r2EstabPrefix r3OowIgnored := by
  intro _ _; rfl

/-- **Negative:** Honoring CE (`ceHonored = true`) on an out-of-window segment
FAILS `CeInWindowOk`. -/
theorem h2_r3_ce_oow_honored_neg : ¬ CeInWindowOk agreed r2EstabPrefix r3OowHonored := by
  intro h
  have := h (by decide +kernel) (Or.inl rfl)
  cases this

/-! ### `WindowKeptOk` allows `< 2^rcvShift` scaling retraction (RFC 7323 §2.4) -/

def agreedShift2 : Agreed := { agreed with rcvShift := 2 }
def r4Syn : Tx := mkTx 1 1000 0 fSyn (opts := [.windowScale 2])
def r4SynAck : Rx := mkRx 2 5000 1001 fSynAck 0 (opts := [.windowScale 2])
def r4SynAckAck : Tx := mkTx 3 1001 5001 fAck (window := 1000)
def r4Ack2Retract3 : Tx := mkTx 21 1001 5002 fAck (window := 999)
def r4Ack2Retract4 : Tx := mkTx 21 1001 5001 fAck (window := 999)

def r4Prefix : List Event :=
  [.sent r4Syn, .received r4SynAck, .sent r4SynAckAck]

/-- **Positive:** With `rcvShift = 2`, a 3-octet (`2^2 - 1`) right-edge
retraction from downward scaling rounding satisfies `WindowKeptOk` (RFC 7323 §2.4). -/
theorem h2_r4_scaled_retract_3_pos : WindowKeptOk agreedShift2 r4Prefix r4Ack2Retract3 := by
  intro _ _ w hw r hr heq
  have hmem : sentAcks agreedShift2 r4Prefix = [(5001, 4000)] := by decide +kernel
  rw [hmem, List.mem_singleton] at hw
  subst hw
  have hrem : remainingWindow r4Ack2Retract3.seg.header.ack (5001, 4000) = some (5002, 3999) := by
    decide +kernel
  rw [hrem] at hr; cases hr
  decide +kernel

/-- **Negative:** With `rcvShift = 2`, a 4-octet (`2^2`) right-edge
retraction FAILS `WindowKeptOk`. -/
theorem h2_r4_scaled_retract_4_neg : ¬ WindowKeptOk agreedShift2 r4Prefix r4Ack2Retract4 := by
  intro h
  have hle := h rfl rfl (5001, 4000) (by decide +kernel) (5001, 4000) (by decide +kernel) rfl
  revert hle; decide +kernel

/-! ### `RetainOutOfOrderOk` bounded run-table exemption (RFC 2018 §8) -/

def cfgRuns1 : LocalConfig := { exWireConfig with maxOooRuns := some 1 }
def r6Seg1 : Rx :=
  { mkRx 20 5005 1001 fAck 5001 (data := [1, 2]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false,
           queued := [5005, 5006] } }
def r6Seg2Evict : Rx :=
  { mkRx 21 5010 1001 fAck 5001 (data := [3, 4]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false,
           queued := [5010, 5011] } }
def r6Seg1Drop : Rx :=
  { r6Seg1 with d := { r6Seg1.d with queued := [] } }

def r6Pre1 : List Event := [.sent openSyn, .received peerSynAck, .sent synAckAck]
def r6Pre2 : List Event := r6Pre1 ++ [.received r6Seg1]

/-- **Positive:** With `maxOooRuns = some 1`, evicting the older run when a
2nd disjoint run arrives (`oooRunCount = 2 > 1`) satisfies `RetainOutOfOrderOk`. -/
theorem h2_r6_bounded_run_table_evict_pos :
    RetainOutOfOrderOk cfgRuns1 agreed r6Pre2 r6Seg2Evict := by
  intro _
  dsimp [receiveArrival, receiveState, r6Pre2, r6Pre1, r6Seg1, r6Seg2Evict, cfgRuns1]
  intro _ hcap
  exfalso; revert hcap; decide +kernel

/-- **Negative:** With `maxOooRuns = some 1`, dropping the 1st out-of-order
run (`oooRunCount = 1 ≤ 1`) FAILS `RetainOutOfOrderOk`. -/
theorem h2_r6_bounded_run_table_drop_within_cap_neg :
    ¬ RetainOutOfOrderOk cfgRuns1 agreed r6Pre1 r6Seg1Drop := by
  intro h
  have hmem := h rfl (by decide +kernel) (by decide +kernel) 5005 (by decide +kernel)
  cases hmem


end TcpProtoSpec.TcpAuditR3Witnesses
