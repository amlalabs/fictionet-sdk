import TcpProtoSpec.TcpAuditR3Witnesses.Core

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide

/-! ## `phase` After `CLOSE` in `SYN-RECEIVED` Sends `<FIN>` -/

def r3m2PassiveSyn : Rx := mkRx 1 5000 0 fSyn 0
def r3m2SynAck : Tx := mkTx 2 1000 5001 fSynAck
def r3m2Fin : Tx := mkTx 3 1001 5001 fAckFin
def r3m2FinWait1 : List Event := [.received r3m2PassiveSyn, .sent r3m2SynAck, .sent r3m2Fin]
def r3m2ExactRst : Rx := mkRx 4 5001 0 fRst 5001 (action := .reset)

/-- **Positive:** After passive SYN + SYN-ACK + our FIN (`ourFinSeq.isSome = true`,
`established = false`), `phase = .synchronized` (not `.synReceived`), so an exact `<RST>` has
`SyncedActionOk ... .reset`. -/
theorem r3_m2_pos :
    established agreed r3m2FinWait1 = false ∧
    (ourFinSeq r3m2FinWait1).isSome = true ∧
    phase agreed r3m2FinWait1 = .synchronized ∧
    SyncedActionOk exWireConfig agreed r3m2FinWait1 r3m2ExactRst .reset := by
  decide +kernel

/-- **Negative:** In that same `FIN-WAIT-1` state, `.toListen` violates `SyncedActionOk`. -/
theorem r3_m2_neg :
    ¬ SyncedActionOk exWireConfig agreed r3m2FinWait1 r3m2ExactRst .toListen := by
  decide +kernel

/-- The peer's <SEQ=RCV.NXT><ACK=ISS><FIN,ACK>, window 4000, in that FIN-WAIT-1. -/
def r3m2PeerFin : Rx := mkRx 4 5001 1000 fAckFin 5001 (window := 4000)

/-- **FIN in FIN-WAIT-1 before our SYN is acknowledged** (RFC 9293
§3.10.7.4): SEG.ACK = SND.UNA = ISS is a duplicate ACK that "can be
ignored", so the segment is processed (`.process`) and SND.UNA stays at ISS;
"If SND.UNA =< SEG.ACK =< SND.NXT, the send window should be updated": with
no earlier window update, SND.WND <- 4000, SND.WL1 <- 5001, SND.WL2 <- 1000;
the eighth check takes the FIN: RCV.NXT moves over it to 5002, and the
connection is still not established (our SYN unacknowledged). -/
theorem r3_m2_fin_taken :
    SyncedActionOk exWireConfig agreed r3m2FinWait1 r3m2PeerFin .process ∧
    (sndState agreed (r3m2FinWait1 ++ [.received r3m2PeerFin])).una = 1000 ∧
    (sndState agreed (r3m2FinWait1 ++ [.received r3m2PeerFin])).wnd = some (5001, 1000, 4000) ∧
    established agreed (r3m2FinWait1 ++ [.received r3m2PeerFin]) = false ∧
    (receiveState agreed (r3m2FinWait1 ++ [.received r3m2PeerFin])).map (·.next) = some 5002 ∧
    peerFinSeq agreed (r3m2FinWait1 ++ [.received r3m2PeerFin]) = some 5001 := by
  decide +kernel

/-- The ACK field a <SYN,ACK> after `tr` must carry (`SendRules`: `RcvNxtOk`),
read from the receive state. -/
theorem rcvNxtOk_of_next {tr : List Event} {n : UInt32}
    (h : (receiveState agreed tr).map (·.next) = some n) : RcvNxtOk agreed tr n := by
  unfold RcvNxtOk
  cases hs : receiveState agreed tr with
  | none => trivial
  | some q =>
    rw [hs] at h
    exact (Option.some.inj h).symm

theorem not_rcvNxtOk_of_next {tr : List Event} {n m : UInt32}
    (h : (receiveState agreed tr).map (·.next) = some n) (hne : m ≠ n) :
    ¬ RcvNxtOk agreed tr m := by
  unfold RcvNxtOk
  cases hs : receiveState agreed tr with
  | none => rw [hs] at h; cases h
  | some q =>
    rw [hs] at h
    intro hm
    exact hne (hm.trans (Option.some.inj h))

/-- **<SYN,ACK> ACK field** (RFC 9293 §3.10.7.2:
<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>), the three `SendRules` premises of a
<SYN,ACK>: the ordinary one after the passive SYN acknowledges 5001; in the
FIN-WAIT-1 above, after the peer's FIN is taken, an ACK and a retransmitted
<SYN,ACK> acknowledge RCV.NXT = 5002, and a stale <SYN,ACK> with ACK 5001
fails. -/
theorem r3_m2_synack_ack :
    ((peerSyn [.received r3m2PassiveSyn]).isSome = true ∧
      (sndState agreed [.received r3m2PassiveSyn]).synAcked = false ∧
      RcvNxtOk agreed [.received r3m2PassiveSyn] 5001) ∧
    ((peerSyn (r3m2FinWait1 ++ [.received r3m2PeerFin])).isSome = true ∧
      (sndState agreed (r3m2FinWait1 ++ [.received r3m2PeerFin])).synAcked = false ∧
      RcvNxtOk agreed (r3m2FinWait1 ++ [.received r3m2PeerFin]) 5002) ∧
    ¬ RcvNxtOk agreed (r3m2FinWait1 ++ [.received r3m2PeerFin]) 5001 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, rcvNxtOk_of_next (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, rcvNxtOk_of_next (by decide +kernel)⟩,
    not_rcvNxtOk_of_next (n := 5002) (by decide +kernel) (by decide)⟩

/-! ## `lastTsVal` Monotonic `TS.Recent` -/

def r3m3Syn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 10 0])
def r3m3SynAck : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.timestamps 80 10]) (tsVal := some 80)
def r3m3Ack : Tx := mkTx 11 1001 5001 fAck (opts := [.timestamps 11 80])
def r3m3InSeq : Rx :=
  mkRx 20 5001 1001 fAck 5001 (data := [1, 2]) (opts := [.timestamps 90 11]) (tsVal := some 90)
def r3m3Ooo : Rx :=
  mkRx 21 5005 1001 fAck 5003 (data := [5, 6]) (opts := [.timestamps 100 11]) (tsVal := some 100)
    (queued := [5005, 5006])
def r3m3Reorder : Rx :=
  mkRx 22 5003 1001 fAck 5003 (data := [3, 4]) (opts := [.timestamps 95 11]) (tsVal := some 95)

def r3m3PosLog : List Event :=
  [.sent r3m3Syn, .received r3m3SynAck, .sent r3m3Ack,
   .received r3m3InSeq, .received r3m3Ooo, .received r3m3Reorder]

def r3m3RstHigh : Rx :=
  mkRx 25 5001 1001 fRst 5007 (opts := [.timestamps 999 11]) (tsVal := some 999) (action := .reset)

def r3m3OofHigh : Rx :=
  mkRx 25 4000 1001 fAck 5007 (opts := [.timestamps 999 11]) (tsVal := some 999)
    (inWindow := false) (verdict := .outsideWindow) (action := .replyAck)

def r3m3PawsRej : Rx :=
  mkRx 25 5001 1001 fAck 5007 (opts := [.timestamps 50 11]) (tsVal := some 50)
    (verdict := .rejectSendAck) (action := .replyAck)

/-- **Positive:** After an in-sequence segment (`TSval = 90`), an out-of-order segment
(`TSval = 100`), and a reordered segment (`TSval = 95`), `lastTsVal` equals `TS.Recent = some 90`. -/
theorem r3_m3_pos : lastTsVal agreedTs r3m3PosLog = some 90 := by
  decide +kernel

/-- **Negative:** An `<RST>` with `TSval = 999`, an out-of-window segment with `TSval = 999`,
or a PAWS-rejected segment does not overwrite `lastTsVal` (`lastTsVal ≠ some 999` / stays `some 90`). -/
theorem r3_m3_neg :
    lastTsVal agreedTs (r3m3PosLog ++ [.received r3m3RstHigh]) ≠ some 999 ∧
    lastTsVal agreedTs (r3m3PosLog ++ [.received r3m3OofHigh]) ≠ some 999 ∧
    lastTsVal agreedTs (r3m3PosLog ++ [.received r3m3PawsRej]) = some 90 := by
  decide +kernel

/-! ## `IcmpError.seqInFlight`, `IcmpOk`, `IcmpRecommendedOk` -/

def r3m4SoftOof : IcmpError Unit := mkIcmp false 3 1 (some 9999)
def r3m4FragNeeded : IcmpError Unit := mkIcmp false 3 4 (some 1000)
def r3m4HardSpoof : IcmpError Unit := mkIcmp false 3 3 (some 0)

def r3m4PosSoftTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .icmp 5 r3m4SoftOof,
   .user 6 .status]

def r3m4PosFragTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .icmp 5 r3m4FragNeeded,
   .user 6 .status]

def r3m4ListenTr : List (Entry Unit) :=
  [.user 0 (.openPassive none)]

def r3m4NegAbortTr : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .icmp 5 r3m4HardSpoof,
   .wire (.closed 6 .abort)]

/-- **Positive (a):** Discarding an out-of-flight soft ICMP error (no report) satisfies
`IcmpOk`. -/
theorem r3_m4_pos_soft_oof :
    r3m4SoftOof.seqInFlight agreed (proj (r3m4PosSoftTr.take 1)) = false ∧
    IcmpOk ecfg agreed r3m4PosSoftTr := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i t c hi
    have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> cases hi
  · intro i t e hi _
    have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> try cases hi
    refine ⟨fun _ hinf _ => absurd hinf (by decide +kernel), fun _ k hk _ => ?_⟩
    refine ⟨fun x m hkx => ?_, fun t' hkc => ?_⟩
    · have hltk : k < 3 := (List.getElem?_eq_some_iff.1 hkx).1
      obtain rfl : k = 2 := by omega
      cases hkx
    · have hltk : k < 3 := (List.getElem?_eq_some_iff.1 hkc).1
      obtain rfl : k = 2 := by omega
      cases hkc

/-- **Positive (b):** Not aborting on IPv4 ICMP Type 3 Code 4 (Fragmentation Needed) when
PMTUD is active (DF bit set on quoted IPv4 header) satisfies `IcmpRecommendedOk`. -/
theorem r3_m4_pos_frag_needed :
    r3m4FragNeeded.seqInFlight agreedTs (proj (r3m4PosFragTr.take 1)) = true ∧
    IcmpRecommendedOk ecfg agreedTs r3m4PosFragTr := by
  refine ⟨by decide +kernel, ?_⟩
  intro i t e hi _ _
  have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> try cases hi
  exact ⟨fun hsoft _ => absurd hsoft (by decide +kernel),
         fun _ hnotFrag => absurd hnotFrag (by decide +kernel)⟩

/-- **Negative:** In `LISTEN` (`st.iss = none`), `IcmpError.seqInFlight = false`, and
aborting on a spoofed hard ICMP error in `LISTEN` violates `AbortCloseOk`. -/
theorem r3_m4_neg :
    r3m4HardSpoof.seqInFlight agreed (proj r3m4ListenTr) = false ∧
    ¬ AbortCloseOk net exWireConfig agreed r3m4NegAbortTr := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  rcases h 2 6 rfl with
    ⟨j, hj, _, hjt⟩ | ⟨j, hj, _, _, _, hjt, _⟩ | ⟨j, hj, _, e, hjt, _, hinf⟩ |
    ⟨j, hj, _, hjt, _⟩ | ⟨j, hj, _, hjt⟩ | ⟨j, hres, _, _, hjt, _⟩ | ⟨_, hnone, _⟩
  · -- handled after rotate_left below
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases hjt
  rotate_left 4
  · have hj := lt_of_inResponse hres
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases hjt
  · cases hnone
  all_goals (rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> try cases hjt)
  exact absurd hinf (by decide +kernel)

/-! ## `RetransmitTimingOk` / `lastSend` RTO Collapse & Growth -/

def r3m5Seg1 : Tx := mkTx 50 1001 5001 fAck (data := [1, 2])
def r3m5Seg2 : Tx := mkTx 60 1003 5001 fAck (data := [3, 4])
def r3m5Ack1 : Rx := mkRx 100 5001 1003 fAck 5001
def r3m5Retx2 : Tx := mkTx 1100 1003 5001 fAck (data := [3, 4])

def r3m5PosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),       -- 0
   .received peerSynAck (rMore),-- 1
   .sent synAckAck (sMore),     -- 2
   .sent r3m5Seg1 (sMore),      -- 3
   .sent r3m5Seg2 (sMore),      -- 4 (t0 = 60, initial RTO = 10000)
   .received r3m5Ack1 (rMore),  -- 5
   .rtt 100 50,                 -- 6 (RTO collapses 10000 -> 1000)
   .timerExpired 1100,          -- 7
   .sent r3m5Retx2 (sMore)]     -- 8 (retransmit at t = 1100 >= 60 + 1000)

/-- **Positive:** After `RTO` collapses from `10000` to `1000` via an `.rtt` sample on an
earlier segment, retransmitting `1003..1004` at `t = 1100` (after `.timerExpired`) satisfies
`RetransmitTimingOk`. -/
theorem r3_m5_pos :
    lastSend rtoHigh agreed (r3m5PosTr.take 8) 1003 = some (60, 1000) ∧
    RetransmitTimingOk rtoHigh agreed r3m5PosTr := by
  refine ⟨by decide +kernel, ?_⟩
  have hpre : prefixes r3m5PosTr =
      [([], .sent openSyn (sMore)),
       (r3m5PosTr.take 1, .received peerSynAck (rMore)),
       (r3m5PosTr.take 2, .sent synAckAck (sMore)),
       (r3m5PosTr.take 3, .sent r3m5Seg1 (sMore)),
       (r3m5PosTr.take 4, .sent r3m5Seg2 (sMore)),
       (r3m5PosTr.take 5, .received r3m5Ack1 (rMore)),
       (r3m5PosTr.take 6, .rtt 100 50),
       (r3m5PosTr.take 7, .timerExpired 1100),
       (r3m5PosTr.take 8, .sent r3m5Retx2 (sMore))] := rfl
  unfold RetransmitTimingOk
  rw [hpre]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, trivial, ?_, ?_, ?_, trivial, trivial, trivial, ?_⟩
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy
    have hocc : occupies r3m5Seg2.seg y = true := by
      unfold retransmits at hy
      simp only [Bool.and_eq_true] at hy
      exact hy.1.2
    have hnot : outstanding (sndState agreed (proj (r3m5PosTr.take 4))) y = false :=
      forall_occupies r3m5Seg2.seg
        (fun y => outstanding (sndState agreed (proj (r3m5PosTr.take 4))) y = false)
        (by decide +kernel) y hocc
    unfold retransmits at hy
    rw [hnot] at hy
    simp at hy
  · intro _ y hy
    have hocc : occupies r3m5Retx2.seg y = true := by
      unfold retransmits at hy
      simp only [Bool.and_eq_true] at hy
      exact hy.1.2
    obtain ⟨k, hk, rfl⟩ := inRange32_some hocc
    have hk2 : k < 2 := hk
    have hlen8 : (r3m5PosTr.take 8).length = 8 := rfl
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inr <| Or.inl ⟨60, 1000, by decide +kernel, by decide +kernel, fun _ =>
        ⟨7, .timerExpired 1100, by omega, rfl, by decide, trivial,
          fun j hj1 hj2 => by rw [hlen8] at hj2; omega⟩⟩
    · exact Or.inr <| Or.inl ⟨60, 1000, by decide +kernel, by decide +kernel, fun _ =>
        ⟨7, .timerExpired 1100, by omega, rfl, by decide, trivial,
          fun j hj1 hj2 => by rw [hlen8] at hj2; omega⟩⟩

def r3m5Open0 : Tx := mkTx 0 1000 0 fSyn
def r3m5SynAck0 : Rx := mkRx 0 5000 1001 fSynAck 0
def r3m5Ack0 : Tx := mkTx 0 1001 5001 fAck
def r3m5Seg1_0 : Tx := mkTx 0 1001 5001 fAck (data := [1, 2])
def r3m5Seg2_0 : Tx := mkTx 0 1003 5001 fAck (data := [3, 4])
def r3m5Ack1_500 : Rx := mkRx 500 5001 1003 fAck 5001
def r3m5RetxEarly : Tx := mkTx 1000 1003 5001 fAck (data := [3, 4])

def r3m5NegTr : List (Entry Unit) :=
  [.sent r3m5Open0 (sMore),       -- 0
   .received r3m5SynAck0 (rMore), -- 1
   .sent r3m5Ack0 (sMore),        -- 2
   .sent r3m5Seg1_0 (sMore),      -- 3
   .sent r3m5Seg2_0 (sMore),      -- 4 (t0 = 0, initial RTO = 1000)
   .received r3m5Ack1_500 (rMore),-- 5
   .rtt 500 2000,                 -- 6 (RTO grows 1000 -> 6000)
   .sent r3m5RetxEarly (sMore)]   -- 7 (retransmit prematurely at t = 1000 < 0 + 6000)

/-- **Negative:** After `RTO` grows from `1000` to `6000` via an `.rtt` sample,
retransmitting `1003` prematurely at `t = 1000` violates `RetransmitTimingOk`. (No timer
expires here: an expiry with `1003` outstanding would allow its go-back-N resend, and
`TimerManagedOk` is what keeps such an expiry at least one RTO after the restart.) -/
theorem r3_m5_neg :
    lastSend rtoStd agreed (r3m5NegTr.take 7) 1003 = some (0, 6000) ∧
    ¬ RetransmitTimingOk rtoStd agreed r3m5NegTr := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := h (r3m5NegTr.take 7, .sent r3m5RetxEarly (sMore)) (mem_prefixes_last _ _)
  rcases h1 (by decide +kernel) 1003 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, tj, nj, hj, _⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (r3m5NegTr.take 7) 1003 = some (0, 6000) := by decide +kernel
    rw [hls'] at hls
    cases hls
    revert hle
    decide +kernel
  · exact absurd hj (getElem?_ne_pathMtuReduced (by decide +kernel) _ _ _)
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-! ## `OpenOk` Local Address Binding & `returnRoutes` Filtering -/

def r3m6ForgedRst : Rx :=
  mkRx 15 5001 1001 fRst 5001 (action := .dropSilent) (returnRoute := some [1, 2, 3])

def r3m6ForgedDrop : Rx :=
  mkRx 16 5001 1001 fAck 5001 (action := .replyAck) (verdict := .outsideWindow)
    (inWindow := false) (returnRoute := some [4, 5, 6])

def r3m6PosTr : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none),
   .sent openSyn (sMore addr1),
   .received peerSynAck (rMore addr1),
   .received r3m6ForgedRst (rMore addr1),
   .received r3m6ForgedDrop (rMore addr1)]

def r3m6NegTr : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none),
   .sent openSyn (sMore addr2)]

/-- **Positive:** `openActive (some addr1)` with all segments using `addr1` satisfies
`OpenOk`, and forged `returnRoute`s on rejected or `<RST>` segments are excluded from
`returnRoutes` (`returnRoutes = []`). -/
theorem r3_m6_pos :
    OpenOk net r3m6PosTr ∧ returnRoutes r3m6PosTr = [] := by
  refine ⟨⟨?_, ?_⟩, by decide +kernel⟩
  · intro i t c hi
    have hlt : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> try cases hi
    refine ⟨?_, ?_, ?_⟩
    · rintro l (⟨b, r, hc⟩ | hc) <;> cases hc
      refine ⟨rfl, ?_, ?_⟩
      · intro x m hmem
        simp only [r3m6PosTr, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          Entry.sent.injEq, false_or, or_false] at hmem
        obtain ⟨_, rfl⟩ := hmem
        rfl
      · intro x m hmem
        simp only [r3m6PosTr, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          Entry.received.injEq, false_or, or_false] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · intro b r hc; cases hc
    · intro l b r hc; cases hc; exact ⟨rfl, by decide +kernel⟩
  · intro i t c e hi
    have hlt : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> cases hi

/-- **Negative:** `openActive (some addr1)` followed by a sent segment with
`m.localAddress = addr2 ≠ addr1` violates `OpenOk`. -/
theorem r3_m6_neg : ¬ OpenOk net r3m6NegTr := by
  intro h
  have h1 := (h.1 0 0 (.openActive (some addr1) false none) rfl).1 addr1 (Or.inl ⟨false, none, rfl⟩)
  have h2 := h1.2.1 openSyn (sMore addr2) (by simp [r3m6NegTr])
  revert h2
  decide +kernel

/-! ## `DeliveryReportOk` & `R1Ok` -/

def r3m7PosKeepAliveTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .timerExpired 7200000,
   .wire (.closed 7200000 .timeout)]

/-- **Positive (a):** A keep-alive timeout close (no outstanding data) with zero
`.excessiveRetransmission` reports satisfies `DeliveryReportOk`. -/
theorem r3_m7_pos_keepalive :
    earliestOutstanding agreed (proj (r3m7PosKeepAliveTr.take 4)) = none ∧
    DeliveryReportOk ecfg agreed r3m7PosKeepAliveTr := by
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨?_, fun _ _ _ _ _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  intro i t hi j t' hresp hte
  dsimp only
  intro y hout _ _ _ _
  have hlt : j < 5 := (List.getElem?_eq_some_iff.1 hte).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> try cases hte
  have heq4 : earliestRtoPosition agreed (r3m7PosKeepAliveTr.take 4) = none := by decide +kernel
  rw [heq4] at hout
  cases hout

def r3m7PeerZero : Rx := mkRx 12 5001 1001 fAck 5001 (window := 0)
def r3m7Probe1 : Tx := mkTx 1012 1001 5001 fAck (data := [65])
def r3m7ZAck1 : Rx := mkRx 1020 5001 1001 fAck 5001 (window := 0)
def r3m7Probe2 : Tx := mkTx 3020 1001 5001 fAck (data := [65])
def r3m7ZAck2 : Rx := mkRx 3030 5001 1001 fAck 5001 (window := 0)
def r3m7Probe3 : Tx := mkTx 7030 1001 5001 fAck (data := [65])
def r3m7ZAck3 : Rx := mkRx 7040 5001 1001 fAck 5001 (window := 0)
def r3m7Probe4 : Tx := mkTx 15040 1001 5001 fAck (data := [65])

def r3m7PosZwpTr : List (Entry Unit) :=
  [.sent openSyn (sMore),       -- 0
   .received peerSynAck (rMore),-- 1
   .sent synAckAck (sMore),     -- 2
   .received r3m7PeerZero (rMore), -- 3
   .sent r3m7Probe1 (sMore),    -- 4
   .received r3m7ZAck1 (rMore), -- 5
   .sent r3m7Probe2 (sMore),    -- 6
   .received r3m7ZAck2 (rMore), -- 7
   .sent r3m7Probe3 (sMore),    -- 8
   .received r3m7ZAck3 (rMore), -- 9
   .sent r3m7Probe4 (sMore)]    -- 10 (4th probe: past R1 = count 3, probesAnswered = true)

/-- **Positive (b):** Answered zero-window probes do not accumulate toward `R1`
(`effectiveTransmissions = (0, none)`, `reached = false`, `probesAnswered = true`) and satisfy
`R1Ok` without `.negativeAdvice` or `.excessiveRetransmission`. -/
theorem r3_m7_pos_zwp :
    (transmissions agreed (r3m7PosZwpTr.take 10) 1001).1 = 3 ∧
    reached agreed (r3m7PosZwpTr.take 10) 1001 15040
      (thresholds ecfg agreed (r3m7PosZwpTr.take 10) 1001).1 = false ∧
    probesAnswered agreed (proj (r3m7PosZwpTr.take 10)) = true ∧
    R1Ok ecfg agreed r3m7PosZwpTr := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz _ _ _ hoz _ hreach hnoAns _
  have hltj : j < 11 := (List.getElem?_eq_some_iff.1 hz).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
               j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (exfalso; omega)) <;>
    (simp only [r3m7PosZwpTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hz; try cases hz)
  · -- j = 2: synAckAck has segLen = 0
    obtain ⟨k, hk, _⟩ := inRange32_some hoz
    have : synAckAck.seg.segLen = 0 := rfl
    omega
  · -- j = 4: r3m7Probe1, y = 1001, transmissions = 0 < 3
    obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
    have hlen : r3m7Probe1.seg.segLen = 1 := rfl
    obtain rfl : k = 0 := by omega
    exact absurd hreach (by decide +kernel)
  · -- j = 6: r3m7Probe2, probesAnswered = true
    exact absurd hnoAns (by decide +kernel)
  · -- j = 8: r3m7Probe3, probesAnswered = true
    exact absurd hnoAns (by decide +kernel)
  · -- j = 10: r3m7Probe4, probesAnswered = true
    exact absurd hnoAns (by decide +kernel)

def r3m7NegTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .timerExpired 200000,
   .wire (.closed 200000 .timeout)]

/-- **Negative:** An R2 timeout close (with `.timerExpired`, `earliestOutstanding = some 1000`,
`R2` reached at expiry, `reportsOn = true`) and zero `.excessiveRetransmission` reports violates
`DeliveryReportOk`. -/
theorem r3_m7_neg : ¬ DeliveryReportOk ecfg agreed r3m7NegTr := by
  intro h
  obtain ⟨k, _, hk, hrep⟩ :=
    h.1 2 200000 rfl 1 200000 (by decide +kernel) rfl 1000 (by decide +kernel) (.elapsed 180000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> cases hrep

/-! ## `stalledSince` & `reached (.elapsed ms)` Partial-ACK Witnesses (RFC 9293 §3.8.3) -/

def ecfgElapsedR1R2 : EndpointConfig :=
  { ecfg with r1 := .elapsed 3000, r2 := some (.elapsed 5000) }

def stalledSend2 : Tx := mkTx 100 1001 5001 fAck [0x41, 0x42]
def stalledPartialAck : Rx := mkRx 4000 5001 1002 fAck 5001
def stalledRetxEarly : Tx := mkTx 5000 1002 5001 fAck [0x42]
def stalledRetxLate : Tx := mkTx 7000 1002 5001 fAck [0x42]

def stalledPartialAckPre : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent stalledSend2 (sMore),
   .received stalledPartialAck (rMore)]

def stalledPartialAckPosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent stalledSend2 (sMore),
   .received stalledPartialAck (rMore),
   .sent stalledRetxEarly (sMore)]

def stalledPartialAckNegTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent stalledSend2 (sMore),
   .received stalledPartialAck (rMore),
   .sent stalledRetxLate (sMore)]

/-- **Positive (`stalledSince` + `reached (.elapsed ms)` with partial ACK):**
Bytes 1001..1002 are sent at `t = 100`; a partial ACK at `t = 4000` advances
`SND.UNA` to 1002 while byte 1002 stays outstanding. Thus `stalledSince` resets
to `some 4000` (while `(transmissions ... 1002).2 = some 100`), so with
`R1 = .elapsed 3000`, `reached` is `false` at `t = 5000` (1000 ms since progress)
and `true` at `t = 7000` (3000 ms since progress), and retransmitting byte 1002
at `t = 5000` without negative advice satisfies `R1Ok`. -/
theorem stalled_since_partial_ack_pos :
    (transmissions agreed stalledPartialAckPre 1002).2 = some 100 ∧
    stalledSince agreed stalledPartialAckPre 1002 = some 4000 ∧
    reached agreed stalledPartialAckPre 1002 5000 (.elapsed 3000) = false ∧
    reached agreed stalledPartialAckPre 1002 7000 (.elapsed 3000) = true ∧
    R1Ok ecfgElapsedR1R2 agreed stalledPartialAckPosTr := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz _ _ _ hoz _ hreach _ _
  have hltj : j < 6 := (List.getElem?_eq_some_iff.1 hz).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (exfalso; omega)) <;>
    (dsimp only [stalledPartialAckPosTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hz; cases hz)
  · obtain ⟨k, hk, _⟩ := inRange32_some hoz
    have : synAckAck.seg.segLen = 0 := rfl
    omega
  · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
    have hlen : stalledSend2.seg.segLen = 2 := rfl
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      exact absurd hreach (by decide +kernel)
  · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
    have hlen : stalledRetxEarly.seg.segLen = 1 := rfl
    obtain rfl : k = 0 := by omega
    exact absurd hreach (by decide +kernel)

/-- **Negative (`stalledSince` + `reached (.elapsed ms)` with partial ACK):**
Once 3000 ms have elapsed *after* the partial ACK (`t = 7000`, `4000 + 3000 ≤ 7000`),
`reached` becomes `true`, so retransmitting byte 1002 at `t = 7000` without emitting
`.negativeAdvice` violates `R1Ok`. -/
theorem stalled_since_partial_ack_neg :
    ¬ R1Ok ecfgElapsedR1R2 agreed stalledPartialAckNegTr := by
  intro h
  obtain ⟨k, t, hki, hkj, hneg⟩ :=
    (h.1 3 5 stalledSend2 sMore stalledRetxLate sMore 1002 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 w o hk => by
        rcases (show k = 4 by omega) with rfl
        cases hk)).1
  rcases (show k = 4 by omega) with rfl
  cases hneg

/-! ## `rtoStep` ECN-Pacing No-Backoff Witnesses (RFC 6298 §5.5 / RFC 3168 §6.1.2) -/

def r2PacingPosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .timerExpired 5000]

def r2Data : Tx := mkTx 100 1001 5001 fAck [0x41]

def r2OutstandingTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .sent r2Data (sMore),
   .timerExpired 5000]

/-- **Positive:** When nothing is outstanding (`earliestOutstanding = none`),
an RFC 3168 §6.1.2 pacing `.timerExpired` leaves RTO and `backoffs` unchanged. -/
theorem r2_rto_step_ecn_pacing_pos :
    earliestOutstanding agreed (proj (r2PacingPosTr.take 3)) = none ∧
    (rtoAfter rtoStd agreed r2PacingPosTr).rto = 1000 ∧
    (rtoAfter rtoStd agreed r2PacingPosTr).backoffs = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Negative (contrast):** When data is outstanding (`earliestOutstanding = some 1001`),
`.timerExpired` still backs off RTO (`1000 → 2000`) and increments `backoffs` (`0 → 1`). -/
theorem r2_rto_step_outstanding_neg :
    earliestOutstanding agreed (proj (r2OutstandingTr.take 4)) = some 1001 ∧
    (rtoAfter rtoStd agreed r2OutstandingTr).rto = 2000 ∧
    (rtoAfter rtoStd agreed r2OutstandingTr).backoffs = 1 ∧
    (rtoAfter rtoStd agreed r2OutstandingTr).rto ≠ 1000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `R1Ok` Split Witnesses (RFC 9293 §3.8.3 (b)/(e)) -/

def ecfgM3 : EndpointConfig :=
  { ecfg with r1 := .elapsed 3000, r2 := some (.elapsed 20000) }

def m3Data : Tx := mkTx 100 1001 5001 fAck [0x41]
def m3Retx1 : Tx := mkTx 3100 1001 5001 fAck [0x41]
def m3Retx2 : Tx := mkTx 7100 1001 5001 fAck [0x41]

def m3PosTr : List (Entry Unit) :=
  [.sent openSyn (sMore),                   -- 0
   .received peerSynAck (rMore),            -- 1
   .sent synAckAck (sMore),                 -- 2
   .sent m3Data (sMore),                    -- 3
   .negativeAdvice 3100,                    -- 4
   .report 3100 .excessiveRetransmission,   -- 5
   .sent m3Retx1 (sMore),                   -- 6
   .negativeAdvice 7100,                    -- 7
   .sent m3Retx2 (sMore)]                   -- 8

def m3NegNoAdviceTr : List (Entry Unit) :=
  [.sent openSyn (sMore),                   -- 0
   .received peerSynAck (rMore),            -- 1
   .sent synAckAck (sMore),                 -- 2
   .sent m3Data (sMore),                    -- 3
   .negativeAdvice 3100,                    -- 4
   .report 3100 .excessiveRetransmission,   -- 5
   .sent m3Retx1 (sMore),                   -- 6
   .sent m3Retx2 (sMore)]                   -- 7 (missing second negativeAdvice)

def m3NegNoReportTr : List (Entry Unit) :=
  [.sent openSyn (sMore),                   -- 0
   .received peerSynAck (rMore),            -- 1
   .sent synAckAck (sMore),                 -- 2
   .sent m3Data (sMore),                    -- 3
   .timerExpired 3100,                      -- 4 (R1 reached, reports on)
   .negativeAdvice 3100,                    -- 5
   .sent m3Retx1 (sMore)]                   -- 6 (missing report)

def m3NegReportBeforeR1Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),                   -- 0
   .received peerSynAck (rMore),            -- 1
   .sent synAckAck (sMore),                 -- 2
   .sent m3Data (sMore),                    -- 3 (t = 100)
   .report 500 .excessiveRetransmission,    -- 4 (t = 500: 400 ms < R1 = 3000 ms!)
   .timerExpired 3100,                      -- 5 (R1 reached, reports on)
   .negativeAdvice 3100,                    -- 6
   .sent m3Retx1 (sMore)]                   -- 7 (t = 3100: R1 reached, no post-R1 report)

/-- **Positive:** Two consecutive retransmissions past R1 in the same stall,
each preceded by fresh `.negativeAdvice` and sharing a single `.report _ .excessiveRetransmission`
from the start of the stall (once R1 is reached), satisfy the split `R1Ok`. -/
theorem m3_r1_split_pos : R1Ok ecfgM3 agreed m3PosTr := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz hsx hox hsz hoz _ hreach _ hmid
  have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hz).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (exfalso; omega)) <;>
    (dsimp only [m3PosTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hz; cases hz)
  · obtain ⟨k, hk, _⟩ := inRange32_some hoz
    have : synAckAck.seg.segLen = 0 := rfl; omega
  · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
    have hlen : m3Data.seg.segLen = 1 := rfl
    obtain rfl : k = 0 := by omega
    exact absurd hreach (by decide +kernel)
  · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
    have hlen : m3Retx1.seg.segLen = 1 := rfl
    obtain rfl : k = 0 := by omega
    have hi3 : i = 3 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [m3PosTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hx; try cases hx)
      · exact absurd hox (by decide +kernel)
      · exact absurd hox (by decide +kernel)
      · rfl
    subst hi3
    refine ⟨⟨4, 3100, by omega, by omega, rfl⟩, fun _ _ _ _ _ _ => ⟨5, 3100, ?_, by decide +kernel, rfl⟩⟩
    refine Or.inl ⟨by omega, fun l hl1 hl2 => ?_, fun l r mr hl1 hl2 hr => ?_⟩
    · rcases (show l = 5 ∨ l = 6 by omega) with rfl | rfl <;> decide +kernel
    · rcases (show l = 5 by omega) with rfl; cases hr
  · obtain ⟨k, hk, rfl⟩ := inRange32_some hoz
    have hlen : m3Retx2.seg.segLen = 1 := rfl
    obtain rfl : k = 0 := by omega
    have hi6 : i = 6 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [m3PosTr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hx; try cases hx)
      · exact absurd hox (by decide +kernel)
      · exact absurd hox (by decide +kernel)
      · exfalso
        have h6 := hmid 6 (by omega) (by omega) m3Retx1 sMore rfl (by decide +kernel)
        exact absurd h6 (by decide +kernel)
      · rfl
    subst hi6
    refine ⟨⟨7, 7100, by omega, by omega, rfl⟩, fun _ _ _ _ _ _ => ⟨5, 3100, ?_, by decide +kernel, rfl⟩⟩
    refine Or.inl ⟨by omega, fun l hl1 hl2 => ?_, fun l r mr hl1 hl2 hr => ?_⟩
    · rcases (show l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 by omega) with rfl | rfl | rfl | rfl <;>
        decide +kernel
    · rcases (show l = 5 ∨ l = 6 ∨ l = 7 by omega) with rfl | rfl | rfl <;> cases hr

/-- **Negative (a):** Omitting the second `.negativeAdvice` before `m3Retx2`
violates `R1Ok` (RFC 9293 §3.8.3 (b) still requires per-retransmission advice). -/
theorem m3_r1_split_neg_no_second_advice : ¬ R1Ok ecfgM3 agreed m3NegNoAdviceTr := by
  intro h
  obtain ⟨k, t, hki, hkj, hneg⟩ :=
    (h.1 6 7 m3Retx1 sMore m3Retx2 sMore 1001 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 => by omega)).1
  omega

/-- **Negative (b):** Omitting `.report _ .excessiveRetransmission` entirely,
although the expiry that reached R1 found `reportsOn = true`, violates `R1Ok`. -/
theorem m3_r1_split_neg_no_report : ¬ R1Ok ecfgM3 agreed m3NegNoReportTr := by
  intro h
  obtain ⟨k, t, hstall, _, hrep⟩ :=
    (h.1 3 6 m3Data sMore m3Retx1 sMore 1001 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 w o hk => by
        rcases (show k = 4 ∨ k = 5 by omega) with rfl | rfl <;> cases hk)).2 4 3100
      (Or.inl ⟨by omega, fun l hl1 hl2 => by
          rcases (show l = 4 ∨ l = 5 ∨ l = 6 by omega) with rfl | rfl | rfl <;> decide +kernel,
        fun l r mr hl1 hl2 hr => by
          rcases (show l = 4 ∨ l = 5 by omega) with rfl | rfl <;> cases hr⟩)
      rfl (by decide +kernel) (by decide +kernel)
  have hlt : k < 6 := hstall.elim (·.1) (·.1)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrep

/-- **Negative (c):** Emitting `.report _ .excessiveRetransmission` before R1
is reached (`t = 500`, only 400 ms after `t = 100` vs `R1 = 3000 ms`) and none after
violates `R1Ok` (RFC 9293 §3.8.3 (e): "when R1 is reached and before R2"). -/
theorem m3_r1_split_neg_report_before_r1 : ¬ R1Ok ecfgM3 agreed m3NegReportBeforeR1Tr := by
  intro h
  obtain ⟨k, t, hstall, hreachk, hrep⟩ :=
    (h.1 3 7 m3Data sMore m3Retx1 sMore 1001 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 w o hk => by
        rcases (show k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl <;> cases hk)).2 5 3100
      (Or.inl ⟨by omega, fun l hl1 hl2 => by
          rcases (show l = 5 ∨ l = 6 ∨ l = 7 by omega) with rfl | rfl | rfl <;> decide +kernel,
        fun l r mr hl1 hl2 hr => by
          rcases (show l = 5 ∨ l = 6 by omega) with rfl | rfl <;> cases hr⟩)
      rfl (by decide +kernel) (by decide +kernel)
  have hlt : k < 7 := hstall.elim (·.1) (·.1)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [m3NegReportBeforeR1Tr, List.getElem?_cons_zero, List.getElem?_cons_succ] at hrep; try cases hrep)
  exact absurd hreachk (by decide +kernel)


end TcpProtoSpec.TcpAuditR3Witnesses
