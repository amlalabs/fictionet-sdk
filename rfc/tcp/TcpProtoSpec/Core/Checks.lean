import TcpProtoSpec.Core.Should

namespace TcpProtoSpec

/-! ## Sanity checks of the definitions against hand-built segments

A SYN from 10.0.0.1:12345 to 10.0.0.2:80, seq 1000, window 64240, with
MSS 1460, SACK-Permitted, Timestamps (1, 0), NOP and Window Scale 7. The
checksum 0x049b was computed outside Lean with the RFC 1071 algorithm. -/

def exNet : Network := .ipv4 0x0a000001#32 0x0a000002#32

private def res {ε α : Type} : Except ε α → Sum ε α
  | .error e => .inl e
  | .ok a => .inr a

private def exSyn : Bytes :=
  [48, 57, 0, 80, 0, 0, 3, 232, 0, 0, 0, 0, 160, 2, 250, 240, 4, 155, 0, 0,
   2, 4, 5, 180, 4, 2, 8, 10, 0, 0, 0, 1, 0, 0, 0, 0, 1, 3, 3, 7]

#guard computedChecksum exNet exSyn == 0x049b
#guard match decode exNet exSyn with
  | .ok s => s.options == [.mss 1460, .sackPermitted, .timestamps 1 0, .windowScale 7] &&
      s.header.flags.syn && !s.header.flags.ack && s.header.dataOffset == 10 &&
      s.header.window == 64240 && s.data == [] && s.segLen == 1
  | .error _ => false
-- One flipped data bit breaks the checksum.
#guard res (decode exNet (exSyn.set 39 6) |>.map (·.options)) = .inl .badChecksum
#guard res (parseOptions [2, 4, 5]) = .inl (.illegalOptionLength 2)
#guard res (parseOptions [2, 3, 5, 0]) = .inl (.illegalOptionLength 2)
#guard res (parseOptions [30, 0]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [30, 1]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [30]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [0, 0, 1]) = .inl .nonZeroPadding
#guard res (parseOptions [1, 1, 3, 3, 15, 0, 0, 0]) = .inr [.windowScale 15]
#guard res (parseOptions [5, 10, 0, 0, 0, 1, 0, 0, 0, 2]) = .inr [.sack [⟨1, 2⟩]]
#guard res (parseOptions [5, 2]) = .inl (.illegalOptionLength 5)
#guard res (parseOptions [5, 6, 0, 0, 0, 1]) = .inl (.illegalOptionLength 5)
#guard res (parseOptions [4, 3, 0]) = .inl (.illegalOptionLength 4)
#guard effectiveShift 15 == 14
#guard lt32 0xffffffff 1 && !lt32 1 0xffffffff && !lt32 0 0x80000000 && !lt32 0x80000000 0
#guard maxSegmentLen exNet == 65515

-- Antipodal timestamps are neither older nor newer in the modular order.
private def exTsState : TsState :=
  { tsRecent := 0, tsRecentValid := true, lastAckSent := 1000 }
private def exTsSegment : Segment :=
  { header := parseHeader exSyn, options := [], data := [] }
#guard (paws exTsState exTsSegment (some 0x80000000) true).1 == .accept
#guard (paws exTsState exTsSegment (some 0x80000000) true).2.tsRecent == 0
#guard !pawsRecords exTsState exTsSegment (some 0x80000000) true
#guard (paws { exTsState with tsRecentValid := false } exTsSegment
  (some 0x80000000) true).2.tsRecent == 0x80000000

-- An error tolerance of a whole million parts per million is not proportional.
example (c : TsClock) : ¬ TsClockProportional c 1000000 := by
  intro h
  have := h.1
  omega

-- Concrete transition examples from RFC 9293 §3.10.7.4 and RFC 7323 §5.3.
private def exAgreed : Agreed :=
  { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

private def exSegment (seq ack : UInt32) (flags : Nat) (data : Bytes := []) : Segment :=
  { header := { (parseHeader exSyn) with seq := seq, ack := ack, flags := Flags.ofNat flags, window := 10 },
    options := [], data := data }

private def exTx (s : Segment) : Tx :=
  { t := 0, bytes := [], seg := s, ect := false,
    loc := { rcvWnd := 10, ipOptionSize := 0,
             sndUp := none, held := fun _ => false } }

private def exRx (s : Segment) (n : UInt32) (queued : List UInt32 := []) : Rx :=
  { t := 0, bytes := [],
    arrival := { segment := { s with header := { s.header with srcPort := 80, dstPort := 12345 } } },
    d := { rcvNxt := n, rcvWnd := 10, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process,
           ceHonored := false, queued := queued } }

private def exOpen : List Event :=
  [.sent (exTx (exSegment 1000 0 2)),
   .received (exRx (exSegment 2000 1001 18) 0),
   .sent (exTx (exSegment 1001 2001 16))]

/-- RFC 7323 section 2.4 rule 1: the gap beyond the current right edge
    remains in window for both SYN and RST when an earlier ACK covered it. -/
example :
    let rw : RcvWindow := { rcvNxt := 100, rcvWnd := 10, sentAcks := [(100, 20)] }
    InWindowOk rw (exSegment 115 1001 2 [7]) true ∧
      InWindowOk rw (exSegment 115 0 4) true ∧
      acceptable rw.rcvNxt rw.rcvWnd (exSegment 115 1001 2 [7]) = false ∧
      acceptable rw.rcvNxt rw.rcvWnd (exSegment 115 0 4) = false := by
  simp only [InWindowOk, InWindowOkFlags, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
    true_iff, remainingWindow]
  decide +kernel

/-- RFC 9293 section 3.10.7.4 fourth check, RFC 7323 section 2.4 rule 1, and
    RFC 5961 section 3.2: an earlier window admits the passive SYN, which
    returns to LISTEN. Reset mitigation uses `effectiveRcvWnd` (at least the
    retained announced window `(100, 20)`), so a nonexact RST at 115 gets a
    challenge ACK even if `d.rcvWnd` is declared 10, while a nonexact RST at
    125 (outside `[100, 120)`) is silently dropped. -/
example {net : TcpProtoSpec.Network} (cfg : LocalConfig) :
    let synAck := exSegment 1000 100 18
    let prior := [.received (exRx (exSegment 99 0 2) 0),
      .sent (exTx { synAck with header := { synAck.header with window := 20 } })]
    let syn := { (exRx (exSegment 115 1001 2 [7]) 100) with
      d := { (exRx (exSegment 115 1001 2 [7]) 100).d with action := .toListen } }
    let rstIn := { (exRx (exSegment 115 0 4) 100) with
      d := { (exRx (exSegment 115 0 4) 100).d with action := .replyAck } }
    let rstOut := { (exRx (exSegment 125 0 4) 100) with
      d := { (exRx (exSegment 125 0 4) 100).d with action := .dropSilent } }
    ActionOk net cfg exAgreed prior syn ∧
      ActionOk net { cfg with rfc5961Rst := true, ackThrottle := false } exAgreed prior rstIn ∧
      ¬ActionOk net { cfg with rfc5961Rst := true, ackThrottle := false } exAgreed prior
        { rstIn with d := { rstIn.d with action := .dropSilent } } ∧
      ActionOk net { cfg with rfc5961Rst := true, ackThrottle := false } exAgreed prior rstOut ∧
      ¬ActionOk net cfg exAgreed prior { syn with d := { syn.d with action := .process } } := by
  cbv
  decide

/-- A passive open in SYN-RECEIVED: the peer's SYN at 99, our <SYN,ACK>. -/
private def exPassive : List Event :=
  [.received (exRx (exSegment 99 0 2) 0), .sent (exTx (exSegment 1000 100 18))]

/-- `x` with the action `act`. -/
private def exActed (x : Rx) (act : RxAction) : Rx := { x with d := { x.d with action := act } }

/-- No invalid ACK was paced on `exPassive`. -/
private theorem exPassive_unpaced (cfg : LocalConfig) (t : Nat) :
    invalidAckPaced cfg exAgreed exPassive t = false := by
  unfold invalidAckPaced
  cases pace : cfg.invalidAckPaceMs with
  | none => rfl
  | some ms =>
    have none_at : invalidAckAt cfg exAgreed exPassive = none := by
      unfold invalidAckAt; rw [pace]; rfl
    simp only [none_at]

/-- RFC 9293 section 3.10.7.4 and the early SYN,ACK resend of
    `DEVIATIONS.md`: in passive SYN-RECEIVED the opening SYN again, whose
    text reaches into the window, is acceptable. It is dropped and the
    <SYN,ACK> is owed again; returning to LISTEN is wrong, and so is dropping
    it with no reply. -/
example {net : TcpProtoSpec.Network} (cfg : LocalConfig) :
    let syn := exRx (exSegment 99 0 2 [7]) 100
    InWindowOk { rcvNxt := 100, rcvWnd := 10, sentAcks := sentAcks exAgreed exPassive } syn.seg
        true ∧
      synInWindow exAgreed exPassive syn = false ∧
      (∀ act, ActionOk net cfg exAgreed exPassive (exActed syn act) ↔ act = .replyAck) ∧
      demandedReply exAgreed exPassive (exActed syn .replyAck) = some .synAck := by
  refine ⟨?_, by decide +kernel, fun act => ?_, by decide +kernel⟩
  · constructor
    · intro _
      left
      decide +kernel
    · intro _
      rfl
  · have phased : phase exAgreed exPassive = .synReceived := by decide +kernel
    have live : timeWait exAgreed exPassive = false := by decide +kernel
    have retry : passiveSynRetry exAgreed exPassive (exActed (exRx (exSegment 99 0 2 [7]) 100) act)
        = true := (by decide +kernel : passiveSynRetry exAgreed exPassive
          (exActed (exRx (exSegment 99 0 2 [7]) 100) .replyAck) = true)
    have listens : relistens exAgreed exPassive = true := by decide +kernel
    have sent : (ourSyns exPassive).isEmpty = false := by decide +kernel
    have flags : (exActed (exRx (exSegment 99 0 2 [7]) 100) act).seg.header.flags.rst = false := rfl
    simp [ActionOk, SyncedActionOk, phased, live, retry, listens, sent, flags, exPassive_unpaced,
      show (exActed (exRx (exSegment 99 0 2 [7]) 100) act).d.verdict = .accept from rfl,
      show (exActed (exRx (exSegment 99 0 2 [7]) 100) act).d.inWindow = true from rfl,
      show (exActed (exRx (exSegment 99 0 2 [7]) 100) act).d.action = act from rfl]

#guard established exAgreed exOpen
#guard !(sndState exAgreed [.sent (exTx (exSegment 1000 0 2))]).synAcked
-- A later valid ACK preserves establishment after crossing the half-space.
#guard
  let prior := { (sndState exAgreed exOpen) with una := 0x800003e8, nxt := 0x800003ea }
  let next := sndStep exAgreed prior
    (exOpen, .received (exRx (exSegment 2001 0x800003e9 16) 2001))
  next.una == 0x800003e9 && !lt32 1000 next.una && next.synAcked
#guard ((receiveState exAgreed exOpen).map (·.next)) == some 2001

private def exHole : List Event :=
  exOpen ++ [.received (exRx (exSegment 2003 1001 16 [3, 4]) 2001 [2003, 2004])]
#guard ((receiveState exAgreed exHole).map (·.next)) == some 2001
#guard ((receiveState exAgreed (exHole ++
  [.received (exRx (exSegment 2001 1001 16 [1, 2]) 2001)])).map (·.next)) == some 2005
#guard receivePositions exAgreed exOpen (exRx (exSegment 2009 1001 16 [1, 2, 3, 4]) 2001)
  == [2009, 2010]
#guard needsAck exAgreed exOpen (exRx (exSegment 1999 1001 16 [1, 2, 3, 4]) 2001)
#guard consumePositions 3 0xffffffff [0xffffffff, 0, 1] == 2
#guard remainingWindow 105 (100, 10) == some (105, 5)
#guard remainingWindow 110 (100, 10) == none

/-- RFC 9293 §3.10.7.3 and §3.10.7.4 fifth check, the crossing run: our
<SYN> (ISS 1000), the peer's crossing <SYN> without ACK, which owes the
<SYN,ACK>, then, before it goes out, a bare ACK of ISS+1. The connection is
ESTABLISHED and owes the ACK of the peer's SYN, no longer the <SYN,ACK>. -/
private def exCrossSynThenAck : List Event :=
  [.sent (exTx (exSegment 1000 0 2)),
   .received { exRx (exSegment 2000 0 2) 0 with
     d := { (exRx (exSegment 2000 0 2) 0).d with activeOpen := true } },
   .received (exRx (exSegment 2001 1001 16) 2001)]
#guard phase exAgreed (exCrossSynThenAck.take 2) == .synReceived
#guard owedReplies exAgreed (exCrossSynThenAck.take 2) == [.synAck]
#guard established exAgreed exCrossSynThenAck
#guard owedReplies exAgreed exCrossSynThenAck == [.ack 2001]
-- Without the crossing ACK's establishment (an ACK below ISS+1), the <SYN,ACK> stays owed.
#guard owedReplies exAgreed ((exCrossSynThenAck.take 2) ++
  [.received (exRx (exSegment 2001 1000 16) 2001)]) == [.synAck]

-- A duplicate crossing SYN adds an ordinary ACK behind the owed SYN-ACK.
private def exCrossSynRepeated : List Event :=
  (exCrossSynThenAck.take 2) ++ [.received
    { exRx (exSegment 2000 0 2) 2001 with
      d := { (exRx (exSegment 2000 0 2) 2001).d with action := .replyAck } }]

#guard owedReplies exAgreed exCrossSynRepeated == [.synAck, .ack 2001]
#guard owedReplies exAgreed (exCrossSynRepeated ++
  [.sent (exTx (exSegment 1000 2001 18))]) == []

-- A SYN-ACK leaves a later ACK beyond its coverage, the reset and the
-- active open completion ACK in their original order.
#guard owedStep exAgreed
  [.synAck, .ack 2002, .rst (exSegment 2000 0 2), .ack 2000, .ackData]
  ([], .sent (exTx (exSegment 1000 2001 18))) ==
    [.ack 2002, .rst (exSegment 2000 0 2), .ackData]
#guard owedStep exAgreed [.synAck, .ack 2001]
  ([], .sent (exTx (exSegment 1000 2001 2))) == [.ack 2001]

-- A retransmitted passive SYN shares the outstanding SYN,ACK. Its send
-- also covers an ordinary ACK, whichever request arrived first.
#guard
  let syn := exRx (exSegment 2000 0 2) 2001
  let again := { syn with d := { syn.d with verdict := .outsideWindow, inWindow := false, action := .replyAck } }
  let ack := exRx (exSegment 1999 0 16) 2001
  let ack := { ack with d := { ack.d with verdict := .outsideWindow, inWindow := false, action := .replyAck } }
  let send := Event.sent (exTx (exSegment 1000 2001 18))
  let base := [Event.received syn, send]
  let ackFirst := base ++ [.received ack, .received again, .received again]
  let synFirst := base ++ [.received again, .received again, .received ack]
  let quiet := { again with d := { again.d with action := .dropSilent } }
  owedReplies exAgreed ackFirst == [.ack 2001, .synAck] &&
    owedReplies exAgreed synFirst == [.synAck, .ack 2001] &&
    (owedReplies exAgreed (ackFirst ++ [send])).isEmpty &&
    (owedReplies exAgreed (synFirst ++ [send])).isEmpty &&
    (owedReplies exAgreed (base ++ [.received quiet])).isEmpty

private def exFlight : List Event := exOpen ++ [.sent (exTx (exSegment 1001 2001 16 [1, 2, 3, 4]))]
private def exPartialAck : List Event :=
  exFlight ++ [.received (exRx (exSegment 2001 1003 16) 2001)]
#guard (sndState exAgreed exPartialAck).una == 1003
#guard (sentOctets exAgreed exPartialAck).length == 4
#guard sentBefore exAgreed exPartialAck 1001
#guard (sentOctets exAgreed (exPartialAck ++
  [.received (exRx (exSegment 2001 1005 16) 2001)])).isEmpty

/-- RFC 9293 §3.8.4: compatibility garbage does not become stream data. -/
example :
    let probe := exTx (exSegment 1000 2001 16 [99])
    keepAliveForm (sndState exAgreed exOpen) probe.seg = true ∧
      (sndState exAgreed (exOpen ++ [.sent probe])).nxt = 1001 ∧
      (sentOctets exAgreed (exOpen ++ [.sent probe])).isEmpty = true := by
  decide +kernel

/-- RFC 9293 §3.8.4: two octets and outstanding data are not keep-alives. -/
example :
    keepAliveForm (sndState exAgreed exOpen) (exSegment 1000 2001 16 [1, 2]) = false ∧
      keepAliveForm (sndState exAgreed exFlight) (exSegment 1004 2001 16 [99]) = false := by
  decide +kernel

-- Crossed SYNs can negotiate timestamps through their SYNACK exchange.
def exCrossAgreed : Agreed := { exAgreed with sendMss := 536, tsOk := true }
def exCrossOpen : List Event :=
  [.sent (exTx { (exSegment 1000 0 2) with options := [.timestamps 10 0] }),
   .received (exRx (exSegment 2000 0 2) 0),
   .sent (exTx { (exSegment 1000 2001 18) with options := [.timestamps 11 0] })]
/-- `exCrossOpen` with a TSopt on the peer's initial SYN. -/
def exCrossStampedOpen : List Event :=
  [.sent (exTx { (exSegment 1000 0 2) with options := [.timestamps 10 0] }),
   .received (exRx { (exSegment 2000 0 2) with options := [.timestamps 5 0] } 0),
   .sent (exTx { (exSegment 1000 2001 18) with options := [.timestamps 11 0] })]
def exCrossResponse : Rx :=
  let r := exRx { (exSegment 2000 1001 18) with options := [.timestamps 20 10] } 2001
  { r with d := { r.d with inWindow := false, tsVal := some 20,
                           verdict := .outsideWindow, action := .replyAck } }
#guard !tsOkNow exCrossAgreed exCrossOpen
#guard crossingSynAck exCrossOpen exCrossResponse
#guard tsOkNow exCrossAgreed (exCrossOpen ++ [.received exCrossResponse])
#guard ((tsState exCrossAgreed (exCrossOpen ++ [.received exCrossResponse])).map
  (·.st.tsRecent)) == some 20
#guard !crossingSynAck exCrossOpen
  { exCrossResponse with arrival := { exCrossResponse.arrival with segment :=
    { exCrossResponse.seg with header := { exCrossResponse.seg.header with ack := 1002 } } } }
#guard !tsOkNow exCrossAgreed (exCrossOpen ++ [.received
  { exCrossResponse with arrival := { exCrossResponse.arrival with segment :=
    { exCrossResponse.seg with header := { exCrossResponse.seg.header with ack := 1002 } } } }])

-- A permitted crossed SYNACK can complete window-scale negotiation.
private def exCrossWindowAgreed : Agreed :=
  { exAgreed with sendMss := 536, rcvShift := 3, sndShift := 7 }
private def exCrossWindowOpen : List Event :=
  [.sent (exTx (exSegment 1000 0 2)),
   .received (exRx { (exSegment 2000 0 2) with options := [.windowScale 7] } 0)]
private def exCrossWindowReply : Tx :=
  exTx { (exSegment 1000 2001 18) with options := [.windowScale 3] }
#guard rcvShiftNow exCrossWindowAgreed exCrossWindowOpen == 0
#guard sndShiftNow exCrossWindowAgreed exCrossWindowOpen == 0
#guard rcvShiftNow exCrossWindowAgreed
  (exCrossWindowOpen ++ [.sent exCrossWindowReply]) == 3
#guard sndShiftNow exCrossWindowAgreed
  (exCrossWindowOpen ++ [.sent exCrossWindowReply]) == 7
#guard !crossingOptionsSettled (exCrossWindowOpen ++ [.received
  { exCrossResponse with arrival := { exCrossResponse.arrival with segment :=
    { exCrossResponse.seg with options := [] } } }])

-- RFC 9293 §3.1 accepts arbitrary option alignment and unknown options.
#guard res (parseOptions [30, 2, 3, 3, 14, 3, 3, 0]) =
  .inr [.unknown 30 [], .windowScale 14, .windowScale 0]

-- A concrete wire SYN satisfies the complete trace contract.

/-- Injective encoding of a connection 4-tuple `(net, lp, rp)` into `Nat` for
the example keyed offset `exWireOffset` (RFC 6528 §3). -/
def connIdNat (net : Network) (lp rp : UInt16) : Nat :=
  let ports := lp.toNat + 2 ^ 16 * rp.toNat
  match net with
  | .ipv4 s d => 2 * (ports + 2 ^ 32 * (s.toNat + 2 ^ 32 * d.toNat))
  | .ipv6 s d => 1 + 2 * (ports + 2 ^ 32 * (s.toNat + 2 ^ 128 * d.toNat))

theorem connIdNat_injective {n₁ n₂ : Network} {lp₁ rp₁ lp₂ rp₂ : UInt16}
    (h : connIdNat n₁ lp₁ rp₁ = connIdNat n₂ lp₂ rp₂) :
    (n₁, lp₁, rp₁) = (n₂, lp₂, rp₂) := by
  have hlp₁ : lp₁.toNat < 2 ^ 16 := lp₁.toNat_lt
  have hrp₁ : rp₁.toNat < 2 ^ 16 := rp₁.toNat_lt
  have hlp₂ : lp₂.toNat < 2 ^ 16 := lp₂.toNat_lt
  have hrp₂ : rp₂.toNat < 2 ^ 16 := rp₂.toNat_lt
  cases n₁ with
  | ipv4 s₁ d₁ =>
    cases n₂ with
    | ipv4 s₂ d₂ =>
      simp only [connIdNat] at h
      have hs₁ : s₁.toNat < 2 ^ 32 := s₁.isLt
      have hs₂ : s₂.toNat < 2 ^ 32 := s₂.isLt
      have hlp : lp₁.toNat = lp₂.toNat := by omega
      have hrp : rp₁.toNat = rp₂.toNat := by omega
      have hs : s₁.toNat = s₂.toNat := by omega
      have hd : d₁.toNat = d₂.toNat := by omega
      have hlp' : lp₁ = lp₂ := UInt16.toNat_inj.mp hlp
      have hrp' : rp₁ = rp₂ := UInt16.toNat_inj.mp hrp
      have hs' : s₁ = s₂ := BitVec.eq_of_toNat_eq hs
      have hd' : d₁ = d₂ := BitVec.eq_of_toNat_eq hd
      subst hlp' hrp' hs' hd'
      rfl
    | ipv6 s₂ d₂ =>
      simp only [connIdNat] at h
      omega
  | ipv6 s₁ d₁ =>
    cases n₂ with
    | ipv4 s₂ d₂ =>
      simp only [connIdNat] at h
      omega
    | ipv6 s₂ d₂ =>
      simp only [connIdNat] at h
      have hs₁ : s₁.toNat < 2 ^ 128 := s₁.isLt
      have hs₂ : s₂.toNat < 2 ^ 128 := s₂.isLt
      have hlp : lp₁.toNat = lp₂.toNat := by omega
      have hrp : rp₁.toNat = rp₂.toNat := by omega
      have hs : s₁.toNat = s₂.toNat := by omega
      have hd : d₁.toNat = d₂.toNat := by omega
      have hlp' : lp₁ = lp₂ := UInt16.toNat_inj.mp hlp
      have hrp' : rp₁ = rp₂ := UInt16.toNat_inj.mp hrp
      have hs' : s₁ = s₂ := BitVec.eq_of_toNat_eq hs
      have hd' : d₁ = d₂ := BitVec.eq_of_toNat_eq hd
      subst hlp' hrp' hs' hd'
      rfl

/-- F() for the checks below: depends on both the secret and the connection
    4-tuple `(net, lp, rp)` by xoring bit 0 of the secret with bit
    `connIdNat net lp rp + 1`. Reduces definitionally to `0` at `secret = 0`. -/
@[irreducible] def exWireOffset (secret : Nat) (net : Network) (lp rp : UInt16) : Nat :=
  if secret == 0 then 0
  else if (secret.testBit 0) != (secret.testBit (connIdNat net lp rp + 1)) then 1 else 0

theorem exWireOffset_eq (secret : Nat) (net : Network) (lp rp : UInt16) :
    exWireOffset secret net lp rp =
      if (secret.testBit 0) != (secret.testBit (connIdNat net lp rp + 1)) then 1 else 0 := by
  unfold exWireOffset
  cases secret with
  | zero => simp
  | succ n => simp

theorem exWireOffset_zero (net : Network) (lp rp : UInt16) :
    exWireOffset 0 net lp rp = 0 := by
  unfold exWireOffset
  rfl

theorem exWireOffset_one (net : Network) (lp rp : UInt16) :
    exWireOffset 1 net lp rp = 1 := by
  rw [exWireOffset_eq]
  have h0 : (1 : Nat).testBit 0 = true := by decide
  have hk : (1 : Nat).testBit (connIdNat net lp rp + 1) = false := by
    apply Nat.testBit_lt_two_pow
    have : 2 ≤ 2 ^ (connIdNat net lp rp + 1) := by
      have h1 : 1 ≤ 2 ^ connIdNat net lp rp := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    omega
  simp [h0, hk]

/-- Pick the timer's origin so this example retains wire ISN 1000 for the
    secret 0. The timer still advances by 250 counts per millisecond. -/
def exWireConfig : LocalConfig :=
  { initialPathLimit := 1500, mmsR := 1500, rcvBuff := 65535, rcvShiftWanted := 7,
    clock := { ticks := fun t => t, offset := 0 },
    isnClock := fun t => t * 250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80),
    isnOffset := exWireOffset 0,
    rfc5961Rst := false, rfc5961Syn := false, rfc5961Ack := false,
    maxSndWndCap := none }

/-- One public timer for every secret; only F() changes with the secret. -/
def exWireCfgOf (secret : Nat) : LocalConfig :=
  { exWireConfig with isnOffset := exWireOffset secret }

theorem exWireCfgOf_zero : exWireCfgOf 0 = exWireConfig := rfl

theorem exWireOffset_differ : exWireOffset 0 exNet 12345 80 ≠ exWireOffset 1 exNet 12345 80 := by
  rw [exWireOffset_zero, exWireOffset_one]
  decide

theorem isnPrfOk_exWireOffset (base : LocalConfig) :
    IsnPrfOk (fun secret => { base with isnOffset := exWireOffset secret }) := by
  refine ⟨fun s net₁ net₂ lp₁ rp₁ lp₂ rp₂ hne => ?_⟩
  let k₁ := connIdNat net₁ lp₁ rp₁ + 1
  let k₂ := connIdNat net₂ lp₂ rp₂ + 1
  have hk : k₁ ≠ k₂ := fun h => hne (connIdNat_injective (by omega))
  refine ⟨s ^^^ 2 ^ k₂, ?_, ?_⟩
  · dsimp only
    rw [exWireOffset_eq, exWireOffset_eq]
    have h0 : (s ^^^ 2 ^ k₂).testBit 0 = s.testBit 0 := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [k₂]
    have h1 : (s ^^^ 2 ^ k₂).testBit k₁ = s.testBit k₁ := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [Ne.symm hk]
    change (if (s ^^^ 2 ^ k₂).testBit 0 != (s ^^^ 2 ^ k₂).testBit k₁ then 1 else 0) =
      (if s.testBit 0 != s.testBit k₁ then 1 else 0)
    rw [h0, h1]
  · dsimp only
    rw [exWireOffset_eq, exWireOffset_eq]
    have h0 : (s ^^^ 2 ^ k₂).testBit 0 = s.testBit 0 := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [k₂]
    have h2 : (s ^^^ 2 ^ k₂).testBit k₂ = !s.testBit k₂ := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp
    change (if (s ^^^ 2 ^ k₂).testBit 0 != (s ^^^ 2 ^ k₂).testBit k₂ then 1 else 0) ≠
      (if s.testBit 0 != s.testBit k₂ then 1 else 0)
    rw [h0, h2]
    cases s.testBit 0 <;> cases s.testBit k₂ <;> decide

theorem isnKeyedOk_exWireOffset (base : LocalConfig) :
    IsnKeyedOk (fun secret => { base with isnOffset := exWireOffset secret }) := by
  refine ⟨fun _ _ => rfl, ⟨0, 1, exNet, 12345, 80, exWireOffset_differ⟩, ?_⟩
  let k₁ := connIdNat exNet 12345 80 + 1
  let k₂ := connIdNat exNet 12346 80 + 1
  have hk : k₁ ≠ k₂ := fun h => (by decide : (exNet, (12345 : UInt16), (80 : UInt16)) ≠
    (exNet, 12346, 80)) (connIdNat_injective (by omega))
  refine ⟨2 ^ k₂, exNet, exNet, 12345, 80, 12346, 80, by decide, ?_⟩
  dsimp only
  rw [exWireOffset_eq, exWireOffset_eq]
  have h0 : (2 ^ k₂ : Nat).testBit 0 = false := by rw [Nat.testBit_two_pow]; simp [k₂]
  have h1 : (2 ^ k₂ : Nat).testBit k₁ = false := by rw [Nat.testBit_two_pow]; simp [Ne.symm hk]
  have h2 : (2 ^ k₂ : Nat).testBit k₂ = true := by rw [Nat.testBit_two_pow]; simp
  change (if (2 ^ k₂ : Nat).testBit 0 != (2 ^ k₂ : Nat).testBit k₁ then 1 else 0) ≠
    (if (2 ^ k₂ : Nat).testBit 0 != (2 ^ k₂ : Nat).testBit k₂ then 1 else 0)
  rw [h0, h1, h2]
  decide

theorem exWireKeyed : IsnKeyedOk exWireCfgOf :=
  isnKeyedOk_exWireOffset exWireConfig

theorem exWirePrf : IsnPrfOk exWireCfgOf :=
  isnPrfOk_exWireOffset exWireConfig

/-- RFC 9293 §3.4.1 (MUST-9): `IsnKeyedOk` rejects an F() fixed in advance:
    every secret gets the secret 0's F(). -/
example : ¬IsnKeyedOk (fun (_ : Nat) => exWireConfig) := by
  rintro ⟨_, ⟨_, _, _, _, _, hne⟩, _⟩
  exact hne rfl

theorem exWireOffset_lt (secret : Nat) : exWireOffset secret exNet 12345 80 < 2 ^ 32 := by
  rw [exWireOffset_eq]
  split <;> decide

/-- The former configuration: the timer subtracts each secret's own F(). -/
def exCancelCfgOf (secret : Nat) : LocalConfig :=
  { exWireConfig with
    isnClock := fun t => t * 250 + (2 ^ 32 + 750 - exWireOffset secret exNet 12345 80),
    isnOffset := exWireOffset secret }

/-- RFC 9293 section 3.4.1: the cancelling timer still passes the clock
    rate check and makes the ISN public for every secret and time. -/
private theorem cancellingClock_public (secret : Nat) :
    IsnClockOk (exCancelCfgOf secret).isnClock 0 ∧
    ∀ t, UInt32.ofNat ((exCancelCfgOf secret).isnClock t +
      (exCancelCfgOf secret).isnOffset exNet 12345 80) = UInt32.ofNat (t * 250 + 750) := by
  constructor
  · exact isnClockOk_exact _
  · intro t
    have bound := exWireOffset_lt secret
    change UInt32.ofNat (t * 250 + (2 ^ 32 + 750 - exWireOffset secret exNet 12345 80) +
      exWireOffset secret exNet 12345 80) = _
    rw [show t * 250 + (2 ^ 32 + 750 - exWireOffset secret exNet 12345 80) +
      exWireOffset secret exNet 12345 80 = 2 ^ 32 + (t * 250 + 750) by omega]
    simp [UInt32.ofNat_add]

/-- RFC 9293 section 3.4.1: the keyed obligation rejects that cancelling
    timer, because M must be independent of the secret. -/
private theorem cancellingClock_rejected : ¬IsnKeyedOk exCancelCfgOf := by
  intro ⟨hsame, _⟩
  have hc := congrArg (fun clk : Nat → Nat => clk 0) (hsame 0 1)
  dsimp only [exCancelCfgOf] at hc
  have h0 := exWireOffset_lt 0
  have h1 := exWireOffset_lt 1
  have heq : exWireOffset 0 exNet 12345 80 = exWireOffset 1 exNet 12345 80 := by omega
  exact exWireOffset_differ heq

def exWireSend : Tx :=
  { t := 1, bytes := exSyn,
    seg := { header := parseHeader exSyn, options := [.mss 1460, .sackPermitted, .timestamps 1 0, .windowScale 7], data := [] },
    ect := false,
    loc := { rcvWnd := 64240, ipOptionSize := 0,
             sndUp := none, held := fun _ => false } }
def exWireAgreed : Agreed :=
  { sendMss := 536, rcvShift := 0, sndShift := 0, tsOk := false }

theorem exWireIsn :
    UInt32.ofNat (exWireConfig.isnClock 1 + exWireConfig.isnOffset exNet 12345 80) = 1000 := by
  have bound := exWireOffset_lt 0
  change UInt32.ofNat (250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80) +
    exWireOffset 0 exNet 12345 80) = 1000
  rw [show 250 + (2 ^ 32 + 750 - exWireOffset 0 exNet 12345 80) +
    exWireOffset 0 exNet 12345 80 = 2 ^ 32 + 1000 by omega]
  decide

/-- RFC 7323 §5.7 and RFC 9293 §3.7.2: a larger probe consumes a specific
    service request; a normal packet stays under the reduced path bound. -/
example :
    let negotiated := exCrossOpen ++ [.received exCrossResponse]
    let reduced := negotiated ++ [.pathMtuReduced 1 1000]
    let authorized := reduced ++ [.pathProbeRequested 1 1001 1500]
    let probe := { exWireSend with
      seg := exSegment 1001 2001 16, bytes := List.replicate 1200 0,
      pathProbeLimit := some 1500 }
    PathMtuSendOk exWireConfig exCrossAgreed authorized probe ∧
      ¬PathMtuSendOk exWireConfig exCrossAgreed reduced probe ∧
      ¬PathMtuSendOk exWireConfig exCrossAgreed authorized { probe with pathProbeLimit := none } ∧
      pathLimit exWireConfig authorized = 1000 := by
  simp only [PathMtuSendOk]
  decide +kernel

theorem wireSynTrace :
    ValidTrace exWireCfgOf 0 exNet 0 exWireAgreed
      [.sent exWireSend] := by
  have hprop : TsClockProportional exWireConfig.clock 0 := by
    refine ⟨by decide, 1, 1, by decide, by decide, by decide, by decide, ?_⟩
    intro t₁ t₂ h
    dsimp [exWireConfig]
    constructor <;> omega
  have hbytes (t : Nat) : bytesSent [.sent exWireSend] t = 0 := by
    simp [bytesSent, txs, Event.tx?, exWireSend, List.filter_cons]
    split <;> rfl
  have hclock : TsClockOk exWireConfig.clock 0 (bytesSent [.sent exWireSend]) mslMs := by
    refine ⟨hprop, ?_, ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ h
      exact h
    · intro t₁ t₂ h
      dsimp [exWireConfig]
      constructor <;> omega
    · rw [hbytes]
      decide
    · intro t₁ t₂ h
      simp only [hbytes, Nat.sub_self]
      dsimp [exWireConfig]
      omega
    · intro t₁ t₂ h ht
      dsimp [exWireConfig, mslMs] at *
      omega
  have hisn : IsnClockOk exWireConfig.isnClock 0 ∧ IsnKeyedOk exWireCfgOf := by
    exact ⟨isnClockOk_exact _, exWireKeyed⟩
  have hencode : Encodes exNet exWireSend.seg exWireSend.bytes := by
    unfold Encodes
    refine ⟨?_, by decide, by decide⟩
    have h : res (decode exNet exWireSend.bytes) = Sum.inr exWireSend.seg := by decide +kernel
    cases hd : decode exNet exWireSend.bytes with
    | error e => simp [hd, res] at h
    | ok seg =>
      simp [hd, res] at h
      exact congrArg Except.ok h
  have hsend : SendOk exNet exWireConfig exWireAgreed [] exWireSend := by
    unfold SendOk
    refine ⟨hencode, ?_⟩
    simp [SendRules, SendSequenceOk, DataWindowOk, keepAliveForm,
      PathMtuSendOk, SegmentSizeOk, effSndMss, sendMssNow, mmsSFor, pathLimit,
      owedReplies, withPrefix, withPrefixAux, sndState, SndState.init,
      sentOctets, ourFinSeq, phase, established, peerSyn, txs, rxs,
      Event.tx?, Event.rx?, ourSyns, tsOkNow, handshakeSeen, peerSyns,
      tsState, synced, isProbe, effectiveWindow, peerAckWindow, ectEver, cwrPending,
      exWireSend, exWireConfig, exWireAgreed, exNet, Network.version,
      defaultSendMss, maxSegmentLen, Segment.isSyn,
      Segment.isInitialSyn, Segment.isSynAck, Segment.mssValues,
      Segment.wsValues, Segment.tsValues, Segment.sackValues,
      Segment.hasSackPermitted, Segment.isEcnSetupSynAck,
      LocalConfig.tsValue, maxShift, Flags.ofNat, Nat.testBit, parseHeader, byteAt, be16At, be32At,
      exSyn, inRange32, OfferedEdgeOk, maxOfferedEdge]
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ConnectionPortsOk]
  · simp [exWireConfig]
  · trivial
  · intro _ _
    exact hclock
  · intro _
    exact hisn
  · intro i j r hij hi
    cases i <;> simp at hi
  · refine ⟨fun n => by
      rcases n with _ | n <;>
        simp [acksSpent, withPrefix, withPrefixAux, bareAck, exWireSend, Flags.ofNat,
          Nat.testBit, parseHeader, byteAt, exSyn],
      fun pe hp => by
        simp [withPrefix, withPrefixAux] at hp
        subst pe
        simp [bareAck, exWireSend, Flags.ofNat, Nat.testBit, parseHeader, byteAt, exSyn]⟩
  · intro pe hp
    simp [withPrefix, withPrefixAux] at hp
    subst pe
    simp [EventOk, AgreedOk, peerSyn, handshakeSeen, rxs, Event.rx?,
      ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx,
      pendingAbort, lastAck, timeWait, ourFinSeq, txs, activeClose]
    exact hsend

def corruptSynTrace : List Event :=
  [.sent { exWireSend with bytes := exSyn.set 39 6 }]

/-- The named sound wire trace is accepted; checksum corruption invalidates its send. -/
example :
    ValidTrace exWireCfgOf 0 exNet 0 exWireAgreed
        [.sent exWireSend] ∧
      ¬ValidTrace exWireCfgOf 0 exNet 0 exWireAgreed
        corruptSynTrace := by
  refine ⟨wireSynTrace, ?_⟩
  intro invalid
  have event := invalid.2.2.2.2.2.2.2.2.2.2.2
    ([], Event.sent { exWireSend with bytes := exSyn.set 39 6 })
    (by simp [corruptSynTrace, withPrefix, withPrefixAux])
  have encoding := event.2.2.2.2.2.2.1
  have checksum := encoding.2.2
  have corrupted : onesEq (parseHeader (exSyn.set 39 6)).checksum.toNat
      (computedChecksum exNet (exSyn.set 39 6)) = false := by decide +kernel
  rw [corrupted] at checksum
  cases checksum

/-! ## RFC examples and rejection inputs

The SACK edges are the values in RFC 2018 section 7. These checks exercise wire
interpretation, including the recommended alignment in RFC 7323 appendix A.
-/

/-- RFC 2018 section 7: the last row of the missing-first-packet example. -/
example : res (parseOptions [5, 10, 0, 0, 21, 124, 0, 0, 35, 40]) =
    .inr [.sack [⟨5500, 9000⟩]] := by
  decide +kernel

/-- RFC 2018 section 7: the three separate blocks in the alternating-loss example. -/
example : res (parseOptions
    [5, 26, 0, 0, 31, 64, 0, 0, 33, 52, 0, 0, 27, 88, 0, 0, 29, 76,
     0, 0, 23, 112, 0, 0, 25, 100]) =
    .inr [.sack [⟨8000, 8500⟩, ⟨7000, 7500⟩, ⟨6000, 6500⟩]] := by
  decide +kernel

/-- RFC 7323 appendix A: two no-ops align the timestamp's two words. -/
example : res (parseOptions [1, 1, 8, 10, 0, 0, 0, 1, 0, 0, 0, 120]) =
    .inr [.timestamps 1 120] := by
  decide +kernel

/-- RFC 7323 section 4.3: delayed acknowledgments retain the earliest timestamp. -/
example :
    let first := (paws { tsRecent := 0, tsRecentValid := true, lastAckSent := 100 }
      (exSegment 100 0 16) (some 1) true).2
    let second := (paws first (exSegment 101 0 16) (some 2) true).2
    let third := (paws second (exSegment 102 0 16) (some 3) true).2
    [first.tsRecent, second.tsRecent, third.tsRecent] = [1, 1, 1] := by
  decide +kernel

/-- RFC 7323 section 4.3: a filled hole replaces the timestamp, while later holes do not. -/
example :
    let a := (paws { tsRecent := 0, tsRecentValid := true, lastAckSent := 100 }
      (exSegment 100 0 16) (some 1) true).2
    let c := (paws { a with lastAckSent := 101 } (exSegment 102 0 16) (some 3) true).2
    let b := (paws c (exSegment 101 0 16) (some 2) true).2
    let e := (paws { b with lastAckSent := 103 } (exSegment 104 0 16) (some 5) true).2
    let d := (paws e (exSegment 103 0 16) (some 4) true).2
    [a.tsRecent, c.tsRecent, b.tsRecent, e.tsRecent, d.tsRecent] = [1, 1, 2, 2, 4] := by
  decide +kernel

/-- Malformed MSS, SACK and timestamp lengths, padding, and checksum corruption are rejected. -/
example :
    res (parseOptions [2, 3, 5]) = .inl (.illegalOptionLength 2) ∧
    res (parseOptions [5, 6, 0, 0, 0, 1]) = .inl (.illegalOptionLength 5) ∧
    res (parseOptions [8, 9, 0, 0, 0, 1, 0, 0, 0]) = .inl (.illegalOptionLength 8) ∧
    res (parseOptions [0, 1]) = .inl .nonZeroPadding ∧
    res (decode exNet (exSyn.set 39 6)) = .inl .badChecksum := by
  decide +kernel

/-- RFC 7323 appendix F and section 2.4: the preceding scaled advertisement still covers this byte. -/
example : InWindowOk { rcvNxt := 1045, rcvWnd := 128, sentAcks := [(1040, 256)] }
    (exSegment 1295 0 16 [0]) true := by
  constructor
  · intro _
    right
    exact ⟨(1040, 256), by simp, (1045, 251), by decide +kernel, by decide +kernel⟩
  · intro _
    rfl

/-- RFC 3168 section 6.1.1, simultaneous open: our ECN-setup SYN crosses the
peer's non-ECN-setup SYN, then the peer's ECN-setup SYN,ACK arrives. Both
sides sent an ECN-setup SYN or SYN,ACK and we sent no non-ECN-setup one, but
the peer's non-ECN-setup SYN arrived, so no data is marked ("If a host has
received at least one non-ECN-setup SYN or non-ECN-setup SYN-ACK packet,
then it SHOULD NOT set ECT on data packets"). -/
example :
    let tr : List Event :=
      [.sent (exTx (exSegment 1000 0 194)),
       .received (exRx (exSegment 2000 0 2) 0),
       .received (exRx (exSegment 2000 1001 82) 2001)]
    ((txs tr).any (·.seg.isEcnSetup) && (peerSyns tr).any (·.isEcnSetup) &&
      !(txs tr).any (·.seg.isNonEcnSetup)) = true ∧
    ecnMayMark tr = false := by
  decide +kernel


end TcpProtoSpec
