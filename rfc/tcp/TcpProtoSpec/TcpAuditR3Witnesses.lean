import TcpProtoSpec.Endpoint
import TcpProtoSpec.Decide
import TcpProtoSpec.Lookup
import TcpProtoSpec.WireRoundTrip

/-!
# Round-3 TCP Audit Positive and Negative Witnesses

Self-contained positive (RFC-valid scenario satisfying the updated rule) and
negative (RFC-violating scenario proved `¬ SpecRule ...`) witnesses for all 15
Round-3 findings (`R3-C1`..`R3-C8` and `R3-M1`..`R3-M7`).
-/

namespace TcpProtoSpec.TcpAuditR3Witnesses

open TcpProtoSpec TcpProtoSpec.Decide

/-! ## Shared Fixtures and Helper Lemmas -/

def net : Network := exNet

def addr1 : AddressesRoutes.Address := .v4 0x0a000001#32
def addr2 : AddressesRoutes.Address := .v4 0x0a000003#32

def lp : UInt16 := 12345
def rp : UInt16 := 80

def agreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }
def agreedTs : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := true, pawsEnabled := true }

def rtoStd : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }

def rtoHigh : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 10000, floor := 1000, cap := none }

def ecfg : EndpointConfig where
  rto := rtoStd
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .elapsed 3000
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

def sMore (addr : AddressesRoutes.Address := addr1) : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none, localAddress := addr }

def rMore (addr : AddressesRoutes.Address := addr1) : RecvMore :=
  { localAddress := addr, ipOptions := [] }

def fFin : Nat := 1
def fSyn : Nat := 2
def fRst : Nat := 4
def fAck : Nat := 16
def fUrg : Nat := 32
def fEce : Nat := 64
def fCwr : Nat := 128

def fSynAck : Nat := fSyn + fAck
def fAckFin : Nat := fAck + fFin
def fAckUrg : Nat := fAck + fUrg
def fAckEce : Nat := fAck + fEce
def fAckCwr : Nat := fAck + fCwr
def fEcnSyn : Nat := fSyn + fEce + fCwr
def fEcnSynAck : Nat := fSyn + fAck + fEce

def mkWire (src dst : UInt16) (seq ack : UInt32) (flags : Nat) (window urgent : UInt16)
    (data : Bytes) : Bytes :=
  let raw := beBytes 2 src.toNat ++ beBytes 2 dst.toNat ++ beBytes 4 seq.toNat ++ beBytes 4 ack.toNat ++
    [80, UInt8.ofNat flags] ++ beBytes 2 window.toNat ++ [0, 0] ++ beBytes 2 urgent.toNat ++ data
  let c := computedChecksum net raw
  (raw.set 16 (UInt8.ofNat (c / 256))).set 17 (UInt8.ofNat (c % 256))

def mkSeg (src dst : UInt16) (seq ack : UInt32) (flags : Nat)
    (window : UInt16 := 65535) (urgent : UInt16 := 0)
    (opts : List TcpOption := []) (data : Bytes := []) : Segment :=
  { header :=
      { srcPort := src, dstPort := dst, seq := seq, ack := ack,
        dataOffset := 5, reserved := 0, flags := Flags.ofNat flags,
        window := window, checksum := 0, urgent := urgent },
    options := opts, data := data }

def mkTx (t : Nat) (seq ack : UInt32) (flags : Nat) (data : Bytes := [])
    (ect : Bool := false) (sndUp : Option UInt32 := none) (urgent : UInt16 := 0)
    (opts : List TcpOption := []) (window : UInt16 := 65535) : Tx :=
  { t := t, bytes := [],
    seg := mkSeg lp rp seq ack flags window urgent opts data,
    ect := ect,
    loc := { rcvWnd := window.toNat, ipOptionSize := 0,
             sndUp := sndUp, held := fun _ => false } }

def mkRx (t : Nat) (seq ack : UInt32) (flags : Nat) (rcvNxt : UInt32)
    (data : Bytes := []) (window : UInt16 := 65535) (urgent : UInt16 := 0)
    (opts : List TcpOption := []) (ce : Bool := false) (ceHonored : Bool := false)
    (action : RxAction := .process) (verdict : PawsVerdict := .accept)
    (inWindow : Bool := true) (tsVal : Option UInt32 := none)
    (queued : List UInt32 := []) (returnRoute : Option (List Nat) := none)
    (rttSampleTicks : Option UInt32 := none) : Rx :=
  { t := t, bytes := [],
    arrival :=
      { segment := mkSeg rp lp seq ack flags window urgent opts data,
        ce := ce, returnRoute := returnRoute },
    d :=
      { rcvNxt := rcvNxt, rcvWnd := 65535, inWindow := inWindow, tsVal := tsVal,
        invalidate := false, verdict := verdict, action := action,
        ceHonored := ceHonored, queued := queued, rttSampleTicks := rttSampleTicks } }

def mkIcmp (ipv6 : Bool) (typ code : Nat) (quotedSeq : Option UInt32) : IcmpError Unit :=
  { control :=
      { ipv6 := ipv6, source := [], destination := [], hopLimit := 64,
        fragmentHeader := false, header := [], specDest := none,
        bytes := [UInt8.ofNat typ, UInt8.ofNat code, 0, 0, 0, 0, 0, 0] },
    protocol := 6,
    originalHeader := [],
    quoted := match quotedSeq with
      | some sq => [0, 0, 0, 0] ++ beBytes 4 sq.toNat
      | none => [],
    message := () }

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

private theorem prefixesAux_append {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

private theorem mem_prefixes_last {α : Type} (l : List α) (e : α) :
    (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_append]

private theorem lt32_of_toNat {a b : UInt32} (h1 : a.toNat < b.toNat)
    (h2 : b.toNat - a.toNat < 2147483648) : lt32 a b = true := by
  unfold lt32 SerialArithmetic.classify
  have hvalid : SerialArithmetic.Valid SerialArithmetic.tcpBits a.toNat ∧
      SerialArithmetic.Valid SerialArithmetic.tcpBits b.toNat :=
    ⟨⟨by decide, a.toNat_lt⟩, ⟨by decide, b.toNat_lt⟩⟩
  have hne : a.toNat ≠ b.toNat := by omega
  have hhalf : SerialArithmetic.half SerialArithmetic.tcpBits = 2147483648 := rfl
  have hlt : (a.toNat < b.toNat ∧ b.toNat - a.toNat < SerialArithmetic.half SerialArithmetic.tcpBits) ∨
      (b.toNat < a.toNat ∧ SerialArithmetic.half SerialArithmetic.tcpBits < a.toNat - b.toNat) :=
    Or.inl ⟨h1, by rw [hhalf]; exact h2⟩
  simp only [hvalid, ite_true, hne, ite_false, hlt, and_self, decide_eq_true_eq]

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

/-! ## R3-C1: `connectionLive` / `UserCallsStateOk` / `RefusedOk` / `CloseCallOk` on TIME-WAIT Reopen -/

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

/-- **R3-C1 Positive:** A TIME-WAIT reopened trace (`carried = [.received syn]`, no `openCall`)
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

/-- **R3-C1 Negative:** On the same TIME-WAIT reopened trace, accepting `.user _ (.openActive ...)`
violates `UserCallsStateOk`. -/
theorem r3_c1_neg : ¬ UserCallsStateOk agreed r3c1NegTr true := by
  intro h
  have h1 := h (r3c1Carried, .user 2 (.openActive none false none)) (mem_prefixes_last _ _)
  revert h1
  decide +kernel

/-! ## R3-C2: `ReplyOk (.ack _)` × `SendUrgentOk` × `SendRules` -/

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

/-- **R3-C2 Positive:** With urgent data queued (`urgentEndOffset = some 4`, `ackedStreamOffset = 0`,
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

/-- **R3-C2 Negative:** Forging `loc.sndUp = none` (`URG = 0`) on that owed `.ack` reply while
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

/-! ## R3-C3: `reducedThisWindow` / `EcnResponseOk` / `CwndReducedOk` -/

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

/-- **R3-C3 Positive:** Back-to-back `ECE = 1` ACKs in the same window where ACK #1 halves `cwnd`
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

/-- **R3-C3 Negative (a):** Emitting a second fake `.wire (.cwndReduced _)` justified only by a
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

/-- **R3-C3 Negative (b):** Skipping `.wire (.cwndReduced _)` after `.timerExpired` at
`cwnd ≤ smss` with an intervening entry before new data violates `CwndReducedOk`. -/
theorem r3_c3_neg_skip_timer_cwr : ¬ CwndReducedOk agreed r3c3NegSkipTimerTr := by
  intro h
  obtain ⟨k, t', hk1, hk2, hkc⟩ :=
    h.2.1 5 1020 rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      7 r3c3D2 (sMore) (by omega) rfl rfl (by decide +kernel) (by decide +kernel)
  obtain rfl : k = 6 := by omega
  cases hkc

/-! ## R3-C4: Reaction Burst (`RttSamplesOk`, `RttPerRttOk`, `UrgentReportOk`, `CongestionStepOk`) & `IW = 1` -/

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

/-- **R3-C4 Positive:** A single ACK simultaneously triggers an `.rtt` sample, an `.urgent` report,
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

/-- **R3-C4 Negative:** Emitting a second `.congestion` increase in the same reaction burst after
a single ACK violates `CongestionStepOk`. -/
theorem r3_c4_neg :
    ¬ CongestionStepOk agreed (r3c4PosTr.take 10) (congestionNow (r3c4PosTr.take 10)) r3c4Cwnd3 := by
  have hpc : congestionNow (r3c4PosTr.take 10) = some r3c4Cwnd2 := rfl
  have hlt : lastTrigger (r3c4PosTr.take 10) = some (6, .received r3c4AckUrg rMore) := rfl
  unfold CongestionStepOk
  rw [hpc, hlt]
  dsimp only
  decide +kernel

/-! ## R3-C5: `DsackBlockOk` / `sackTrigger` -/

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

private theorem r3c5_dup_len : r3c5DupRx.seg.data.length = 500 := by
  simp only [r3c5DupRx, mkRx, mkSeg]
  unfold r3c5Payload
  exact List.length_replicate

private theorem r3c5_dup_trigger :
    sackTrigger agreed r3c5DupLog =
      some { firstSeq := 1000, len := 0, advancedAck := true,
             rawFirstSeq := 1000, rawLen := 500, taken := false,
             priorRcvNxt := 1500, alreadyAcked := false } := by
  unfold sackTrigger
  simp only [r3c5DupLog, withPrefix, withPrefixAux, List.filterMap_cons, List.filterMap_nil,
    Event.rx?, Option.map_some, List.getLast?_singleton, List.length_nil, List.drop_succ_cons,
    List.drop_zero, List.any_nil, r3c5_dup_len]
  rfl

private theorem r3c5_repeat_trigger :
    sackTrigger agreed r3c5RepeatLog =
      some { firstSeq := 1000, len := 0, advancedAck := true,
             rawFirstSeq := 1000, rawLen := 500, taken := false,
             priorRcvNxt := 1500, alreadyAcked := true } := by
  unfold sackTrigger
  simp only [r3c5RepeatLog, withPrefix, withPrefixAux, List.filterMap_cons, List.filterMap_nil,
    Event.rx?, Option.map_some, Option.map_none, List.getLast?_singleton, List.length_nil,
    List.drop_succ_cons, List.drop_zero, List.any_cons, List.any_nil, r3c5_dup_len]
  rfl

/-- **R3-C5 Positive:** A genuine below-ACK duplicate segment `[1000..1499]` when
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

/-- **R3-C5 Negative (a):** D-SACKing brand-new in-order data `[1500..1999]` when
`priorRcvNxt = 1500`, `ack = 2000` violates `DsackBlockOk`. -/
theorem r3_c5_neg_new_data :
    ¬ DsackBlockOk { held := fun _ => false, trigger := some r3c5NewTrigger,
                     priorHeld := fun _ => false } 2000 ⟨1500, 2000⟩ := by
  intro h
  rcases h with ⟨_, _, _, ⟨_, hle⟩ | ⟨hlt, _⟩⟩
  · have h0 := hle 1500 (by decide +kernel)
    revert h0; decide +kernel
  · revert hlt; decide +kernel

/-- **R3-C5 Negative (b):** Repeating a D-SACK block on a second ACK (`alreadyAcked = true`)
violates `DsackBlockOk`. -/
theorem r3_c5_neg_repeat :
    ¬ DsackBlockOk { held := fun _ => false, trigger := sackTrigger agreed r3c5RepeatLog,
                     priorHeld := fun _ => false } 1500 ⟨1000, 1500⟩ := by
  intro h
  unfold DsackBlockOk at h
  rw [r3c5_repeat_trigger] at h
  exact Bool.noConfusion h.1

/-! ## R3-C6: `LossRecoveryOk` / `lossEpisode` -/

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

/-- **R3-C6 Positive:** On the very first loss of a connection (`ep.2 = none`), RFC 5681 §3.2 /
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

/-- **R3-C6 Negative:** On a loss in two successive windows (`y = 1005 ∈ [1005, 1009)`), keeping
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

/-! ## R3-C7: `inRecovery` / `dupAcks` Reset on `.timerExpired` & DupACK Guard -/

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

/-- **R3-C7 Positive:** After entering fast recovery and hitting `.timerExpired`, `inRecovery`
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

/-- **R3-C7 Negative (a):** Jumping `cwnd` from `1 * smss` straight to `ssthresh = 10 * smss`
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

/-- **R3-C7 Negative (b):** Inflating `cwnd` on dupACK #4 when `inRecovery = false` violates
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

/-! ## R3-C8: `EceTimerOk` × `TimerManagedOk` -/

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

/-- **R3-C8 Positive:** With `cwnd = 1 * smss` and `ecnMayMark = true`, an `ECE = 1` ACK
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

/-- **R3-C8 Negative:** Sending new data before `.timerExpired` after an `ECE = 1` ACK at
`cwnd = 1 * smss` violates `EceTimerOk`. -/
theorem r3_c8_neg : ¬ EceTimerOk rtoStd agreed r3c8NegTr := by
  intro h
  obtain ⟨k, _, hk1, hk2, _⟩ :=
    h.1 5 r3c8EceAll rMore rfl rfl rfl (by decide +kernel) (by decide +kernel) r3c3CwndOne
      (by decide +kernel) (by decide +kernel) 6 r3c8D2Early (sMore)
      (by omega) rfl (by decide +kernel)
  omega

/-! ## R3-M1: `RecvOk` CE Handling on Dropped/Rejected and RST Segments -/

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

/-- **R3-M1 Positive:** An in-window segment with `CE = 1`, `data ≠ []`, and `ACK = 0`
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

/-- **R3-M1 Negative:** An `<RST>` segment with `CE = 1` and `ceHonored = true` violates `RecvOk`. -/
theorem r3_m1_neg : ¬ RecvOk net exWireConfig agreed r3m1Log r3m1RstCeRx := by
  intro h
  have hce := h.2.2.2.2.2.2.2.2.1 rfl
  revert hce
  decide +kernel

/-! ## R3-M2: `phase` After `CLOSE` in `SYN-RECEIVED` Sends `<FIN>` -/

def r3m2PassiveSyn : Rx := mkRx 1 5000 0 fSyn 0
def r3m2SynAck : Tx := mkTx 2 1000 5001 fSynAck
def r3m2Fin : Tx := mkTx 3 1001 5001 fAckFin
def r3m2FinWait1 : List Event := [.received r3m2PassiveSyn, .sent r3m2SynAck, .sent r3m2Fin]
def r3m2ExactRst : Rx := mkRx 4 5001 0 fRst 5001 (action := .reset)

/-- **R3-M2 Positive:** After passive SYN + SYN-ACK + our FIN (`ourFinSeq.isSome = true`,
`established = false`), `phase = .synchronized` (not `.synReceived`), so an exact `<RST>` has
`SyncedActionOk ... .reset`. -/
theorem r3_m2_pos :
    established agreed r3m2FinWait1 = false ∧
    (ourFinSeq r3m2FinWait1).isSome = true ∧
    phase agreed r3m2FinWait1 = .synchronized ∧
    SyncedActionOk exWireConfig agreed r3m2FinWait1 r3m2ExactRst .reset := by
  decide +kernel

/-- **R3-M2 Negative:** In that same `FIN-WAIT-1` state, `.toListen` violates `SyncedActionOk`. -/
theorem r3_m2_neg :
    ¬ SyncedActionOk exWireConfig agreed r3m2FinWait1 r3m2ExactRst .toListen := by
  decide +kernel

/-- The peer's <SEQ=RCV.NXT><ACK=ISS><FIN,ACK>, window 4000, in that FIN-WAIT-1. -/
def r3m2PeerFin : Rx := mkRx 4 5001 1000 fAckFin 5001 (window := 4000)

/-- **R3-M2 FIN in FIN-WAIT-1 before our SYN is acknowledged** (RFC 9293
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

#print axioms r3_m2_fin_taken

/-- The ACK field a <SYN,ACK> after `tr` must carry (`SendRules`: `RcvNxtOk`),
read from the receive state. -/
private theorem rcvNxtOk_of_next {tr : List Event} {n : UInt32}
    (h : (receiveState agreed tr).map (·.next) = some n) : RcvNxtOk agreed tr n := by
  unfold RcvNxtOk
  cases hs : receiveState agreed tr with
  | none => trivial
  | some q =>
    rw [hs] at h
    exact (Option.some.inj h).symm

private theorem not_rcvNxtOk_of_next {tr : List Event} {n m : UInt32}
    (h : (receiveState agreed tr).map (·.next) = some n) (hne : m ≠ n) :
    ¬ RcvNxtOk agreed tr m := by
  unfold RcvNxtOk
  cases hs : receiveState agreed tr with
  | none => rw [hs] at h; cases h
  | some q =>
    rw [hs] at h
    intro hm
    exact hne (hm.trans (Option.some.inj h))

/-- **R3-M2 <SYN,ACK> ACK field** (RFC 9293 §3.10.7.2:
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

#print axioms r3_m2_synack_ack

/-! ## R3-M3: `lastTsVal` Monotonic `TS.Recent` -/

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

/-- **R3-M3 Positive:** After an in-sequence segment (`TSval = 90`), an out-of-order segment
(`TSval = 100`), and a reordered segment (`TSval = 95`), `lastTsVal` equals `TS.Recent = some 90`. -/
theorem r3_m3_pos : lastTsVal agreedTs r3m3PosLog = some 90 := by
  decide +kernel

/-- **R3-M3 Negative:** An `<RST>` with `TSval = 999`, an out-of-window segment with `TSval = 999`,
or a PAWS-rejected segment does not overwrite `lastTsVal` (`lastTsVal ≠ some 999` / stays `some 90`). -/
theorem r3_m3_neg :
    lastTsVal agreedTs (r3m3PosLog ++ [.received r3m3RstHigh]) ≠ some 999 ∧
    lastTsVal agreedTs (r3m3PosLog ++ [.received r3m3OofHigh]) ≠ some 999 ∧
    lastTsVal agreedTs (r3m3PosLog ++ [.received r3m3PawsRej]) = some 90 := by
  decide +kernel

/-! ## R3-M4: `IcmpError.seqInFlight`, `IcmpOk`, `IcmpRecommendedOk` -/

def r3m4SoftOof : IcmpError Unit := mkIcmp false 3 1 (some 9999)
def r3m4FragNeeded : IcmpError Unit :=
  { mkIcmp false 3 4 (some 1000) with
    originalHeader := [0x45, 0, 0, 40, 0, 0, 0x40, 0, 64, 6, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2] }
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

/-- **R3-M4 Positive (a):** Discarding an out-of-flight soft ICMP error (no report) satisfies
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

/-- **R3-M4 Positive (b):** Not aborting on IPv4 ICMP Type 3 Code 4 (Fragmentation Needed) when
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

/-- **R3-M4 Negative:** In `LISTEN` (`st.iss = none`), `IcmpError.seqInFlight = false`, and
aborting on a spoofed hard ICMP error in `LISTEN` violates `AbortCloseOk`. -/
theorem r3_m4_neg :
    r3m4HardSpoof.seqInFlight agreed (proj r3m4ListenTr) = false ∧
    ¬ AbortCloseOk net agreed r3m4NegAbortTr := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  rcases h 2 6 rfl with
    ⟨j, hj, _, hjt⟩ | ⟨j, hj, _, _, _, hjt, _⟩ | ⟨j, hj, _, e, hjt, _, hinf⟩ |
    ⟨j, hj, _, hjt, _⟩ | ⟨j, hj, _, hjt⟩ | ⟨j, hres, _, _, hjt, _⟩
  rotate_left 5
  · have hj := lt_of_inResponse hres
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases hjt
  all_goals (rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> try cases hjt)
  exact absurd hinf (by decide +kernel)

/-! ## R3-M5: `RetransmitTimingOk` / `lastSend` RTO Collapse & Growth -/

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

/-- **R3-M5 Positive:** After `RTO` collapses from `10000` to `1000` via an `.rtt` sample on an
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

/-- **R3-M5 Negative:** After `RTO` grows from `1000` to `6000` via an `.rtt` sample,
retransmitting `1003` prematurely at `t = 1000` violates `RetransmitTimingOk`. (No timer
expires here: an expiry with `1003` outstanding would allow its go-back-N resend, and
`TimerManagedOk` is what keeps such an expiry at least one RTO after the restart.) -/
theorem r3_m5_neg :
    lastSend rtoStd agreed (r3m5NegTr.take 7) 1003 = some (0, 6000) ∧
    ¬ RetransmitTimingOk rtoStd agreed r3m5NegTr := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := h (r3m5NegTr.take 7, .sent r3m5RetxEarly (sMore)) (mem_prefixes_last _ _)
  rcases h1 (by decide +kernel) 1003 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, tj, nj, hj, _⟩ | ⟨hsa, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (r3m5NegTr.take 7) 1003 = some (0, 6000) := by decide +kernel
    rw [hls'] at hls
    cases hls
    revert hle
    decide +kernel
  · exact absurd hj (getElem?_ne_pathMtuReduced (by decide +kernel) _ _ _)
  · exact absurd hsa (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-! ## R3-M6: `OpenOk` Local Address Binding & `returnRoutes` Filtering -/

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

/-- **R3-M6 Positive:** `openActive (some addr1)` with all segments using `addr1` satisfies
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

/-- **R3-M6 Negative:** `openActive (some addr1)` followed by a sent segment with
`m.localAddress = addr2 ≠ addr1` violates `OpenOk`. -/
theorem r3_m6_neg : ¬ OpenOk net r3m6NegTr := by
  intro h
  have h1 := (h.1 0 0 (.openActive (some addr1) false none) rfl).1 addr1 (Or.inl ⟨false, none, rfl⟩)
  have h2 := h1.2.1 openSyn (sMore addr2) (by simp [r3m6NegTr])
  revert h2
  decide +kernel

/-! ## R3-M7: `DeliveryReportOk` & `R1Ok` -/

def r3m7PosKeepAliveTr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .timerExpired 7200000,
   .wire (.closed 7200000 .timeout)]

/-- **R3-M7 Positive (a):** A keep-alive timeout close (no outstanding data) with zero
`.excessiveRetransmission` reports satisfies `DeliveryReportOk`. -/
theorem r3_m7_pos_keepalive :
    earliestOutstanding agreed (proj (r3m7PosKeepAliveTr.take 4)) = none ∧
    DeliveryReportOk ecfg agreed r3m7PosKeepAliveTr := by
  refine ⟨by decide +kernel, ?_⟩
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

/-- **R3-M7 Positive (b):** Answered zero-window probes do not accumulate toward `R1`
(`effectiveTransmissions = (0, none)`, `reached = false`, `probesAnswered = true`) and satisfy
`R1Ok` without `.negativeAdvice` or `.excessiveRetransmission`. -/
theorem r3_m7_pos_zwp :
    (transmissions agreed (r3m7PosZwpTr.take 10) 1001).1 = 3 ∧
    reached agreed (r3m7PosZwpTr.take 10) 1001 15040
      (thresholds ecfg agreed (r3m7PosZwpTr.take 10) 1001).1 = false ∧
    probesAnswered agreed (proj (r3m7PosZwpTr.take 10)) = true ∧
    R1Ok ecfg agreed r3m7PosZwpTr := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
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

/-- **R3-M7 Negative:** An R2 timeout close (with `.timerExpired`, `earliestOutstanding = some 1000`,
`R2` reached at expiry, `reportsOn = true`) and zero `.excessiveRetransmission` reports violates
`DeliveryReportOk`. -/
theorem r3_m7_neg : ¬ DeliveryReportOk ecfg agreed r3m7NegTr := by
  intro h
  obtain ⟨k, _, hk, hrep⟩ :=
    h 2 200000 rfl 1 200000 (by decide +kernel) rfl 1000 (by decide +kernel) (.elapsed 180000)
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
    (h 3 5 stalledSend2 sMore stalledRetxLate sMore 1002 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 w o hk => by
        rcases (show k = 4 by omega) with rfl
        cases hk)).1
  rcases (show k = 4 by omega) with rfl
  cases hneg

/-! ## 2G R2: `rtoStep` ECN-Pacing No-Backoff Witnesses (RFC 6298 §5.5 / RFC 3168 §6.1.2) -/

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

/-- **2G R2 Positive:** When nothing is outstanding (`earliestOutstanding = none`),
an RFC 3168 §6.1.2 pacing `.timerExpired` leaves RTO and `backoffs` unchanged. -/
theorem r2_rto_step_ecn_pacing_pos :
    earliestOutstanding agreed (proj (r2PacingPosTr.take 3)) = none ∧
    (rtoAfter rtoStd agreed r2PacingPosTr).rto = 1000 ∧
    (rtoAfter rtoStd agreed r2PacingPosTr).backoffs = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **2G R2 Negative (contrast):** When data is outstanding (`earliestOutstanding = some 1001`),
`.timerExpired` still backs off RTO (`1000 → 2000`) and increments `backoffs` (`0 → 1`). -/
theorem r2_rto_step_outstanding_neg :
    earliestOutstanding agreed (proj (r2OutstandingTr.take 4)) = some 1001 ∧
    (rtoAfter rtoStd agreed r2OutstandingTr).rto = 2000 ∧
    (rtoAfter rtoStd agreed r2OutstandingTr).backoffs = 1 ∧
    (rtoAfter rtoStd agreed r2OutstandingTr).rto ≠ 1000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 2G M3: `R1Ok` Split Witnesses (RFC 9293 §3.8.3 (b)/(e)) -/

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

/-- **2G M3 Positive:** Two consecutive retransmissions past R1 in the same stall,
each preceded by fresh `.negativeAdvice` and sharing a single `.report _ .excessiveRetransmission`
from the start of the stall (once R1 is reached), satisfy the split `R1Ok`. -/
theorem m3_r1_split_pos : R1Ok ecfgM3 agreed m3PosTr := by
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

/-- **2G M3 Negative (a):** Omitting the second `.negativeAdvice` before `m3Retx2`
violates `R1Ok` (RFC 9293 §3.8.3 (b) still requires per-retransmission advice). -/
theorem m3_r1_split_neg_no_second_advice : ¬ R1Ok ecfgM3 agreed m3NegNoAdviceTr := by
  intro h
  obtain ⟨k, t, hki, hkj, hneg⟩ :=
    (h 6 7 m3Retx1 sMore m3Retx2 sMore 1001 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 => by omega)).1
  omega

/-- **2G M3 Negative (b):** Omitting `.report _ .excessiveRetransmission` entirely,
although the expiry that reached R1 found `reportsOn = true`, violates `R1Ok`. -/
theorem m3_r1_split_neg_no_report : ¬ R1Ok ecfgM3 agreed m3NegNoReportTr := by
  intro h
  obtain ⟨k, t, hstall, _, hrep⟩ :=
    (h 3 6 m3Data sMore m3Retx1 sMore 1001 (by omega) rfl rfl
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

/-- **2G M3 Negative (c):** Emitting `.report _ .excessiveRetransmission` before R1
is reached (`t = 500`, only 400 ms after `t = 100` vs `R1 = 3000 ms`) and none after
violates `R1Ok` (RFC 9293 §3.8.3 (e): "when R1 is reached and before R2"). -/
theorem m3_r1_split_neg_report_before_r1 : ¬ R1Ok ecfgM3 agreed m3NegReportBeforeR1Tr := by
  intro h
  obtain ⟨k, t, hstall, hreachk, hrep⟩ :=
    (h 3 7 m3Data sMore m3Retx1 sMore 1001 (by omega) rfl rfl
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

/-! ## 2G Item 29: `LossRecoveryOk` Clause 2 `max (e.segments / 2) 1` floor -/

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

/-- **2G Item 29 Positive:** With `e.segments = 1`, retransmitting 1 segment during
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

/-- **2G Item 29 Negative (a):** With `e.segments = 1`, sending 2 segments in one RTT
during recovery violates `LossRecoveryOk` Clause 2 (`2 > max (1 / 2) 1 = 1`). -/
theorem item29_loss_recovery_floor_neg_seg1 : ¬ LossRecoveryOk agreed i29Neg1Tr := by
  intro h
  have round := h.2.1
  revert round
  unfold RecoveryRoundOk
  decide +kernel

/-- **2G Item 29 Negative (b):** With `e.segments = 4`, sending 3 segments in one RTT
during recovery violates `LossRecoveryOk` Clause 2 (`3 > max (4 / 2) 1 = 2`). -/
theorem item29_loss_recovery_floor_neg_seg4 : ¬ LossRecoveryOk agreed i29Neg4Tr := by
  intro h
  have round := h.2.1
  revert round
  unfold RecoveryRoundOk
  decide +kernel

/-! ## Consecutive loss recovery budgets -/

private def recoveryCwnd : CongestionVars := { cwnd := 1460, ssthresh := 2920, smss := 1460 }
private def laterRetransmission : Tx := { i29Retx1 with t := 32 }
private def finalRecoveryAck : Rx := mkRx 40 5001 1005 fAck 5001

private def twoRecoveryEpisodes : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
   .congestion 11 r3c6CwndInit, .sent i29S1 sMore,
   .lossDetected 20 1001, .congestion 20 r3c6CwndRed, .sent i29Retx1 sMore,
   .timerExpired 30, .congestion 30 r3c6CwndRed,
   .lossDetected 31 1001, .congestion 31 recoveryCwnd, .sent laterRetransmission sMore,
   .received finalRecoveryAck rMore, .congestion 40 recoveryCwnd, .user 41 .status]

private theorem sentRecoveryIndices {i : Nat} {s : Tx} {n : SendMore}
    (h : twoRecoveryEpisodes[i]? = some (.sent s n)) :
    i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 7 ∨ i = 12 := by
  have hBound : i < 16 := (List.getElem?_eq_some_iff.1 h).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [twoRecoveryEpisodes]

private theorem receivedRecoveryIndices {i : Nat} {x : Rx} {m : RecvMore}
    (h : twoRecoveryEpisodes[i]? = some (.received x m)) : i = 1 ∨ i = 13 := by
  have hBound : i < 16 := (List.getElem?_eq_some_iff.1 h).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [twoRecoveryEpisodes]

private theorem lossRecoveryIndices {i t : Nat} {y : UInt32}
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
private theorem consecutive_recovery_budget_arithmetic : LossRecoveryOk agreed twoRecoveryEpisodes := by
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

private def overBudgetRecovery : List (Entry Unit) :=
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

/-! ## 2H Audit Spec Witnesses (S1, WALL #2, F1, F3, F5, F7, C4, C6) -/

/-! ### 2H S1: `receivePositions` trims `SYN,ACK` text to our SYN's unscaled window -/

def h2s1SynWnd4 : Tx := mkTx 1 1000 0 fSyn (window := 4)
def h2s1SynWnd0 : Tx := mkTx 1 1000 0 fSyn (window := 0)
def h2s1SynAck6 : Rx := mkRx 10 5000 1001 fSynAck 0 (data := [65, 66, 67, 68, 69, 70])

/-- **2H S1 Positive & Negative:** When our SYN advertised window 4, `receivePositions`
keeps the first 4 bytes `[5001, 5002, 5003, 5004]` and trims bytes 5–6 (`5005, 5006`);
when our SYN advertised window 0, `receivePositions` keeps `[]`. -/
theorem h2_s1_receivePositions_syn_ack_trim :
    receivePositions agreed [.sent h2s1SynWnd4] h2s1SynAck6 = [5001, 5002, 5003, 5004] ∧
    (5005 : UInt32) ∉ receivePositions agreed [.sent h2s1SynWnd4] h2s1SynAck6 ∧
    receivePositions agreed [.sent h2s1SynWnd0] h2s1SynAck6 = [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 2H WALL #2: Structural `IsnKeyedOk` vs cryptographic assumption `IsnPrfOk` -/

def h2LinearCfgOf (s : Nat) : LocalConfig :=
  { exWireConfig with isnOffset := fun _ lp _ => (s + lp.toNat) % 2 ^ 32 }

/-- **2H WALL #2 Positive:** `exWireCfgOf` satisfies both structural `IsnKeyedOk`
and the named cryptographic PRF assumption `IsnPrfOk`. -/
theorem h2_wall2_isn_pos : IsnKeyedOk exWireCfgOf ∧ IsnPrfOk exWireCfgOf :=
  ⟨exWireKeyed, exWirePrf⟩

/-- **2H WALL #2 Negative:** An offset `F(s, net, lp, rp) = (s + lp) mod 2^32`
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

/-! ### 2H F1: `RttPerRttOk` Karn exemption without Timestamps -/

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

/-- **2H F1 Positive:** Without Timestamps, a cumulative ACK covering a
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

/-- **2H F1 Negative (a):** Without Timestamps and with NO retransmission/loss,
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

/-- **2H F1 Negative (b):** WITH Timestamps (`agreedTs`), Karn's exemption does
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

/-- **2H F1 Positive (echo of no sent TSval):** the ACK at `t = 1030` echoes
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

/-- **2H F1 Positive (echo 2^31 ms old):** the ACK echoes `1020`, the TSval of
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

/-! ### 2H F3: `RttSamplesOk` Timestamps disjunct: RFC 7323 §4.1 `TSclock - TSecr` -/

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

/-- **2H F3 Positive (echo of a TSval we sent):** in a 1-lost-ACK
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

/-- **2H F3 Positive (an echo we never sent):** this end sent the TSvals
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

/-- **2H F3 Negative (age at or above 2^31):** an advancing ACK echoing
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

/-! ### 2H F3b: the <SYN,ACK>'s timestamp sample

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

/-- **2H F3b Positive (retransmitted SYN, echoed):** Timestamps are not yet in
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

/-- **2H F3b Positive (echo 2^31 ms old):** the <SYN,ACK> agrees Timestamps,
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

/-! ### 2H F5: `LossRecoveryOk` Clauses 4 & 5 end at a post-repair `cwnd` reduction -/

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

/-- **2H F5 Positive:** After a repairing ACK (`i = 8`), an idle restart at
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

/-- **2H F5 Negative:** After a repairing ACK with no intervening loss, timeout,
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

/-! ### 2H F7: `RetransmitTimingOk` episode exemption requires loss evidence -/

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

/-- **2H F7 Positive:** Retransmitting `SND.UNA` (`1001`) during a loss episode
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

/-- **2H F7 Negative:** Retransmitting a non-`SND.UNA` hole (`seq = 1005` while
`SND.UNA = 1001`) during a loss episode with NO `sackIsLost` evidence and before
1 RTO FAILS `RetransmitTimingOk`. -/
theorem h2_f7_retrans_unbacked_hole_neg : ¬ RetransmitTimingOk rtoStd agreed f7NegUnbackedHoleTr := by
  intro h
  have hmem : (f7NegUnbackedHoleTr.take 6, Entry.sent f7BogusHoleRetx sMore) ∈
      prefixes f7NegUnbackedHoleTr := by
    have heq : f7NegUnbackedHoleTr = f7NegUnbackedHoleTr.take 6 ++ [.sent f7BogusHoleRetx sMore] := rfl
    rw [heq]; exact mem_prefixes_last _ _
  have hcl := h _ hmem (by decide +kernel) 1005 (by decide +kernel)
  rcases hcl with ⟨_, ⟨_, hev⟩ | ⟨hpart, _⟩⟩ | ⟨t0, r0, hls, htime, _⟩ | ⟨j, tj, nj, hj, _⟩ | ⟨hsa, _⟩ |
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
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-! ### 2H C4: Active close starts at `CLOSE` call (even while FIN is queued) -/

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

/-- **2H C4 Positive & Negative:** Calling `CLOSE` before peer's FIN arrives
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

/-! ### 2H C6: `RECEIVE` in `CLOSE-WAIT` after `CLOSE` while FIN is queued -/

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

/-- **2H C6 + U4 Option A Positive & Negative (RFC 9293 §3.6, §3.10.3):**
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
      ⟨by decide +kernel, Or.inr (by decide +kernel)⟩⟩
  · unfold UserCallsStateOk
    simp only [c6PosLastAckUnreadTr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨by decide +kernel, trivial, trivial, trivial, trivial, by decide +kernel, trivial,
      ⟨by decide +kernel, Or.inr (by decide +kernel)⟩⟩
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
    rcases hcl.2 with hnone | hlt
    · revert hnone; decide +kernel
    · revert hlt; decide +kernel

/-! ## Axiom Verification -/

#print axioms h2_s1_receivePositions_syn_ack_trim
#print axioms h2_wall2_isn_pos
#print axioms h2_wall2_linear_passes_keyed_fails_prf
#print axioms h2_f1_rtt_per_rtt_karn_pos
#print axioms h2_f1_rtt_per_rtt_no_retx_neg
#print axioms f1_partial_ack_no_sampling
#print axioms f1_partial_ack_owes_none
#print axioms f1_whole_ack_owes_one
#print axioms h2_f1_rtt_per_rtt_ts_neg
#print axioms f1_ts_echo_recent
#print axioms h2_f1_ts_echo_unsent_exempt
#print axioms h2_f1_ts_echo_old_exempt
#print axioms h2_f3_rtt_samples_pure_ack_ts_pos
#print axioms h2_f3_rtt_samples_unsent_echo_pos
#print axioms h2_f3_rtt_samples_old_echo_neg
#print axioms h2_f5_post_repair_idle_restart_pos
#print axioms h2_f5_post_repair_big_jump_neg
#print axioms h2_f7_retrans_backed_una_pos
#print axioms h2_f7_retrans_unbacked_hole_neg
#print axioms h2_c4_active_vs_passive_close
#print axioms h2_c6_close_wait_receive_after_close
#print axioms item29_loss_recovery_floor_pos
#print axioms item29_loss_recovery_floor_neg_seg1
#print axioms item29_loss_recovery_floor_neg_seg4
#print axioms r2_rto_step_ecn_pacing_pos
#print axioms r2_rto_step_outstanding_neg
#print axioms m3_r1_split_pos
#print axioms m3_r1_split_neg_no_second_advice
#print axioms m3_r1_split_neg_no_report
#print axioms m3_r1_split_neg_report_before_r1
#print axioms stalled_since_partial_ack_pos
#print axioms stalled_since_partial_ack_neg

#print axioms r3_c1_pos
#print axioms r3_c1_neg
#print axioms r3_c2_pos
#print axioms r3_c2_neg
#print axioms r3_c3_pos
#print axioms r3_c3_neg_fake_cwr
#print axioms r3_c3_neg_skip_timer_cwr
#print axioms r3_c4_pos
#print axioms r3_c4_neg
#print axioms r3_c5_pos
#print axioms r3_c5_neg_new_data
#print axioms r3_c5_neg_repeat
#print axioms r3_c6_pos
#print axioms r3_c6_neg
#print axioms r3_c7_pos
#print axioms r3_c7_neg_jump
#print axioms r3_c7_neg_dup4
#print axioms r3_c8_pos
#print axioms r3_c8_neg
#print axioms r3_m1_pos
#print axioms r3_m1_neg
#print axioms r3_m2_pos
#print axioms r3_m2_neg
#print axioms r3_m3_pos
#print axioms r3_m3_neg
#print axioms r3_m4_pos_soft_oof
#print axioms r3_m4_pos_frag_needed
#print axioms r3_m4_neg
#print axioms r3_m5_pos
#print axioms r3_m5_neg
#print axioms r3_m6_pos
#print axioms r3_m6_neg
#print axioms r3_m7_pos_keepalive
#print axioms r3_m7_pos_zwp
#print axioms r3_m7_neg

/-! ### 2H I4: `IcmpRecommendedOk` synchronized-state hard errors are reported, not aborted -/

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

/-- **2H I4 Positive:** In ESTABLISHED (synchronized state), an in-flight ICMP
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

/-- **2H I4 Negative:** In ESTABLISHED (synchronized state), aborting on an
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

#print axioms h2_i4_estab_hard_report_pos
#print axioms h2_i4_estab_hard_abort_neg

/-! ### 2H U3: `thresholds` enforces `R2 > R1` (RFC 9293 §3.8.3 (c)/(e)) -/

def u3LowR2Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),
   .received peerSynAck (rMore),
   .sent synAckAck (sMore),
   .user 10 (.setR2 (some (.elapsed 2000))),
   .sent i29S1 (sMore)]

/-- **2H U3 Positive:** When `setR2 (some (.elapsed 2000))` is below `r1 = 3000`,
`thresholds` keeps effective `R2 = 3001 > R1 = 3000` so at `t = 3012` R1 is reached
while R2 is not yet reached (allowing the excessive-retransmission report before R2). -/
theorem h2_u3_r2_clamped_above_r1_pos :
    thresholds ecfgElapsedR1R2 agreed u3LowR2Tr 1001 = (.elapsed 3000, some (.elapsed 3001)) ∧
    reached agreed u3LowR2Tr 1001 3012 (thresholds ecfgElapsedR1R2 agreed u3LowR2Tr 1001).1 = true ∧
    reached agreed u3LowR2Tr 1001 3012 (.elapsed 3001) = false := by
  decide +kernel

/-- **2H U3 Negative:** Closing for R2 at `t = 2012` (when the requested `setR2 2000`
elapsed, before effective `R2 = 3001`) has `reached ... r2 = false` and fails `TimeoutCloseOk`. -/
theorem h2_u3_r2_below_r1_early_close_neg :
    reached agreed u3LowR2Tr 1001 2012
      ((thresholds ecfgElapsedR1R2 agreed u3LowR2Tr 1001).2.getD (.elapsed 0)) = false := by
  decide +kernel

/-! ### 2H R2: `ActionOk` zero-window allowance accepts valid ACK at `RCV.NXT + 1` -/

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

/-- **2H R2 Positive:** At `RCV.WND = 0`, processing a non-SYN ACK at `SEG.SEQ = RCV.NXT + 1`
satisfies `ActionOk` (RFC 9293 §3.10.7.4 special allowance). -/
theorem h2_r2_zw_ack_next_plus_1_pos :
    ActionOk exWireConfig agreed r2EstabPrefix r2ZwAckNextPlus1 := by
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

/-- **2H R2 Negative:** At `RCV.WND = 0`, processing an ACK at `SEG.SEQ = RCV.NXT + 2`
FAILS `ActionOk`. -/
theorem h2_r2_zw_ack_next_plus_2_neg :
    ¬ ActionOk exWireConfig agreed r2EstabPrefix r2ZwAckNextPlus2 := by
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

/-! ### 2H R3: `CeInWindowOk` ignores CE on out-of-window / PAWS-rejected segments -/

def r3OowIgnored : Rx :=
  { mkRx 25 99999 1001 fAck 5001 with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := false, tsVal := none,
           invalidate := false, verdict := .accept, action := .replyAck, ceHonored := false } }

def r3OowHonored : Rx :=
  { r3OowIgnored with d := { r3OowIgnored.d with ceHonored := true } }

/-- **2H R3 Positive:** Ignoring CE (`ceHonored = false`) on an out-of-window segment
satisfies `CeInWindowOk` (RFC 3168 §6.1.5). -/
theorem h2_r3_ce_oow_ignored_pos : CeInWindowOk agreed r2EstabPrefix r3OowIgnored := by
  intro _ _; rfl

/-- **2H R3 Negative:** Honoring CE (`ceHonored = true`) on an out-of-window segment
FAILS `CeInWindowOk`. -/
theorem h2_r3_ce_oow_honored_neg : ¬ CeInWindowOk agreed r2EstabPrefix r3OowHonored := by
  intro h
  have := h (by decide +kernel) (Or.inl rfl)
  cases this

/-! ### 2H R4: `WindowKeptOk` allows `< 2^rcvShift` scaling retraction (RFC 7323 §2.4) -/

def agreedShift2 : Agreed := { agreed with rcvShift := 2 }
def r4Syn : Tx := mkTx 1 1000 0 fSyn (opts := [.windowScale 2])
def r4SynAck : Rx := mkRx 2 5000 1001 fSynAck 0 (opts := [.windowScale 2])
def r4SynAckAck : Tx := mkTx 3 1001 5001 fAck (window := 1000)
def r4Ack2Retract3 : Tx := mkTx 21 1001 5002 fAck (window := 999)
def r4Ack2Retract4 : Tx := mkTx 21 1001 5001 fAck (window := 999)

def r4Prefix : List Event :=
  [.sent r4Syn, .received r4SynAck, .sent r4SynAckAck]

/-- **2H R4 Positive:** With `rcvShift = 2`, a 3-octet (`2^2 - 1`) right-edge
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

/-- **2H R4 Negative:** With `rcvShift = 2`, a 4-octet (`2^2`) right-edge
retraction FAILS `WindowKeptOk`. -/
theorem h2_r4_scaled_retract_4_neg : ¬ WindowKeptOk agreedShift2 r4Prefix r4Ack2Retract4 := by
  intro h
  have hle := h rfl rfl (5001, 4000) (by decide +kernel) (5001, 4000) (by decide +kernel) rfl
  revert hle; decide +kernel

/-! ### 2H R6: `RetainOutOfOrderOk` bounded run-table exemption (RFC 2018 §8) -/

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

/-- **2H R6 Positive:** With `maxOooRuns = some 1`, evicting the older run when a
2nd disjoint run arrives (`oooRunCount = 2 > 1`) satisfies `RetainOutOfOrderOk`. -/
theorem h2_r6_bounded_run_table_evict_pos :
    RetainOutOfOrderOk cfgRuns1 agreed r6Pre2 r6Seg2Evict := by
  intro _
  dsimp [receiveArrival, receiveState, r6Pre2, r6Pre1, r6Seg1, r6Seg2Evict, cfgRuns1]
  intro _ hcap
  exfalso; revert hcap; decide +kernel

/-- **2H R6 Negative:** With `maxOooRuns = some 1`, dropping the 1st out-of-order
run (`oooRunCount = 1 ≤ 1`) FAILS `RetainOutOfOrderOk`. -/
theorem h2_r6_bounded_run_table_drop_within_cap_neg :
    ¬ RetainOutOfOrderOk cfgRuns1 agreed r6Pre1 r6Seg1Drop := by
  intro h
  have hmem := h rfl (by decide +kernel) (by decide +kernel) 5005 (by decide +kernel)
  cases hmem

/-! ## 2H Audit Round 2 — Options/RST/5961 (O1, O2, O5, O7), Codex Spec Leads (A, B), Timers (T1, T2) -/

/-! ### 2H O1: `rxEffect` does not update `TS.Recent` on rejected/dropped segments -/

def o1Agreed : Agreed := { agreed with tsOk := true }
def o1Syn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 10 0])
def o1PeerSynAck : Rx :=
  { mkRx 2 5000 1001 (fSyn ||| fAck) 5000 (opts := [.timestamps 100 10]) with
    d := { rcvNxt := 5000, rcvWnd := 65535, inWindow := true, tsVal := some 100,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }
def o1Ack : Tx := mkTx 3 1001 5001 fAck (opts := [.timestamps 12 100])
def o1Pre : List Event := [.sent o1Syn, .received o1PeerSynAck, .sent o1Ack]
def o1BadAckRx : Rx :=
  { mkRx 20 5001 999999 fAck 5001 (opts := [.timestamps 9000 12]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := some 9000,
           invalidate := false, verdict := .accept, action := .replyAck, ceHonored := false } }
def o1ChalSynRx : Rx :=
  { mkRx 20 5001 1001 (fSyn ||| fAck) 5001 (opts := [.timestamps 9000 12]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := some 9000,
           invalidate := false, verdict := .accept, action := .replyAck, ceHonored := false } }
def o1GoodAckRx : Rx :=
  { mkRx 20 5001 1001 fAck 5001 (opts := [.timestamps 9000 12]) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := some 9000,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- **2H O1 Positive:** An RFC 5961 dropped bad-ACK (`action = .replyAck`) or
challenged SYN (`action = .replyAck`) leaves `TS.Recent` unchanged (`100`),
while a processed ACK (`action = .process`) records `9000`. -/
theorem h2_o1_rejected_seg_no_ts_update_pos :
    (tsState o1Agreed (o1Pre ++ [.received o1BadAckRx])).map (·.st.tsRecent) = some 100 ∧
    (tsState o1Agreed (o1Pre ++ [.received o1ChalSynRx])).map (·.st.tsRecent) = some 100 ∧
    (tsState o1Agreed (o1Pre ++ [.received o1GoodAckRx])).map (·.st.tsRecent) = some 9000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **2H O1 Negative:** A dropped bad-ACK CANNOT advance `TS.Recent` to `9000`. -/
theorem h2_o1_bad_ack_advances_ts_neg :
    (tsState o1Agreed (o1Pre ++ [.received o1BadAckRx])).map (·.st.tsRecent) ≠ some 9000 := by
  decide +kernel

/-! ### 2H O2: `isDuplicateAck` & `KeepAliveOk` ignore unprocessed segments -/

def o2Data : Tx := mkTx 12 1001 5001 fAck (data := [1, 2])
def o2Ack1 : Rx := mkRx 15 5001 1001 fAck 5001
def o2ForgedOow : Rx :=
  { mkRx 16 99999 1001 fAck 5001 (window := 1234) with
    d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := false, tsVal := none,
           invalidate := false, verdict := .outsideWindow, action := .replyAck, ceHonored := false } }
def o2Pre : List Event :=
  [.sent openSyn, .received peerSynAck, .sent synAckAck, .sent o2Data,
   .received o2Ack1, .received o2ForgedOow]

/-- **2H O2 Positive:** An out-of-window forged ACK with a different window
(`action = .replyAck`) does not break `isDuplicateAck` on the next genuine
duplicate ACK, and does not reset `keepAlivesUnanswered`. -/
theorem h2_o2_unprocessed_ignored_pos :
    isDuplicateAck agreed o2Pre o2Ack1 = true ∧
    keepAlivesUnanswered agreed ([.sent openSyn, .received peerSynAck, .sent synAckAck,
      .sent (mkTx 100 1000 5001 fAck), .received o2ForgedOow]) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **2H O2 Negative:** A subsequent ACK matching only the forged out-of-window
segment's window (`1234`) is NOT a duplicate ACK. -/
theorem h2_o2_forged_window_not_dupack_neg :
    isDuplicateAck agreed o2Pre (mkRx 17 5001 1001 fAck 5001 (window := 1234)) = false := by
  decide +kernel

/-! ### 2H O5: `LocalConfig.tsOffset` / `tsValue` per-connection TSval offset -/

def o5Cfg : LocalConfig :=
  { exWireConfig with tsOffset := fun _ lp _ => lp.toNat * 1000 }
def o5Tx : Tx :=
  mkTx 50 1000 0 fSyn (opts := [.timestamps 12345050 0])
def o5TxZero : Tx :=
  mkTx 50 1000 0 fSyn (opts := [.timestamps 50 0])

/-- **2H O5 Positive:** `LocalConfig.tsValue` adds the per-connection `tsOffset`
to the host clock (`12345 * 1000 + 50 = 12345050`). -/
theorem h2_o5_per_conn_ts_offset_pos :
    o5Cfg.tsValue exNet lp rp 50 = 12345050 ∧
    o5Cfg.tsValue exNet lp rp 50 ≠ o5Cfg.tsValue exNet (lp + 1) rp 50 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **2H O5 Negative:** With non-zero `tsOffset`, sending raw host clock `50`
FAILS `SendRules`. -/
theorem h2_o5_raw_clock_fails_neg :
    ¬ SendRules exNet o5Cfg agreed [] o5TxZero := by
  intro h
  have hts := h.2.2.2.2.2.2.2.2.2.2.2.2.1 (50, 0) (by decide +kernel)
  rcases hts.1 with h1 | ⟨hrst, _⟩
  · revert h1; decide +kernel
  · revert hrst; decide +kernel

/-! ### 2H O7: `OptionsTolerated` accepts non-zero EOL padding & skips wrong-length options -/

/-- **2H O7 Positive:** `[MSS(2), wrong len 3, 0xaa, EOL(0), 0xff]` is accepted by
`OptionsTolerated` as `[]`. -/
theorem h2_o7_tolerant_options_pos :
    OptionsTolerated [2, 3, 0xaa, 0, 0xff] [] :=
  OptionsTolerated.skipWrongLength (by decide) (by decide) (by decide) (by decide) (by decide)
    (OptionsTolerated.eol [0xff])

/-- **2H O7 Negative:** Strict `parseOptions` rejects the same option area. -/
theorem h2_o7_strict_options_neg :
    parseOptions [2, 3, 0xaa, 0, 0xff] = .error (.illegalOptionLength 2) := by
  decide +kernel

/-! ### 2H Codex Lead A: `DeliveryReportOk` uses `inResponse` -/

def leadASyn1 : Tx := mkTx 1001 1000 0 fSyn
def leadASyn2 : Tx := mkTx 3001 1000 0 fSyn
def leadAFillerTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .timerExpired 1001, .sent leadASyn1 (sMore),
   .timerExpired 3001, .sent leadASyn2 (sMore), .timerExpired 200000,
   .negativeAdvice 200000, .wire (.closed 200000 .timeout)]
def leadAReportedTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .timerExpired 1001, .sent leadASyn1 (sMore),
   .timerExpired 3001, .sent leadASyn2 (sMore), .report 3001 .excessiveRetransmission,
   .timerExpired 200000, .negativeAdvice 200000, .wire (.closed 200000 .timeout)]

/-- **2H Lead A Positive:** Reporting `.excessiveRetransmission` before the
closing expiry satisfies `DeliveryReportOk` even with `.negativeAdvice` between
`.timerExpired` and `.closed`. -/
theorem h2_leadA_delivery_report_pos :
    DeliveryReportOk ecfg agreed leadAReportedTr := by
  intro i t hi _ _ _ _ _ _ _ _ _ _
  have hlt : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  intro _
  exact ⟨5, 3001, by omega, rfl⟩

/-- **2H Lead A Negative:** Omitting `.excessiveRetransmission` with
`.negativeAdvice` between `.timerExpired` and `.closed` FAILS `DeliveryReportOk`. -/
theorem h2_leadA_delivery_report_filler_neg :
    ¬ DeliveryReportOk ecfg agreed leadAFillerTr := by
  intro h
  obtain ⟨k, _, hk, hrep⟩ :=
    h 7 200000 rfl 5 200000 (by decide +kernel) rfl 1000 (by decide +kernel) (.elapsed 180000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hlt : k < 8 := (List.getElem?_eq_some_iff.1 hrep).1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrep

/-! ### 2H Codex Lead B: `LossRecoveryOk` Clause 7 (`minRttSample` per-RTT cap) -/

def lbD1 : Tx := mkTx 12 1001 5001 fAck (data := [1, 2])
def lbD2 : Tx := mkTx 13 1003 5001 fAck (data := [3, 4])
def lbD3 : Tx := mkTx 14 1005 5001 fAck (data := [5, 6])
def lbD4 : Tx := mkTx 15 1007 5001 fAck (data := [7, 8])
def lbDup1 : Rx := mkRx 20 5001 1001 fAck 5001
def lbDup2 : Rx := mkRx 21 5001 1001 fAck 5001
def lbDup3 : Rx := mkRx 22 5001 1001 fAck 5001
def lbR1 : Tx := mkTx 23 1001 5001 fAck (data := [1, 2])
def lbR2 : Tx := mkTx 23 1003 5001 fAck (data := [3, 4])
def lbR3 : Tx := mkTx 23 1005 5001 fAck (data := [5, 6])
def lbR4 : Tx := mkTx 23 1007 5001 fAck (data := [7, 8])
def lbCwndInit : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }
def lbCwndRec : CongestionVars := { cwnd := 7300, ssthresh := 2920, smss := 1460 }

def leadBSilentTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .rtt 10 9, .sent synAckAck (sMore),
   .congestion 11 lbCwndInit, .sent lbD1 (sMore), .sent lbD2 (sMore), .sent lbD3 (sMore),
   .sent lbD4 (sMore), .received lbDup1 (rMore), .received lbDup2 (rMore), .received lbDup3 (rMore),
   .lossDetected 22 1001, .congestion 22 lbCwndRec,
   .sent lbR1 (sMore), .sent lbR2 (sMore), .sent lbR3 (sMore), .sent lbR4 (sMore)]

def leadBThreeRttTr : List (Entry Unit) :=
  leadBSilentTr.take 16 ++
  [.sent (mkTx 33 1009 5001 fAck (data := [9, 10])) (sMore),
   .sent (mkTx 33 1011 5001 fAck (data := [11, 12])) (sMore),
   .sent (mkTx 43 1013 5001 fAck (data := [13, 14])) (sMore),
   .sent (mkTx 43 1015 5001 fAck (data := [15, 16])) (sMore)]

private def sackRoundPrefix : List (Entry Unit) :=
  [.sent (mkTx 1 1000 0 fSyn (opts := [.sackPermitted])) sMore,
   .received (mkRx 10 5000 1001 fSynAck 0 (opts := [.sackPermitted])) rMore] ++
  (leadBSilentTr.drop 2).take 12

private def sackEntryFeedback (enough : Bool) : Rx :=
  let blocks : List SackBlock := [{ left := 1003, right := 1004 },
    { left := 1005, right := 1006 }, { left := 1007, right := 1008 }]
  mkRx 20 5001 1001 fAck 5001 (window := 65534)
    (opts := [.sack (if enough then blocks else blocks.take 2)])

private def sackEntryTrace (enough : Bool) : List (Entry Unit) :=
  sackRoundPrefix.take 9 ++ [.received (sackEntryFeedback enough) rMore, .lossDetected 20 1001]

/-- The negotiated scoreboard opens recovery when its loss predicate is true,
although the arrival changes the window and cannot be the third duplicate ACK. -/
theorem negotiated_sack_loss_on_changed_window_allowed :
    LossDetectedOk agreed (sackEntryTrace true) := by
  intro pe found
  simp only [sackEntryTrace, sackRoundPrefix, leadBSilentTr, List.take,
    List.drop, List.cons_append, List.nil_append, prefixes, prefixesAux,
    List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  exact ⟨by decide +kernel, Or.inl ⟨by decide +kernel,
    Or.inr (by decide +kernel)⟩, fun _ => rfl⟩

/-- Two short blocks at the same ACK cannot initiate a loss episode. -/
theorem negotiated_sack_loss_needs_sufficient_evidence :
    ¬ LossDetectedOk agreed (sackEntryTrace false) := by
  intro valid
  have hm : ((sackEntryTrace false).take 10, Entry.lossDetected 20 1001) ∈
      prefixes (sackEntryTrace false) := by
    simp [sackEntryTrace, sackRoundPrefix, leadBSilentTr, prefixes, prefixesAux]
  obtain ⟨_, reason, _⟩ := valid _ hm
  rcases reason with ⟨_, count | lost⟩ | ⟨hsack, _⟩ | ⟨episode, _, _⟩
  · exact absurd count.1 (by decide +kernel)
  · exact absurd lost (by decide +kernel)
  · exact absurd hsack (by decide +kernel)
  · exact absurd episode (by decide +kernel)

#print axioms negotiated_sack_loss_on_changed_window_allowed
#print axioms negotiated_sack_loss_needs_sufficient_evidence

private def sackRoundFeedback : Rx :=
  mkRx 24 5001 1001 fAck 5001 (opts := [.sack [{ left := 1005, right := 1009 }]])

private def sackRoundPrefixWithFeedback : List (Entry Unit) :=
  sackRoundPrefix ++ [.sent lbR1 sMore, .sent lbR3 sMore,
    .received sackRoundFeedback rMore]

/-- SACK of a retransmission closes the earlier interval and permits the
sender to repair the remaining hole below that block. -/
theorem recovery_sack_of_retransmission_releases_next_send :
    let tr := sackRoundPrefixWithFeedback ++ [.sent { lbR2 with t := 25 } sMore]
    recoveryRoundAck agreed tr 14 16 sackRoundFeedback = true ∧
      RecoveryRoundOk agreed tr := by
  constructor
  · decide +kernel
  · unfold RecoveryRoundOk
    decide +kernel

/-- A third send before any feedback exceeds the budget of two. -/
theorem recovery_third_send_before_feedback_rejected :
    ¬ RecoveryRoundOk agreed (sackRoundPrefix ++
      [.sent lbR1 sMore, .sent lbR3 sMore, .sent lbR2 sMore]) := by
  unfold RecoveryRoundOk
  decide +kernel

#print axioms recovery_sack_of_retransmission_releases_next_send
#print axioms recovery_third_send_before_feedback_rejected

private def elapsedRoundTail (t : Nat) : List (Entry Unit) :=
  [.sent lbR1 sMore, .sent lbR3 sMore,
   .received { lbDup3 with t := t } rMore, .sent { lbR2 with t := t } sMore]

/-- An arrival at the smoothed RTT can release the next SACK recovery send
even when the arrival acknowledges no recovery segment. -/
theorem recovery_sack_elapsed_round_allowed :
    let tr := sackRoundPrefix ++ elapsedRoundTail 32
    recoveryRoundAck agreed tr 14 16 { lbDup3 with t := 32 } = false ∧
      RecoveryRoundOk agreed tr := by
  constructor
  · decide +kernel
  · unfold RecoveryRoundOk
    decide +kernel

private def sackZeroRttRoundPrefix : List (Entry Unit) :=
  [.sent (mkTx 10 1000 0 fSyn (opts := [.sackPermitted])) sMore,
   .received (mkRx 10 5000 1001 fSynAck 0 (opts := [.sackPermitted])) rMore,
   .rtt 10 0] ++ sackRoundPrefix.drop 3

/-- A zero RTT sample still requires the clock to advance before an arrival
can release a recovery send without acknowledgment. -/
theorem recovery_sack_zero_rtt_same_millisecond_rejected :
    ¬ RecoveryRoundOk agreed (sackZeroRttRoundPrefix ++ elapsedRoundTail 23) := by
  unfold RecoveryRoundOk
  decide +kernel

/-- Without negotiated SACK, elapsed time alone never releases the next
recovery send. -/
theorem recovery_without_sack_elapsed_round_rejected :
    ¬ RecoveryRoundOk agreed (leadBSilentTr.take 14 ++ elapsedRoundTail 32) := by
  unfold RecoveryRoundOk
  decide +kernel

#print axioms recovery_sack_elapsed_round_allowed
#print axioms recovery_sack_zero_rtt_same_millisecond_rejected
#print axioms recovery_without_sack_elapsed_round_rejected

/-- **2H Lead B Negative:** Sending 4 segments in a silent burst at `t = 23`
with `minRttSample = 9` and `e.segments = 4` (bound `2`) FAILS `LossRecoveryOk` Clause 7. -/
theorem h2_leadB_silent_burst_neg : ¬ LossRecoveryOk agreed leadBSilentTr := by
  intro h
  have hmap : (lossEpisode agreed (leadBSilentTr.take 14)).1.map (·.segments) = some 4 := by
    decide +kernel
  obtain ⟨e, he⟩ : ∃ e, (lossEpisode agreed (leadBSilentTr.take 14)).1 = some e := by
    cases hx : (lossEpisode agreed (leadBSilentTr.take 14)).1 with
    | none => rw [hx] at hmap; cases hmap
    | some e => exact ⟨e, rfl⟩
  have hseg : e.segments = 4 := by rw [he] at hmap; simpa using hmap
  have h7 := h.2.2.2.2.2.2 14 lbR1 sMore e 9 rfl (by decide +kernel) he (by decide +kernel)
  rw [hseg] at h7
  revert h7; decide +kernel

/-- **2H Lead B Positive (3-RTT NewReno):** Sending 2 segments per RTT across
three consecutive RTTs (`t = 23, 33, 43`, `minRttSample = 9`) with no ACK of
the retransmission satisfies `LossRecoveryOk` Clause 7. -/
theorem h2_leadB_newreno_three_rtt_pos :
    ∀ i s n e r, leadBThreeRttTr[i]? = some (.sent s n) →
      streamSend agreed (proj (leadBThreeRttTr.take i)) s.seg = true →
      (lossEpisode agreed (leadBThreeRttTr.take i)).1 = some e →
      minRttSample (leadBThreeRttTr.take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount agreed leadBThreeRttTr i s.t r ≤ max (e.segments / 2) 1 := by
  intro i s n e r hi _ he hr hlen7
  have hlt : i < 20 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [leadBThreeRttTr, leadBSilentTr] at hi; try cases hi)
  all_goals
    try (have h1 := congrArg Option.isSome he; simp only [Option.isSome_some] at h1; exact absurd h1 (by decide +kernel))
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 14)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 14) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 15)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 15) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 16)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 16) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 17)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 17) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 18)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 18) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel
  · have hmap := congrArg (Option.map (·.segments)) he
    have hv : Option.map (·.segments) (lossEpisode agreed (leadBThreeRttTr.take 19)).1 = some 4 := by decide +kernel
    have hseg : e.segments = 4 := by rw [hv] at hmap; simpa using hmap.symm
    have hv9 : minRttSample (leadBThreeRttTr.take 19) = some 9 := by decide +kernel
    rw [hv9] at hr; cases hr; rw [hseg]; decide +kernel

/-! ### 2H T1: Answered zero-window probe resets `stalledSince` (RFC 9293 MUST-37) -/

def t1ZwAck0 : Rx := mkRx 15 5001 1001 fAck 5001 (window := 0)
def t1Probe : Tx := mkTx 20 1001 5001 fAck (data := [1])
def t1ZwAnswer : Rx := mkRx 200000 5001 1001 fAck 5001 (window := 0)
def t1WinOpen : Rx := mkRx 200010 5001 1001 fAck 5001 (window := 4096)

def t1OpenedTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .received t1ZwAck0 (rMore), .sent t1Probe (sMore),
   .received t1ZwAnswer (rMore), .received t1WinOpen (rMore)]

def t1UnansweredTr : List (Entry Unit) :=
  [.sent openSyn (sMore), .received peerSynAck (rMore), .sent synAckAck (sMore),
   .received t1ZwAck0 (rMore), .sent t1Probe (sMore)]

/-- **2H T1 Positive:** After an answered zero-window probe at `t = 200000` and
window opening at `t = 200010`, `stalledSince` is `200010` and R2 (180 s) is
NOT reached at `t = 205000`. -/
theorem h2_t1_zwp_answered_resets_stalledSince_pos :
    stalledSince agreed t1OpenedTr 1001 = some 200010 ∧
    reached agreed t1OpenedTr 1001 205000 (.elapsed 180000) = false := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **2H T1 Negative:** Without an answered zero-window probe, the same probe
sent at `t = 20` DOES reach R2 (180 s) at `t = 205000`. -/
theorem h2_t1_zwp_unanswered_reaches_r2_neg :
    reached agreed t1UnansweredTr 1001 205000 (.elapsed 180000) = true := by
  decide +kernel

/-! ### 2H T2: `EceTimerOk` once-per-window rule (RFC 3168 §6.1.2) -/

def t2Cwnd1 : CongestionVars := { cwnd := 1460, ssthresh := 1460, smss := 1460 }
def t2Data : Tx := mkTx 10 1001 5001 fAck (data := [1, 2]) (ect := true)
def t2Ece1 : Rx := mkRx 20 5001 1001 (fAck ||| fEce) 5001
def t2EceRepeat : Rx := mkRx 500 5001 1001 (fAck ||| fEce) 5001
def t2RepeatedEceTr : List (Entry Unit) :=
  [.sent ecnSyn (sMore), .received ecnSynAck (rMore), .sent ecnAck (sMore),
   .congestion 5 t2Cwnd1, .sent t2Data (sMore),
   .received t2Ece1 (rMore), .congestion 20 t2Cwnd1,
   .received t2EceRepeat (rMore),
   .timerExpired 1020]

/-- **2H T2 Positive:** After the first ECE at `t = 20` reduces in the current
window, a repeated ECE echo at `t = 500` has `reducedThisWindow = true`, so
expiring at `t = 1020` (`20 + 1000`, `< 500 + 1000`) satisfies `EceTimerOk`. -/
theorem h2_t2_ece_repeated_same_window_pos :
    reducedThisWindow agreed (t2RepeatedEceTr.take 7) = true ∧
    EceTimerOk rtoStd agreed t2RepeatedEceTr := by
  refine ⟨by decide +kernel, ⟨?_, ?_⟩⟩
  · intro i x m hi _ _ hecn hred _ _ _ j s n hij hj _
    have hltj : j < 9 := (List.getElem?_eq_some_iff.1 hj).1
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t2RepeatedEceTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · rcases (show j = 6 ∨ j = 7 ∨ j = 8 by omega) with rfl | rfl | rfl <;>
        (dsimp only [t2RepeatedEceTr] at hj; cases hj)
    · exact absurd hred (by decide +kernel)
  · intro i x m hi _ _ hecn hred c _ _ k t hik hk _
    have hlti : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨e, he, hte⟩ := Option.bind_eq_some_iff.1 hk
    have hltk : k < 9 := (List.getElem?_eq_some_iff.1 he).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [t2RepeatedEceTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · rcases (show k = 6 ∨ k = 7 ∨ k = 8 by omega) with rfl | rfl | rfl <;>
        (dsimp only [t2RepeatedEceTr] at he; cases he; dsimp only [Entry.ecnHoldExpiry?] at hte; cases hte)
      decide +kernel
    · exact absurd hred (by decide +kernel)

/-- **2H T2 Negative:** Expiring at `t = 500 < 20 + 1000` after the FIRST
(fresh-window) ECE at `t = 20` FAILS `EceTimerOk` Clause 2. -/
theorem h2_t2_ece_fresh_window_early_expiry_neg :
    ¬ EceTimerOk rtoStd agreed (t2RepeatedEceTr.take 7 ++ [.timerExpired 500]) := by
  intro h
  have h2 := h.2 5 t2Ece1 rMore rfl rfl rfl (by decide +kernel) (by decide +kernel) t2Cwnd1
    (by decide +kernel) (by decide +kernel) 7 500 (by omega) rfl
    (fun j hj1 hj2 e' he' => by
      have : j = 6 := by omega
      subst this; cases he'; trivial)
  revert h2; decide +kernel

/-! ### 2H Lookup.Dispatch MUST-57/63 (`#361`): Discarded SYNs never reach `.tcb` or `.listen` -/

private def dispPair : Lookup.Pair AddressesRoutes.Address :=
  { localSocket := { address := addr1, port := lp },
    remoteSocket := { address := addr2, port := rp } }

private def dispListen : Lookup.Awaits AddressesRoutes.Address :=
  { address := some addr1, port := lp, remote := none }

private def dispRecTcb : Lookup.Records AddressesRoutes.Address :=
  { tcbs := [dispPair], listening := [] }

private def dispRecListen : Lookup.Records AddressesRoutes.Address :=
  { tcbs := [], listening := [dispListen] }

private def dispSynSeg : Segment :=
  { header := { srcPort := rp, dstPort := lp, seq := 1000, ack := 0, dataOffset := 5, reserved := 0,
                flags := { cwr := false, ece := false, urg := false, ack := false,
                           psh := false, rst := false, syn := true, fin := false },
                window := 8192, checksum := 0, urgent := 0 },
    options := [], data := [] }

private def dispKeptSynArr : Arrival :=
  { segment := dispSynSeg, broadcastDestination := false, sourceValid := true }

private def dispBcastSynArr : Arrival :=
  { segment := dispSynSeg, broadcastDestination := true, sourceValid := true }

private def dispBadSrcSynArr : Arrival :=
  { segment := dispSynSeg, broadcastDestination := false, sourceValid := false }

private def synArrivalFrom (source : AddressesRoutes.Address) : Arrival :=
  { dispKeptSynArr with sourceUnspecified := unspecifiedSource source }

/-- Even when IP supplies a permissible address-learning source, a SYN
cannot open a TCP connection to that source. -/
theorem unspecified_syn_sources_are_discarded :
    Lookup.Dispatch dispRecListen dispPair (synArrivalFrom (.v4 0)) .ignored ∧
    Lookup.Dispatch dispRecListen dispPair (synArrivalFrom (.v4 (BitVec.ofNat 32 42))) .ignored ∧
    Lookup.Dispatch dispRecListen dispPair (synArrivalFrom (.v6 0)) .ignored ∧
    discardsSyn (synArrivalFrom (.v4 (BitVec.ofNat 32 0x0a000002))) = false := by
  exact ⟨show Lookup.discardsIngress (synArrivalFrom (.v4 0)) = true by decide,
    show Lookup.discardsIngress (synArrivalFrom (.v4 (BitVec.ofNat 32 42))) = true by decide,
    show Lookup.discardsIngress (synArrivalFrom (.v6 0)) = true by decide,
    by decide⟩

/-- **2H `#361` Positive:** A valid unicast SYN (`discardsSyn = false`) may be
dispatched to a matching `.tcb` or `.listen` record. -/
theorem h2_lookup_dispatch_kept_syn_pos :
    Lookup.Dispatch dispRecTcb dispPair dispKeptSynArr (.tcb dispPair) ∧
    Lookup.Dispatch dispRecListen dispPair dispKeptSynArr (.listen dispListen) := by
  refine ⟨⟨by decide, rfl, by simp [dispRecTcb]⟩,
    ⟨by decide, by simp [dispRecListen], by simp [dispRecListen], ?_⟩⟩
  refine ⟨rfl, fun a ha => by cases ha; rfl, fun s hs => by cases hs⟩

/-- **2H `#361` Negative:** A broadcast SYN (MUST-57) or invalid-source SYN
(MUST-63) CANNOT satisfy `Lookup.Dispatch` to `.tcb` or `.listen`; it must go
to `.ignored`. -/
theorem h2_lookup_dispatch_discarded_syn_neg :
    ¬ Lookup.Dispatch dispRecTcb dispPair dispBcastSynArr (.tcb dispPair) ∧
    ¬ Lookup.Dispatch dispRecListen dispPair dispBcastSynArr (.listen dispListen) ∧
    ¬ Lookup.Dispatch dispRecTcb dispPair dispBadSrcSynArr (.tcb dispPair) ∧
    ¬ Lookup.Dispatch dispRecListen dispPair dispBadSrcSynArr (.listen dispListen) ∧
    Lookup.Dispatch dispRecTcb dispPair dispBcastSynArr .ignored ∧
    Lookup.Dispatch dispRecListen dispPair dispBadSrcSynArr .ignored := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
    fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
    show Lookup.discardsIngress dispBcastSynArr = true by decide,
    show Lookup.discardsIngress dispBadSrcSynArr = true by decide⟩

/-! ### 2H `T5` `CloseCause.toListenTimeout` (`#365`/`#370`): Passive/reopened SYN-RECEIVED R2 return -/

private def t5PassiveSynRx : Rx := mkRx 10 1000 0 fSyn 0
private def t5ActiveSynRx : Rx := { t5PassiveSynRx with d := { t5PassiveSynRx.d with activeOpen := true } }
private def t5SynAckTx : Tx := mkTx 10 5000 1001 fSynAck
private def t5ActiveSynTx : Tx := mkTx 5 5000 0 fSyn

private def t5SynRecPre : List Event :=
  [.received t5PassiveSynRx, .sent t5SynAckTx]

private def t5ActiveSynRecPre : List Event :=
  [.sent t5ActiveSynTx, .received t5ActiveSynRx, .sent t5SynAckTx]

private def t5TrPos : List (Entry Unit) :=
  [.received t5PassiveSynRx rMore,
   .sent t5SynAckTx sMore,
   .timerExpired 200010,
   .wire (.closed 200010 .toListenTimeout)]

private def t5TrNeg : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 5000)),
   .received t5PassiveSynRx rMore,
   .sent t5SynAckTx sMore,
   .timerExpired 6000,
   .wire (.closed 6000 .toListenTimeout)]

/-- **2H `T5` Positive:** Passive `SYN-RECEIVED` (`phase = .synReceived`,
`passiveOpen = true`) satisfies `CloseOk` for `.toListenTimeout`, and an R2
timer expiry at `t = 200_010` followed by `.closed 200_010 .toListenTimeout`
satisfies `TimeoutCloseOk`. -/
theorem h2_t5_toListenTimeout_passive_r2_pos :
    CloseOk agreed t5SynRecPre 200010 .toListenTimeout ∧
    TimeoutCloseOk ecfg agreed t5TrPos := by
  refine ⟨by decide +kernel, ?_⟩
  intro i t c hc hi
  have hlti : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · cases hi
  · cases hi
  · cases hi
  · cases hi
    left
    refine ⟨2, 200010, 5000, .elapsed 180000, by decide +kernel, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro _ f hf
    have htr : ordinaryRtoStallSince agreed (t5TrPos.take 3) 5000 = some 10 := by decide +kernel
    rw [htr] at hf; cases hf; omega

/-- **2H `T5` Negative:** Active (simultaneous-open) `SYN-RECEIVED` FAILS
`CloseOk` for `.toListenTimeout`, AND a user-timeout close (without an R2 timer
expiry) FAILS `TimeoutCloseOk` for `.toListenTimeout`. -/
theorem h2_t5_toListenTimeout_active_and_ut_neg :
    ¬ CloseOk agreed t5ActiveSynRecPre 200010 .toListenTimeout ∧
    ¬ TimeoutCloseOk ecfg agreed t5TrNeg := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  rcases h 4 6000 .toListenTimeout (Or.inr rfl) rfl with
    ⟨j, te, y, r2, hir, hj, _, heo, hr2, hreach, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · have hjlt : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> (try cases hj)
    have hy : y = 5000 := by
      have h5 : earliestRtoPosition agreed (t5TrNeg.take 4) = some 5000 := by decide +kernel
      rw [h5] at heo; exact (Option.some.inj heo).symm
    subst hy
    have hr : r2 = .elapsed 180000 := by
      have h6 : (thresholds ecfg agreed (t5TrNeg.take 4) 5000).2 = some (.elapsed 180000) := by
        decide +kernel
      rw [h6] at hr2; exact (Option.some.inj hr2).symm
    subst hr
    revert hreach; decide +kernel
  · cases hc
  · cases hc

/-! ### v2.1 `#387` Active-TCB `.start` `ActionOk` (RFC 9293 §3.10.1 / §3.10.7.3) -/

private def v21StartAckRx (act : RxAction) : Rx :=
  mkRx 10 100 50 fAck 0 (action := act)

private def v21StartRstAckRx (act : RxAction) : Rx :=
  mkRx 10 100 50 (fAck + fRst) 0 (action := act)

private def v21StartRstRx (act : RxAction) : Rx :=
  mkRx 10 100 50 fRst 0 (action := act)

private def v21StartSynRx (act : RxAction) : Rx :=
  mkRx 10 100 0 fSyn 0 (action := act)

private def v21StartBareRx (act : RxAction) : Rx :=
  mkRx 10 100 0 0 0 (action := act)

/-- **v2.1 `#387` Positive:** In `.start` (active OPEN before initial SYN is emitted,
RFC 9293 §3.10.1/§3.10.7.3), ACK without RST replies with RST, RST (with or without
ACK) drops silently, SYN without ACK/RST processes, and bare segment drops silently. -/
theorem v21_start_action_pos :
    ActionOk exWireConfig agreed [] (v21StartAckRx .replyRst) ∧
    ActionOk exWireConfig agreed [] (v21StartRstAckRx .dropSilent) ∧
    ActionOk exWireConfig agreed [] (v21StartRstRx .dropSilent) ∧
    ActionOk exWireConfig agreed [] (v21StartSynRx .process) ∧
    ActionOk exWireConfig agreed [] (v21StartBareRx .dropSilent) := by
  decide +kernel

/-- **v2.1 `#387` Negative:** In `.start`, processing an ACK, replying RST to
an RST+ACK, or processing a bare segment are all rejected by `ActionOk`. -/
theorem v21_start_action_neg :
    ¬ ActionOk exWireConfig agreed [] (v21StartAckRx .process) ∧
    ¬ ActionOk exWireConfig agreed [] (v21StartRstAckRx .replyRst) ∧
    ¬ ActionOk exWireConfig agreed [] (v21StartBareRx .process) := by
  decide +kernel

/-! ### v2.1 `connRstOwe` A10 Option (a) (RFC 9293 §3.10.7.4 fifth check) -/

private def v21OwedAckBad : Rx :=
  mkRx 20 1001 9999 fAck 0 (action := .replyRst)

private def v21OwedPre : List Event :=
  [.received t5PassiveSynRx, .received v21OwedAckBad]

private def v21MatchingRstTx : Tx :=
  mkTx 25 9999 0 fRst (window := 0)

private def v21WrongRstTx : Tx :=
  mkTx 25 1234 0 fRst (window := 0)

/-- **v2.1 A10 Option (a) Positive:** When `owedReplies = [.synAck, .rst o]`, a
matching RST (`RstFormOk o s`) is accepted by `SendRules`, removes `.rst o`
preserving `[.synAck]`, and the subsequent `<SYN,ACK>` drains `owedReplies` to `[]`. -/
theorem v21_owed_rst_out_of_order_pos :
    owedReplies agreed v21OwedPre = [.synAck, .rst v21OwedAckBad.seg] ∧
    SendRules net exWireConfig agreed v21OwedPre v21MatchingRstTx ∧
    owedReplies agreed (v21OwedPre ++ [.sent v21MatchingRstTx]) = [.synAck] ∧
    owedReplies agreed (v21OwedPre ++ [.sent v21MatchingRstTx, .sent t5SynAckTx]) = [] := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have h1 : v21MatchingRstTx.loc.held = fun _ => false := rfl
  have h2 : v21MatchingRstTx.seg.sackValues = [] := rfl
  have h3 : v21MatchingRstTx.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed v21OwedPre = [.synAck, .rst v21OwedAckBad.seg] := by decide +kernel
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals decide +kernel

/-- **v2.1 A10 Option (a) Negative:** An RST whose sequence number does not match
any owed `.rst o` (and with `abortMayRst = false`) is rejected by `SendRules`. -/
theorem v21_owed_rst_unmatched_neg :
    ¬ SendRules net exWireConfig agreed v21OwedPre v21WrongRstTx := by
  intro h
  have h3 := h.2.2.1
  have h4 : owedReplies agreed v21OwedPre = [.synAck, .rst v21OwedAckBad.seg] := by decide +kernel
  rw [h4] at h3
  revert h3
  decide +kernel

/-! ### v2.1 D3 + v2.2 D4/D5 `ReplyOk (.ack n)` (RFC 1122 §4.2.3.2 / RFC 9293 §3.8.6.3) -/

private def v21EstabPre : List Event :=
  [.sent (mkTx 0 5000 0 fSyn),
   .received (mkRx 10 1000 5001 fSynAck 0),
   .sent (mkTx 10 5001 1001 fAck)]

private def v22RetransPre : List Event :=
  v21EstabPre ++
  [.sent (mkTx 20 5001 1001 (fAck + 8) (data := [65, 66, 67, 68]))]

private def v21PiggyAckSeg : Segment :=
  mkSeg lp rp 5001 1001 (fAck + 8 + fFin) (window := 4096) (data := [65, 66])

private def v22RetransAckSeg : Segment :=
  mkSeg lp rp 5001 1001 (fAck + 8) (window := 4096) (data := [65, 66, 67, 68])

private def v22KeepAliveAckSeg : Segment :=
  mkSeg lp rp 5000 1001 fAck (window := 4096)

private def v21StaleAckSeg : Segment :=
  mkSeg lp rp 5001 1000 (fAck + 8 + fFin) (window := 4096) (data := [65, 66])

private def v22BareRstSeg : Segment :=
  mkSeg lp rp 5001 0 fRst (window := 0)

/-- **v2.1 D3 + v2.2 D4/D5 Positive:** `ReplyOk (.ack 1001)` accepts a piggybacked
data/PSH/FIN segment, a retransmission (`SEG.SEQ = SND.UNA < SND.NXT`), and a
keep-alive probe (`SEG.SEQ = SND.NXT - 1`), all carrying `ACK`, `ack ≥ 1001`,
and `SYN = RST = false`. -/
theorem v21_reply_ack_piggyback_pos :
    ReplyOk agreed v21EstabPre v21PiggyAckSeg (.ack 1001) ∧
    ReplyOk agreed v22RetransPre v22RetransAckSeg (.ack 1001) ∧
    ReplyOk agreed v21EstabPre v22KeepAliveAckSeg (.ack 1001) := by
  decide +kernel

/-- **v2.2 D4/D5 Negative:** `ReplyOk (.ack 1001)` rejects stale `SEG.ACK < 1001`
and rejects a bare `<RST>`. -/
theorem v21_reply_ack_bad_seq_ack_neg :
    ¬ ReplyOk agreed v21EstabPre v21StaleAckSeg (.ack 1001) ∧
    ¬ ReplyOk agreed v21EstabPre v22BareRstSeg (.ack 1001) := by
  decide +kernel

#print axioms v21_start_action_pos
#print axioms v21_start_action_neg
#print axioms v21_owed_rst_out_of_order_pos
#print axioms v21_owed_rst_unmatched_neg
/-- A retransmitted SYN-ACK at ISS can answer the owed ACK during
SYN-RECEIVED. The exception requires the original sequence number and
does not apply to an established connection. -/
theorem reply_ack_syn_received_retransmission :
    let syn := mkRx 1 1000 0 fSyn 0
    let synAck := mkTx 2 5000 1001 fSynAck
    let awaitingAck : List Event := [.received syn, .sent synAck]
    ReplyOk agreed awaitingAck synAck.seg (.ack 1001) ∧
    ¬ ReplyOk agreed awaitingAck (mkTx 3 5001 1001 fSynAck).seg (.ack 1001) ∧
    ¬ ReplyOk agreed v21EstabPre synAck.seg (.ack 1001) := by
  decide +kernel

#print axioms v21_reply_ack_piggyback_pos
#print axioms v21_reply_ack_bad_seq_ack_neg
#print axioms h2_u3_r2_clamped_above_r1_pos
#print axioms h2_u3_r2_below_r1_early_close_neg
#print axioms h2_r2_zw_ack_next_plus_1_pos
#print axioms h2_r2_zw_ack_next_plus_2_neg
#print axioms h2_r3_ce_oow_ignored_pos
#print axioms h2_r3_ce_oow_honored_neg
#print axioms h2_r4_scaled_retract_3_pos
#print axioms h2_r4_scaled_retract_4_neg
#print axioms h2_r6_bounded_run_table_evict_pos
#print axioms h2_r6_bounded_run_table_drop_within_cap_neg
#print axioms h2_o1_rejected_seg_no_ts_update_pos
#print axioms h2_o1_bad_ack_advances_ts_neg
#print axioms h2_o2_unprocessed_ignored_pos
#print axioms h2_o2_forged_window_not_dupack_neg
#print axioms h2_o5_per_conn_ts_offset_pos
#print axioms h2_o5_raw_clock_fails_neg
#print axioms h2_o7_tolerant_options_pos
#print axioms h2_o7_strict_options_neg
#print axioms h2_leadA_delivery_report_pos
#print axioms h2_leadA_delivery_report_filler_neg
#print axioms h2_leadB_silent_burst_neg
#print axioms h2_leadB_newreno_three_rtt_pos
#print axioms h2_t1_zwp_answered_resets_stalledSince_pos
#print axioms h2_t1_zwp_unanswered_reaches_r2_neg
#print axioms h2_t2_ece_repeated_same_window_pos
#print axioms h2_t2_ece_fresh_window_early_expiry_neg
#print axioms h2_lookup_dispatch_kept_syn_pos
#print axioms h2_lookup_dispatch_discarded_syn_neg
#print axioms h2_t5_toListenTimeout_passive_r2_pos
#print axioms h2_t5_toListenTimeout_active_and_ut_neg


/-! ## Causal congestion avoidance across a real loss and timeout -/

namespace CausalAvoidance

/-- The peer explicitly negotiates the four-octet MSS used by the records. -/
def agreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 4 }
def peerInitial : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4, .sackPermitted])

/-- Use the existing canonical encoder, retaining all non-framing fields. -/
def sent (x : Tx) : Tx :=
  { x with seg := WireRoundTrip.sent net x.seg, bytes := WireRoundTrip.encode net x.seg }

def received (x : Rx) : Rx :=
  { x with
    arrival := { x.arrival with segment := WireRoundTrip.sent net x.seg }
    bytes := WireRoundTrip.encode net x.seg }

def sackSyn : Tx := sent (mkTx 1 1000 0 fSyn (opts := [.sackPermitted]))

def firstData : Tx := sent (mkTx 12 1001 5001 fAck (data := [1, 2, 3, 4]))
def secondData : Tx := sent (mkTx 13 1005 5001 fAck (data := [5, 6, 7, 8]))
def thirdData : Tx := sent (mkTx 14 1009 5001 fAck (data := [9, 10, 11, 12]))
def fourthData : Tx := sent (mkTx 15 1013 5001 fAck (data := [13, 14, 15, 16]))
def duplicate (t : Nat) : Rx := received (mkRx t 5001 1001 fAck 5001)
def partialAck : Rx := received (mkRx 21 5001 1005 fAck 5001)
def ordinary : Rx := received (mkRx 1022 5001 1009 fAck 5001)
def another : Rx := received (mkRx 1023 5001 1013 fAck 5001)
def finalAck : Rx := received (mkRx 1024 5001 1017 fAck 5001)

/-- Four segments fit the initial sixteen-octet window. Three duplicate
ACKs justify loss detection. A partial ACK leaves that loss episode live
while a conservative congestion record deflates cwnd below one SMSS.
The timeout has outstanding data and is followed by an ordinary
ACK and exactly one SMSS of congestion-avoidance growth. -/
def common : List (Entry Unit) :=
  [.sent sackSyn sMore,
   .received (received peerInitial) rMore,
   .sent (sent synAckAck) sMore,
   .congestion 11 { cwnd := 16, ssthresh := 8, smss := 4 },
   .sent firstData sMore,
   .sent secondData sMore,
   .sent thirdData sMore,
   .sent fourthData sMore,
   .received (duplicate 17) rMore,
   .received (duplicate 18) rMore,
   .received (duplicate 19) rMore,
   .lossDetected 19 1001,
   .congestion 19 { cwnd := 20, ssthresh := 8, smss := 4 },
   .sent (sent (mkTx 20 1001 5001 fAck (data := [1, 2, 3, 4]))) sMore,
   .received partialAck rMore,
   .congestion 21 { cwnd := 3, ssthresh := 2, smss := 4 },
   .timerExpired 1021,
   .congestion 1021 { cwnd := 4, ssthresh := 2, smss := 4 },
   .received ordinary rMore,
   .congestion 1022 { cwnd := 8, ssthresh := 2, smss := 4 }]

def positive : List (Entry Unit) := common ++ [.received finalAck rMore]
def negative : List (Entry Unit) :=
  common ++ [.received another rMore,
    .congestion 1023 { cwnd := 12, ssthresh := 2, smss := 4 }, .received finalAck rMore]

/-- The selected loss has three duplicate ACKs and outstanding text. The
partial ACK keeps its episode live, and the timeout is not an idle expiry. -/
theorem loss_and_trigger_states :
    established agreed (proj (common.take 11)) = true ∧
    dupAcks agreed (common.take 11) = 3 ∧
    outstanding (sndState agreed (proj (common.take 11))) 1001 = true ∧
    (lossEpisode agreed (common.take 15)).1.isSome = true ∧
    earliestOutstanding agreed (proj (common.take 16)) ≠ none ∧
    caGrowth agreed (common.take 15) = false ∧
    caGrowth agreed (common.take 17) = false ∧
    caGrowth agreed (common.take 19) = true := by
  decide +kernel

/-- The positive rule is exercised by an actual outstanding fourth segment
and its covering ACK, rather than a vacuous send/receive pair. -/
theorem positive_bound_exercised :
    positive[7]? = some (.sent fourthData sMore) ∧
    positive[20]? = some (.received finalAck rMore) ∧
    streamSend agreed (proj (positive.take 7)) fourthData.seg = true ∧
    occupies fourthData.seg 1013 = true ∧
    outstanding (sndState agreed (proj (positive.take 20))) 1013 = true ∧
    lt32 1013 (sndState agreed (proj (positive.take 21))).una = true := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The prior post-trigger sum counts four octets of fast-entry inflation,
the timeout's one-octet increase and the ordinary ACK's four octets. -/
theorem prior_sum_counts_timeout :
    (((List.range positive.length).filter
        (fun k => 7 < k ∧ k ≤ reactionEnd positive 20 - 1)).map fun k =>
      match positive[k]?, congestionNow (positive.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (positive.take k) = false ∧ pc.ssthresh < pc.cwnd ∧
            inRecovery agreed (positive.take k) = false
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum = 9 ∧
    maxSmssInRange positive 7 (reactionEnd positive 20 - 1) = 4 := by
  decide +kernel

/-- Two ordinary ACK-driven increases in one RTT remain rejected. -/
theorem excess_ack_growth_rejected : ¬ CaPerRttOk agreed negative := by
  intro h
  have bound := h 7 22 fourthData sMore finalAck rMore (by omega) rfl rfl
    (by decide +kernel) ⟨1013, by decide +kernel, fun k h1 h2 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide +kernel, by decide +kernel⟩
  dsimp only at bound
  revert bound
  decide +kernel

/-- The timeout is excluded and exactly one ordinary SMSS is counted. -/
theorem ordinary_ack_growth_accepted : CaPerRttOk agreed positive := by
  intro i j tx more rx metadata later sendEntry receiveEntry _ _
  dsimp only
  have sendBound : i < 21 := (List.getElem?_eq_some_iff.mp sendEntry).1
  have receiveBound : j < 21 := (List.getElem?_eq_some_iff.mp receiveEntry).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [positive, common, List.append] at sendEntry; try cases sendEntry) <;>
    (rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | omega
      | (dsimp only [positive, common, List.append] at receiveEntry; cases receiveEntry; done)
      | (dsimp only [positive, common, List.append] at receiveEntry; cases receiveEntry; decide +kernel))

/-- Every packet in the positive trace has real checksum-valid octets. -/
theorem packets_encoded :
    ∀ entry ∈ positive, match entry with
    | .sent tx _ => Encodes net tx.seg tx.bytes
    | .received rx _ => Encodes net rx.seg rx.bytes
    | _ => True := by
  have empty : WireRoundTrip.OptionsEncodable [] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    cases member
  have sack : WireRoundTrip.OptionsEncodable [.sackPermitted] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    trivial
  have mss : WireRoundTrip.OptionsEncodable [.mss 4, .sackPermitted] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial
  intro entry member
  simp only [positive, common, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)
    | exact WireRoundTrip.encode_encodes net _ sack (by decide +kernel)
    | exact WireRoundTrip.encode_encodes net _ mss (by decide +kernel)

/-- The loss detection is backed by the actual duplicate-ACK history. -/
theorem loss_detection_authorized : LossDetectedOk agreed positive := by
  intro pe member
  simp only [positive, common, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  dsimp only
  refine ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel, by decide +kernel⟩⟩, ?_⟩
  intro _
  rfl

/-- Decide one record's `CongestionStepOk` on a concrete log: reduce the
record before it and the trigger it answers to their values first. -/
macro "step_decide" : tactic => `(tactic| (
  dsimp only
  conv in congestionNow _ => whnf
  unfold CongestionStepOk
  dsimp only
  repeat (conv in lastTrigger _ => whnf)
  dsimp only
  decide +kernel))

/-- Initial, loss, deflation, timeout and ACK-driven records all obey the
existing per-step congestion rule. These are not whole endpoint witnesses. -/
theorem congestion_records_legal :
    (∀ pe ∈ prefixes positive, match pe.2 with
      | .congestion _ c => CongestionStepOk agreed pe.1 (congestionNow pe.1) c
      | _ => True) ∧
    (∀ pe ∈ prefixes negative, match pe.2 with
      | .congestion _ c => CongestionStepOk agreed pe.1 (congestionNow pe.1) c
      | _ => True) := by
  constructor
  · intro pe member
    simp only [positive, common, prefixes, prefixesAux, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | step_decide
  · intro pe member
    simp only [negative, common, prefixes, prefixesAux, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | step_decide

/-- The small SMSS is negotiated in the actual encoded peer SYN,ACK. -/
theorem peer_mss_agreed : SendMss net.version (received peerInitial).seg agreed.sendMss := by
  change true = true ∧ (4 : Nat) ∈ [4]
  decide +kernel

/-- The rejected growth control also retains checksum-valid octets. -/
theorem negative_packets_encoded :
    ∀ entry ∈ negative, match entry with
    | .sent tx _ => Encodes net tx.seg tx.bytes
    | .received rx _ => Encodes net rx.seg rx.bytes
    | _ => True := by
  intro entry member
  simp only [negative, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with commonMember | rfl | rfl | rfl
  · apply packets_encoded entry
    exact List.mem_append_left _ commonMember
  · exact WireRoundTrip.encode_encodes net _ (by
      refine ⟨?_, by decide +kernel⟩
      intro option impossible
      cases impossible) (by decide +kernel)
  · trivial
  · apply packets_encoded (.received finalAck rMore)
    exact List.mem_append_right _ (by simp)

#print axioms positive_bound_exercised
#print axioms peer_mss_agreed
#print axioms negative_packets_encoded

#print axioms packets_encoded
#print axioms loss_detection_authorized
#print axioms congestion_records_legal

#print axioms loss_and_trigger_states
#print axioms prior_sum_counts_timeout
#print axioms excess_ack_growth_rejected
#print axioms ordinary_ack_growth_accepted

end CausalAvoidance


namespace InitialRecovery

open CausalAvoidance (agreed sent received)

def fastPrefix : List (Entry Unit) := CausalAvoidance.common.take 14

def fifthData : Tx := sent (mkTx 21 1017 5001 fAck (data := [17, 18, 19, 20]))

def fastTrace : List (Entry Unit) := fastPrefix ++ [.sent fifthData sMore]

def startup : List (Entry Unit) :=
  [.sent (sent openSyn) sMore,
   .received (received CausalAvoidance.peerInitial) rMore,
   .sent (sent synAckAck) sMore,
   .congestion 11 { cwnd := 16, ssthresh := 8, smss := 4 },
   .sent (sent (mkTx 12 1001 5001 fAck (data := [1]))) sMore,
   .sent (sent (mkTx 13 1002 5001 fAck (data := [2]))) sMore,
   .sent (sent (mkTx 14 1003 5001 fAck (data := [3]))) sMore,
   .sent (sent (mkTx 15 1004 5001 fAck (data := [4]))) sMore]

def startupFifth : Tx := sent (mkTx 16 1005 5001 fAck (data := [5]))

def startupTrace : List (Entry Unit) := startup ++ [.sent startupFifth sMore]

/-- Loss recovery starts before any data ACK and retains its causal loss record. -/
theorem fast_before_first_data_ack :
    firstDataAcked agreed (proj fastPrefix) = false ∧
    established agreed (proj fastPrefix) = true ∧
    recoveryEntered agreed fastPrefix = true ∧
    (lossEpisode agreed fastPrefix).1.isSome = true ∧
    newOctets agreed (proj fastPrefix) fifthData.seg = 4 := by
  decide +kernel

/-- Fast recovery permits new text within the unchanged byte windows. -/
theorem fast_new_text_accepted : CwndBoundOk agreed fastTrace := by
  intro pe member
  simp only [fastTrace, fastPrefix, CausalAvoidance.common, List.take, List.cons_append, List.nil_append,
    prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide +kernel

/-- With no ACK or recovery, a fifth new segment remains forbidden even
though all five payload octets fit the byte windows. -/
theorem fifth_without_recovery_rejected : ¬ CwndBoundOk agreed startupTrace := by
  intro bound
  have last := bound (startup, .sent startupFifth sMore)
    (by simp [startupTrace, startup, prefixes, prefixesAux])
  dsimp only at last
  obtain ⟨c, same, _, count, _⟩ := last (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have known : congestionNow startup = some { cwnd := 16, ssthresh := 8, smss := 4 } := by
    decide +kernel
  rw [known] at same
  cases same
  have impossible := count (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert impossible
  decide +kernel


/-- The enabling loss record is independently justified by duplicate ACKs. -/
theorem fast_loss_authorized : LossDetectedOk agreed fastTrace := by
  intro pe member
  simp only [fastTrace, fastPrefix, CausalAvoidance.common, List.take,
    List.cons_append, List.nil_append, prefixes, prefixesAux,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  dsimp only
  refine ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel, by decide +kernel⟩⟩, ?_⟩
  intro _
  rfl

/-- The Fast-recovery witness contains checksum-valid packets from the
canonical encoder, including the newly permitted fifth segment. -/
theorem fast_packets_encoded :
    ∀ entry ∈ fastTrace, match entry with
    | .sent tx _ => Encodes net tx.seg tx.bytes
    | .received rx _ => Encodes net rx.seg rx.bytes
    | _ => True := by
  intro entry member
  rcases List.mem_append.mp member with prior | last
  · apply CausalAvoidance.packets_encoded entry
    apply List.mem_append_left
    exact List.mem_of_mem_take prior
  · have same : entry = .sent fifthData sMore := List.mem_singleton.mp last
    subst entry
    have empty : WireRoundTrip.OptionsEncodable [] := by
      refine ⟨?_, by decide +kernel⟩
      intro option member
      cases member
    exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)


/-- The rejected fifth send has byte-window room; only the startup count
is exhausted, and neither an ACK nor recovery has ended that count. -/
theorem startup_fifth_has_byte_room :
    firstDataAcked agreed (proj startup) = false ∧
    recoveryEntered agreed startup = false ∧
    newOctets agreed (proj startup) startupFifth.seg = 1 ∧
    (startupFifth.seg.firstDataSeq - (sndState agreed (proj startup)).una).toNat <
      min 16 (((peerAckWindow agreed (proj startup)).map (·.2)).getD 0) := by
  decide +kernel

/-- A stale ACK can consume an adopted edge while retaining a positive
literal advertised width; timeout classification uses the effective edge. -/
def staleZero : List (Entry Unit) := startup ++
  [.received (received (mkRx 17 5002 1001 fAck 5001 (window := 3))) rMore,
   .received (received (mkRx 18 5001 1004 fAck 5001)) rMore]

theorem stale_ack_effective_zero_keeps_initial_count :
    ((peerAckWindow agreed (proj staleZero)).map (·.2)).getD 0 = 3 ∧
    ((effectiveWindow agreed (proj staleZero)).map (·.2)).getD 0 = 0 ∧
    dataOutstanding agreed staleZero = true ∧
    recoveryEntered agreed (staleZero ++ [.timerExpired 1000]) = false := by
  decide +kernel

#print axioms stale_ack_effective_zero_keeps_initial_count

/-- The probe answer is recorded at the effective zero window while the
last literal offer is still positive. The octet is a window probe
(`isProbe`, judged on the effective window, RFC 3168 §6.1.6). -/
theorem stale_window_probe_answer_observers :
    let before := proj staleZero
    let probe := sent (mkTx 1001 1004 5001 fAck (data := [4]))
    let answer := received (mkRx 1002 5001 1004 fAck 5001)
    let after := before ++ [.sent probe, .received answer]
    adoptedZero agreed before = true ∧
    isEffProbe agreed before probe.seg = true ∧
    isProbe agreed before probe.seg = true ∧
    adoptedZero agreed after = true ∧
    peerAckWindow agreed after = some (1004, 3) ∧
    probesAnswered agreed after = true ∧
    Encodes net probe.seg probe.bytes ∧ Encodes net answer.seg answer.bytes := by
  have empty : WireRoundTrip.OptionsEncodable [] := by
    refine ⟨?_, by decide +kernel⟩
    intro option member
    cases member
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)
  · exact WireRoundTrip.encode_encodes net _ empty (by decide +kernel)

#print axioms stale_window_probe_answer_observers

/-- If a fresh ACK reopens the window, the answered zero-window regime ends. -/
theorem reopened_effective_window_clears_probe_answer :
    let before := proj staleZero
    let probe := sent (mkTx 1001 1004 5001 fAck (data := [4]))
    let answer := received (mkRx 1002 5003 1005 fAck 5001 (window := 3))
    let after := before ++ [.sent probe, .received answer]
    adoptedZero agreed after = false ∧ probesAnswered agreed after = false := by
  decide +kernel

#print axioms reopened_effective_window_clears_probe_answer

/-- SYN-loss and zero-window timeouts do not end the initial count. -/
theorem non_data_timeouts_keep_initial_count :
    recoveryEntered agreed ([.sent (sent openSyn) sMore, .timerExpired 1000] : List (Entry Unit)) = false ∧
    recoveryEntered agreed (startup ++
      [.received (received (mkRx 17 5001 1001 fAck 5001 (window := 0))) rMore,
       .timerExpired 1000]) = false ∧
    dataOutstanding agreed startup = true ∧
    recoveryEntered agreed (startup ++ [.timerExpired 1000]) = true := by
  decide +kernel

#print axioms startup_fifth_has_byte_room
#print axioms non_data_timeouts_keep_initial_count

#print axioms fast_loss_authorized
#print axioms fast_packets_encoded

#print axioms fast_before_first_data_ack
#print axioms fast_new_text_accepted
#print axioms fifth_without_recovery_rejected

end InitialRecovery


/-! ## Named rule: an effective send MSS of zero (RFC 9293 §3.7.1)

RFC 9293 §3.7.1: "The maximum size of a segment that a TCP endpoint really
sends, the "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
... and the largest transmission size permitted by the IP layer",
Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize. A SYN whose
MSS option leaves no room past TCPhdrsize (`noSendRoom`, the Timestamps option
counted only when both sides would use it) may be answered with a reset
instead of being processed (`ListenOk` in LISTEN, `ActionOk` in SYN-SENT and
for a <SYN> that may reopen TIME-WAIT), and the abort in response to a
<SYN,ACK> with an acceptable ACK answered so in SYN-SENT is an
`AbortCloseOk` cause. A SYN that leaves room is still processed; a segment
with an unacceptable ACK is no cause for an abort. -/

namespace NoSendRoom

/-- A <SYN> to a listener with MSS option `m`, and a Timestamps option when
`ts`. -/
def listenSyn (m : UInt16) (ts : Bool := false) : Arrival :=
  { segment := mkSeg rp lp 5000 0 fSyn
      (opts := [.mss m] ++ (if ts then [.timestamps 7 0] else [])) }

/-- The reset of `RstFormOk` for `listenSyn`:
<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>. -/
def listenRst : Segment := mkSeg lp rp 0 5001 (fRst + fAck)

/-- **Positive:** a listener may answer a <SYN> with MSS 0 with a reset,
whether or not it offers Timestamps; one that offers Timestamps may answer a
<SYN> with MSS 12 and Timestamps (twelve octets of TCPhdrsize past the fixed
twenty) with a reset. -/
theorem listen_reset_pos :
    ListenOk false (listenSyn 0) (.reply listenRst) ∧ ListenOk true (listenSyn 0) (.reply listenRst) ∧
    ListenOk true (listenSyn 12 true) (.reply listenRst) := by
  simp only [ListenOk]
  decide +kernel

/-- **Negative:** a <SYN> with MSS 536, or with MSS 12 and no Timestamps,
leaves room for data: it may not be answered with a reset, and opening a
connection for it is allowed. A listener that does not offer Timestamps
uses no Timestamps with a <SYN> with MSS 8 and Timestamps (TCPhdrsize is
twenty, Eff.snd.MSS eight): it must process that <SYN>, not reset it. -/
theorem listen_reset_neg :
    ¬ ListenOk true (listenSyn 536) (.reply listenRst) ∧ ¬ ListenOk true (listenSyn 12) (.reply listenRst) ∧
    ListenOk true (listenSyn 536) .opens ∧
    ¬ ListenOk false (listenSyn 8 true) (.reply listenRst) ∧ ListenOk false (listenSyn 8 true) .opens := by
  simp only [ListenOk]
  decide +kernel

/-- SYN-SENT after `openSyn` (ISS 1000, no Timestamps): the peer's
<SYN,ACK> acknowledging it (ACK `ack`), with MSS option `m`, and Timestamps
when `ts`. -/
def synAckRx (m : UInt16) (act : RxAction) (ts : Bool := false) (ack : UInt32 := 1001) : Rx :=
  mkRx 10 5000 ack fSynAck 0 (opts := [.mss m] ++ (if ts then [.timestamps 7 0] else []))
    (action := act)

/-- **Positive:** in SYN-SENT a <SYN,ACK> with MSS 0 may be answered with a
reset, or processed. -/
theorem synSent_reset_pos :
    ActionOk exWireConfig agreed [.sent openSyn] (synAckRx 0 .replyRst) ∧
    ActionOk exWireConfig agreed [.sent openSyn] (synAckRx 0 .process) := by
  decide +kernel

/-- **Negative:** in SYN-SENT a <SYN,ACK> with MSS 536 is processed; a reset
is not allowed. Our <SYN> carried no Timestamps, so a <SYN,ACK> with MSS 8
and Timestamps uses none and leaves eight octets: it is processed too. -/
theorem synSent_reset_neg :
    ¬ ActionOk exWireConfig agreed [.sent openSyn] (synAckRx 536 .replyRst) ∧
    ActionOk exWireConfig agreed [.sent openSyn] (synAckRx 536 .process) ∧
    ¬ ActionOk exWireConfig agreed [.sent openSyn] (synAckRx 8 .replyRst true) ∧
    ActionOk exWireConfig agreed [.sent openSyn] (synAckRx 8 .process true) := by
  decide +kernel

/-- SYN-SENT, the <SYN,ACK> with MSS `m` (and ACK `ack`) answered with a
reset, then the connection deleted as by ABORT. -/
def synSentAbortTr (m : UInt16) (ack : UInt32 := 1001) : List (Entry Unit) :=
  [.sent openSyn sMore, .received (synAckRx m .replyRst (ack := ack)) rMore, .wire (.closed 11 .abort)]

/-- No cause but the zero-room one can hold in these logs. -/
theorem abort_only_noRoom (tr : List (Entry Unit)) (h : AbortCloseOk net agreed tr)
    (i t : Nat) (hi : tr[i]? = some (.wire (.closed t .abort)))
    (hno : ∀ j < i, ∀ e, tr[j]? = some e → (∃ x m, e = .sent x m) ∨ (∃ x m, e = .received x m)) :
    ∃ j, inResponse tr j i = true ∧ ∃ x m, tr[j]? = some (.received x m) ∧
      synSentNoRoomAbort agreed (proj (tr.take j)) x := by
  rcases h i t hi with ⟨j, hj, _, hjt⟩ | ⟨j, hj, _, _, _, hjt, _⟩ | ⟨j, hj, _, _, hjt, _⟩ |
    ⟨j, hj, _, hjt, _⟩ | ⟨j, hj, _, hjt⟩ | hc
  all_goals first
    | exact hc
    | (rcases hno j hj _ hjt with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)

/-- **Positive:** an effective send MSS of zero, on a <SYN,ACK> with an
acceptable ACK answered with a reset, is a cause for the abort in response
to it. -/
theorem abort_cause_pos : AbortCloseOk net agreed (synSentAbortTr 0) := by
  intro i t h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.1 h).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> try cases h
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨1, inResponse_next _ 1, _, _, rfl, by simp only [synSentNoRoomAbort]; decide +kernel⟩))))

/-- **Negative:** with MSS 536 there is no cause, and the abort violates
`AbortCloseOk`. -/
theorem abort_cause_neg : ¬ AbortCloseOk net agreed (synSentAbortTr 536) := by
  intro h
  obtain ⟨j, hres, x, m, hjt, hab⟩ := abort_only_noRoom _ h 2 11 rfl (by
    intro j hj e he
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases he
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩)
  have hj := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases hjt
  revert hab; simp only [synSentNoRoomAbort]; decide +kernel

/-- **Negative (spoofed <SYN,ACK>):** in SYN-SENT a <SYN,ACK> with MSS 0
whose ACK is not acceptable (SEG.ACK = 2000 > SND.NXT = 1001) gets a reset
and is discarded, the connection staying in SYN-SENT (RFC 9293 §3.10.7.3);
it is no cause for an abort. -/
theorem abort_spoofed_neg : ¬ AbortCloseOk net agreed (synSentAbortTr 0 (ack := 2000)) := by
  intro h
  obtain ⟨j, hres, x, m, hjt, hab⟩ := abort_only_noRoom _ h 2 11 rfl (by
    intro j hj e he
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases he
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩)
  have hj := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases hjt
  revert hab; simp only [synSentNoRoomAbort]; decide +kernel

/-- **Negative (a later abort):** the zero-room <SYN,ACK> answered with a
reset, then the real <SYN,ACK> with MSS 536 processed, then an abort: the
abort is not in response to the zero-room segment, so it has no cause. -/
def lateAbortTr : List (Entry Unit) :=
  [.sent openSyn sMore, .received (synAckRx 0 .replyRst) rMore,
    .received (synAckRx 536 .process) rMore, .wire (.closed 12 .abort)]

theorem abort_late_neg : ¬ AbortCloseOk net agreed lateAbortTr := by
  intro h
  obtain ⟨j, hres, x, m, hjt, hab⟩ := abort_only_noRoom _ h 3 12 rfl (by
    intro j hj e he
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases he
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩)
  have hj := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases hjt
  all_goals (revert hab hres; simp only [synSentNoRoomAbort]; decide +kernel)

/-- In TIME-WAIT after `c4ActiveTr` (the peer's FIN at 5001): a new <SYN>
at 6000, above the FIN, with MSS option `m` and Timestamps when `ts`. -/
def twSyn (m : UInt16) (act : RxAction) (ts : Bool := false) : Rx :=
  mkRx 40 6000 0 fSyn 5002 (opts := [.mss m] ++ (if ts then [.timestamps 7 0] else []))
    (action := act) (inWindow := false)

/-- **Positive:** in TIME-WAIT a <SYN> that may reopen the connection and
leaves no room for data (MSS 0; MSS 12 with Timestamps when this side's
SYN,ACK would carry them) may be answered with a reset instead of reopening,
and the connection stays in TIME-WAIT. -/
theorem tw_reset_pos :
    ActionOk exWireConfig agreed (proj c4ActiveTr) (twSyn 0 .replyRst) ∧
    ActionOk exWireConfig agreed (proj c4ActiveTr) (twSyn 0 .reopen) ∧
    ActionOk exWireConfig agreed (proj c4ActiveTr)
      (let x := twSyn 12 .replyRst true; { x with d := { x.d with timestampOffer := true } }) ∧
    timeWait agreed (proj (c4ActiveTr ++ [.received (twSyn 0 .replyRst) rMore])) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Negative:** a <SYN> with MSS 536 leaves room: it may reopen, not be
reset. With this side's SYN,ACK carrying no Timestamps, a <SYN> with MSS 12
and Timestamps leaves twelve octets: no reset either. -/
theorem tw_reset_neg :
    ¬ ActionOk exWireConfig agreed (proj c4ActiveTr) (twSyn 536 .replyRst) ∧
    ActionOk exWireConfig agreed (proj c4ActiveTr) (twSyn 536 .reopen) ∧
    ¬ ActionOk exWireConfig agreed (proj c4ActiveTr) (twSyn 12 .replyRst true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms listen_reset_pos
#print axioms listen_reset_neg
#print axioms synSent_reset_pos
#print axioms synSent_reset_neg
#print axioms abort_cause_pos
#print axioms abort_cause_neg
#print axioms abort_spoofed_neg
#print axioms abort_late_neg
#print axioms tw_reset_pos
#print axioms tw_reset_neg

end NoSendRoom

/-- Changing the path MTU does not re-segment octets that are already in
flight. Two recorded segments still permit only one send in the round. -/
theorem outstanding_budget_after_path_mtu_reduction :
    let first := mkTx 20 1001 5001 fAck (data := [1, 2, 3, 4])
    let second := mkTx 21 1005 5001 fAck (data := [5, 6, 7, 8])
    let flight : List (Entry Unit) := [.sent openSyn sMore, .received peerSynAck rMore,
      .sent synAckAck sMore, .sent first sMore, .sent second sMore]
    let reduced := flight ++ [.wire (.pathMtuReduced 22 536)]
    outstandingSegments agreed flight = 2 ∧ outstandingSegments agreed reduced = 2 ∧
      max (outstandingSegments agreed reduced / 2) 1 = 1 := by
  decide +kernel

#print axioms outstanding_budget_after_path_mtu_reduction

section RecoveryEntry

open CausalAvoidance

private def blockedEntryPrefix (localSack peerSack : Bool) : List (Entry Unit) :=
  let incoming := mkRx 10 5000 1001 fSynAck 0
    (opts := if peerSack then [.mss 4, .sackPermitted] else [.mss 4])
  [.sent (if localSack then sackSyn else sent openSyn) sMore,
    .received (received incoming) rMore, .sent (sent synAckAck) sMore,
    .sent firstData sMore, .received (duplicate 17) rMore,
    .received (duplicate 18) rMore, .received (duplicate 19) rMore]

private def blockedEntryTrace (localSack peerSack : Bool) : List (Entry Unit) :=
  blockedEntryPrefix localSack peerSack ++ [.lossDetected 19 1001]

theorem blocked_third_duplicate_loss_allowed_with_sack :
    LossDetectedOk CausalAvoidance.agreed (blockedEntryTrace true true) := by
  intro pe hp
  simp only [blockedEntryTrace, blockedEntryPrefix, List.cons_append, List.nil_append,
    prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  exact ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel,
    by decide +kernel⟩⟩, fun _ => rfl⟩

theorem blocked_third_duplicate_loss_rejected_with_newreno :
    ¬ LossDetectedOk CausalAvoidance.agreed (blockedEntryTrace false true) := by
  intro h
  have hp : (blockedEntryPrefix false true, Entry.lossDetected 19 1001) ∈
      prefixes (blockedEntryTrace false true) := by
    simp only [blockedEntryTrace, blockedEntryPrefix, List.cons_append, List.nil_append,
      prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))))
  have loss := h _ hp
  dsimp only at loss
  rcases loss.2.1 with ⟨hs, _⟩ | ⟨_, hfast⟩ | ⟨hloss, _, _⟩
  · exact absurd hs (by decide +kernel)
  · exact absurd hfast (by decide +kernel)
  · exact absurd hloss (by decide +kernel)

private def partialRecoveryWith (ack : UInt32) (useSack : Bool) : List (Entry Unit) :=
  let firstAck := received (mkRx 13 5001 1005 fAck 5001)
  let dup (t : Nat) := received (mkRx t 5001 1005 fAck 5001)
  [.sent (if useSack then sackSyn else sent openSyn) sMore,
    .received (received (if useSack then peerInitial else
      mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 4]))) rMore,
    .sent (sent synAckAck) sMore, .sent firstData sMore, .received firstAck rMore,
    .sent secondData sMore, .sent thirdData sMore, .sent fourthData sMore,
    .received (dup 17) rMore, .received (dup 18) rMore, .received (dup 19) rMore,
    .lossDetected 19 1005, .congestion 19 { cwnd := 20, ssthresh := 8, smss := 4 },
    .sent (sent (mkTx 20 1005 5001 fAck (data := [5, 6, 7, 8]))) sMore,
    .received (received (mkRx 21 5001 ack fAck 5001)) rMore]

private def partialRecoveryPrefix := partialRecoveryWith 1013 false

theorem partial_ack_deflation_allowed :
    CongestionStepOk CausalAvoidance.agreed partialRecoveryPrefix
      (congestionNow partialRecoveryPrefix) { cwnd := 16, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 16 ≤ 20 - 8 + 4
  decide +kernel

theorem partial_ack_unchanged_window_rejected :
    ¬ CongestionStepOk CausalAvoidance.agreed partialRecoveryPrefix
      (congestionNow partialRecoveryPrefix) { cwnd := 20, ssthresh := 8, smss := 4 } := by
  intro h
  have hbound := h.2
  change 20 ≤ 20 - 8 + 4 at hbound
  omega

private def cubicPartialRecoveryPrefix : List (Entry Unit) :=
  .user 0 (.setCubic true) :: partialRecoveryPrefix

theorem cubic_partial_ack_deflation_allowed :
    CongestionStepOk CausalAvoidance.agreed cubicPartialRecoveryPrefix
      (congestionNow cubicPartialRecoveryPrefix) { cwnd := 16, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 16 ≤ 20 - 8 + 4
  decide +kernel

theorem cubic_partial_ack_unchanged_window_rejected :
    ¬ CongestionStepOk CausalAvoidance.agreed cubicPartialRecoveryPrefix
      (congestionNow cubicPartialRecoveryPrefix) { cwnd := 20, ssthresh := 8, smss := 4 } := by
  intro h
  have hbound := h.2
  change 20 ≤ 20 - 8 + 4 at hbound
  omega

#print axioms cubic_partial_ack_deflation_allowed
#print axioms cubic_partial_ack_unchanged_window_rejected

/-- A two-octet ACK deflates NewReno without adding back an SMSS. -/
theorem sub_mss_partial_ack_deflation_allowed :
    let pre := partialRecoveryWith 1007 false
    CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 18, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 18 ≤ 20 - 2
  decide +kernel

theorem sub_mss_partial_ack_unchanged_window_rejected :
    let pre := partialRecoveryWith 1007 false
    ¬ CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 20, ssthresh := 8, smss := 4 } := by
  dsimp only
  intro h
  have hbound := h.2
  change 20 ≤ 20 - 2 at hbound
  omega

/-- Both SYNs negotiate SACK, so a partial ACK can leave the window unchanged. -/
theorem sack_partial_ack_unchanged_window_allowed :
    let pre := partialRecoveryWith 1007 true
    CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 20, ssthresh := 8, smss := 4 } := by
  refine ⟨Or.inl (by decide +kernel), ?_⟩
  change 20 ≤ 20 + 4
  decide +kernel

theorem sack_partial_ack_excess_growth_rejected :
    let pre := .user 0 (.setCubic true) :: partialRecoveryWith 1007 true
    ¬ CongestionStepOk CausalAvoidance.agreed pre (congestionNow pre)
      { cwnd := 25, ssthresh := 8, smss := 4 } := by
  dsimp only
  intro h
  have hbound := h.2
  change 25 ≤ 20 + 4 at hbound
  omega

#print axioms sub_mss_partial_ack_deflation_allowed
#print axioms sub_mss_partial_ack_unchanged_window_rejected
#print axioms sack_partial_ack_unchanged_window_allowed
#print axioms sack_partial_ack_excess_growth_rejected

private def sackAck (t : Nat) (ack : UInt32) : Rx :=
  received (mkRx t 5001 ack fAck 5001)

private def recoveryRecord : CongestionVars := { cwnd := 4, ssthresh := 8, smss := 4 }

private def repeatedRecovery : List (Entry Unit) :=
  [.sent sackSyn sMore, .received (received peerInitial) rMore, .sent (sent synAckAck) sMore,
   .sent firstData sMore,
   .received (sackAck 17 1001) rMore, .received (sackAck 18 1001) rMore, .received (sackAck 19 1001) rMore,
   .lossDetected 19 1001, .congestion 19 recoveryRecord, .sent { firstData with t := 20 } sMore,
   .received (sackAck 30 1005) rMore, .congestion 30 recoveryRecord,
   .sent { secondData with t := 31 } sMore, .received (sackAck 32 1009) rMore,
   .sent { thirdData with t := 33 } sMore,
   .received (sackAck 34 1009) rMore, .received (sackAck 35 1009) rMore, .received (sackAck 36 1009) rMore,
   .lossDetected 36 1009, .congestion 36 recoveryRecord, .sent { thirdData with t := 37 } sMore,
   .received (sackAck 38 1013) rMore, .congestion 38 recoveryRecord, .user 39 .status]

private theorem repeatedRecovery_index {i : Nat} {e : Entry Unit}
    (h : repeatedRecovery[i]? = some e) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by
  have hb : i < 24 := (List.getElem?_eq_some_iff.1 h).1
  omega

private theorem repeatedRecovery_sent {i : Nat} {x : Tx} {m : SendMore}
    (h : repeatedRecovery[i]? = some (.sent x m)) :
    i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 20 := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

private theorem repeatedRecovery_received {i : Nat} {x : Rx} {m : RecvMore}
    (h : repeatedRecovery[i]? = some (.received x m)) :
    i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 10 ∨ i = 13 ∨
      i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 21 := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

private theorem repeatedRecovery_loss {i t : Nat} {y : UInt32}
    (h : repeatedRecovery[i]? = some (.lossDetected t y)) : i = 7 ∨ i = 18 := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

private theorem repeatedRecovery_congestion {i t : Nat} {c : CongestionVars}
    (h : repeatedRecovery[i]? = some (.congestion t c)) :
    (i = 8 ∨ i = 11 ∨ i = 19 ∨ i = 22) ∧ c = recoveryRecord := by
  rcases repeatedRecovery_index h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [repeatedRecovery]

private theorem repeatedRecovery_repairs {i : Nat} {x : Rx} {m : RecvMore}
    (h : repeatedRecovery[i]? = some (.received x m))
    (repairsAck : repairs CausalAvoidance.agreed (repeatedRecovery.take i) x = true) :
    i = 10 ∨ i = 21 := by
  rcases repeatedRecovery_received h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj h)
      exact absurd repairsAck (by decide +kernel)

private theorem repeatedRecovery_loss_valid : LossDetectedOk CausalAvoidance.agreed repeatedRecovery := by
  intro pe hp
  simp only [repeatedRecovery, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact ⟨by decide +kernel, Or.inl ⟨by decide +kernel, Or.inl
        ⟨by decide +kernel, by decide +kernel⟩⟩, fun _ => rfl⟩

/-- An ACK repairs the first loss and a later clean ACK clears its previous
loss window. The next duplicate-ACK event can open another valid episode. -/
theorem consecutive_recovery_budgets_allowed :
    LossRecoveryOk CausalAvoidance.agreed repeatedRecovery ∧
      LossDetectedOk CausalAvoidance.agreed repeatedRecovery := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, repeatedRecovery_loss_valid⟩
  · intro i t y hi _ _
    rcases repeatedRecovery_loss hi with rfl | rfl
    · exact ⟨8, 19, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
    · exact ⟨19, 36, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · unfold RecoveryRoundOk; decide +kernel
  · intro i x m hi repair _
    rcases repeatedRecovery_repairs hi repair with rfl | rfl
    · exact ⟨11, 30, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
    · exact ⟨22, 38, recoveryRecord, by omega, by decide +kernel, rfl, by decide +kernel⟩
  · intro i x m hi repair k t c hk hc _ between pc hpc
    obtain ⟨_, rfl⟩ := repeatedRecovery_congestion hc
    change 4 ≤ pc.cwnd + 4
    omega
  · intro i j s n x m hi repair i' hii' hi'j hsend hstream x' m' hj hcovered
    dsimp only
    intro _
    rcases repeatedRecovery_repairs hi repair with rfl | rfl
    · rcases repeatedRecovery_sent hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
      all_goals
        rcases repeatedRecovery_received hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | omega | decide +kernel
    · rcases repeatedRecovery_sent hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i t y hi _
    dsimp only
    intro later
    rcases repeatedRecovery_loss hi with rfl | rfl <;>
      exact False.elim (by
        change ((none : Option LossEpisode).isSome = true ∧ _) ∨
          ((none : Option LossEpisode).isNone = true ∧
            ∃ w, (none : Option PrevLossWindow) = some w ∧ _) at later
        rcases later with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h)
  · intro i _ _ _ _ hi _ _ sampled
    have hsample := congrArg Option.isSome sampled
    simp only [Option.isSome_some] at hsample
    rcases repeatedRecovery_sent hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hsample (by decide +kernel)

#print axioms consecutive_recovery_budgets_allowed

end RecoveryEntry

section RefusalReport

private def peerRefusal : Rx := mkRx 15 5001 1001 fRst 5001 (action := .reset)
private def activeRefusalTrace : List (Entry Unit) :=
  [.user 0 (.openActive none false none), .sent openSyn sMore,
    .received (mkRx 10 5000 0 fSyn 0) rMore,
    .received peerRefusal rMore, .report 15 .refused]

private def establishedRefusalTrace : List (Entry Unit) :=
  [.user 0 (.openActive none false none), .sent openSyn sMore,
    .received peerSynAck rMore, .sent synAckAck sMore,
    .received peerRefusal rMore, .report 15 .refused]

theorem active_syn_received_refusal_report_allowed :
    ReportSoundOk ecfg agreed activeRefusalTrace := by
  intro i t r hi
  have hlt : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact ⟨3, peerRefusal, rMore, by decide +kernel, rfl, rfl, by decide +kernel⟩

theorem established_refusal_report_rejected :
    ¬ ReportSoundOk ecfg agreed establishedRefusalTrace := by
  intro h
  obtain ⟨j, x, m, _, hr, _, hp⟩ := h 5 15 .refused rfl
  have hlt : j < 6 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hr
  all_goals exact absurd hp (by decide +kernel)

end RefusalReport

section PassiveResetReport

/-! RFC 9293 §3.10.2, SEND, SYN-RECEIVED STATE: "Queue the data for
transmission after entering ESTABLISHED state."

RFC 9293 §3.10.7.4, second check,
SYN-RECEIVED STATE: "If this connection was initiated with a passive OPEN
(i.e., came from the LISTEN state), then return this connection to LISTEN
state and return. The user need not be informed." The SENDs queued in
SYN-RECEIVED go with that connection; `.abandoned n` tells the user, `n` at
least the octets queued. With nothing queued, or fewer octets reported than
were queued, the report has no cause. -/

private def passiveSyn : Rx := mkRx 10 1000 0 fSyn 0
private def passiveSynAck : Tx := mkTx 10 5000 1001 fSynAck
private def passiveReset : Rx := mkRx 15 1001 0 fRst 1001 (action := .toListen)

private def passiveResetQueued (n : Nat) : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .received passiveReset rMore, .report 15 (.abandoned n)]

private def passiveResetEmpty : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .received passiveReset rMore, .report 15 (.abandoned 3)]

theorem passive_reset_queued_send_report_allowed :
    ReportSoundOk ecfg agreed (passiveResetQueued 3) := by
  intro i t r hi
  have hlt : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact ⟨4, passiveReset, rMore, by decide +kernel, rfl, rfl, rfl, by decide +kernel,
    by decide +kernel⟩

theorem passive_reset_nothing_queued_report_rejected :
    ¬ ReportSoundOk ecfg agreed passiveResetEmpty := by
  intro h
  obtain ⟨j, x, m, _, hr, hact, _, hq, _⟩ := h 4 15 (.abandoned 3) rfl
  have hlt : j < 5 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> try cases hr
  all_goals first | exact absurd hact (by decide +kernel) | exact absurd hq (by decide +kernel)

theorem passive_reset_short_report_rejected :
    ¬ ReportSoundOk ecfg agreed (passiveResetQueued 2) := by
  intro h
  obtain ⟨j, x, m, _, hr, hact, _, _, hle⟩ := h 5 15 (.abandoned 2) rfl
  have hlt : j < 6 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hr
  all_goals first | exact absurd hact (by decide +kernel) | exact absurd hle (by decide +kernel)

end PassiveResetReport

#print axioms blocked_third_duplicate_loss_allowed_with_sack
#print axioms blocked_third_duplicate_loss_rejected_with_newreno
#print axioms partial_ack_deflation_allowed
#print axioms partial_ack_unchanged_window_rejected
#print axioms active_syn_received_refusal_report_allowed
#print axioms established_refusal_report_rejected
#print axioms passive_reset_queued_send_report_allowed
#print axioms passive_reset_nothing_queued_report_rejected
#print axioms passive_reset_short_report_rejected
private def pathFeedbackFlight : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    .sent (mkTx 20 1001 5001 fAck (data := List.replicate 536 1)) sMore]

private def pathFeedbackNotice : IcmpError Unit :=
  let notice := mkIcmp false 3 4 (some 1001)
  { notice with
    control := { notice.control with bytes := [3, 4, 0, 0, 0, 0, 2, 8] }
    originalHeader := [0x45, 0, 2, 64, 0, 0, 0x40, 0, 64, 6, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2] }

private theorem pathFeedbackRead :
    pathFeedbackNotice.pathMtuFeedback agreed (proj pathFeedbackFlight)
      (pathLimit exWireConfig (proj pathFeedbackFlight)) = some (.explicit 500) := by
  decide +kernel

/-- The entry after the four-entry flight. Read off the flight's length, so
the segment's 536 octets of data are never evaluated. -/
private theorem pathFeedbackFlight_next (a b : Entry Unit) :
    (pathFeedbackFlight ++ [a, b])[4]? = some a := by
  have four : pathFeedbackFlight.length = 4 := rfl
  rw [List.getElem?_append_right (by omega), four]
  rfl

theorem fragmentation_needed_updates_limit :
    let tr := pathFeedbackFlight ++ [.icmp 22 pathFeedbackNotice, .wire (.pathMtuReduced 22 500)]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = 500 := by
  refine ⟨?_, by decide +kernel⟩
  intro i t e hi
  have hlt : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  dsimp only
  rw [show (pathFeedbackFlight ++ [Entry.icmp 22 pathFeedbackNotice,
    .wire (.pathMtuReduced 22 500)]).take 4 = pathFeedbackFlight from rfl,
    show exWireConfig.pathVersion (if pathFeedbackNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, pathFeedbackRead]
  rfl

theorem fragmentation_needed_old_limit_rejected :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (pathFeedbackFlight ++ [.icmp 22 pathFeedbackNotice, .user 23 .status]) := by
  intro h
  -- Name the trace, so reading `h` at entry 4 evaluates nothing.
  generalize trace : pathFeedbackFlight ++ [Entry.icmp 22 pathFeedbackNotice, .user 23 .status] = tr at h
  have missing := h 4 22 pathFeedbackNotice (trace ▸ pathFeedbackFlight_next _ _)
  dsimp only at missing
  rw [show tr.take 4 = pathFeedbackFlight by rw [← trace]; rfl,
    show exWireConfig.pathVersion (if pathFeedbackNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, pathFeedbackRead] at missing
  subst trace
  cases missing

#print axioms fragmentation_needed_updates_limit
#print axioms fragmentation_needed_old_limit_rejected

private def pathNoticeWithMtu (mtu : Nat) : IcmpError Unit :=
  { pathFeedbackNotice with
    control := { pathFeedbackNotice.control with
      bytes := [3, 4, 0, 0, 0, 0, UInt8.ofNat (mtu / 256), UInt8.ofNat mtu] } }

private theorem pathNoticeIndex (notice : IcmpError Unit) (answer : Entry Unit)
    (other : ∀ t e, answer ≠ .icmp t e) {i t : Nat} {e : IcmpError Unit}
    (found : (pathFeedbackFlight ++ [.icmp 22 notice, answer])[i]? = some (.icmp t e)) :
    i = 4 ∧ t = 22 ∧ e = notice := by
  have bound : i < 6 := (List.getElem?_eq_some_iff.mp found).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · cases found
  · cases found
  · cases found
  · cases found
  · cases found
    exact ⟨rfl, rfl, rfl⟩
  · exact (other _ _ (Option.some.inj found)).elim

/-- A valid IPv4 report that agrees with or exceeds the current limit is
accepted as an input with no reduction. -/
theorem nonreducing_ipv4_mtu_reports_are_ignored (mtu : Nat)
    (amount : mtu = 1520 ∨ mtu = 1600) :
    let tr := pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu mtu), .user 23 .status]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = 1500 := by
  refine ⟨?_, ?_⟩
  · intro i t e found
    obtain ⟨rfl, rfl, rfl⟩ := pathNoticeIndex _ _ (by intro _ _ impossible; cases impossible) found
    dsimp only
    have ignored : (pathNoticeWithMtu mtu).pathMtuFeedback agreed (proj pathFeedbackFlight)
        (pathLimit exWireConfig (proj pathFeedbackFlight)) = none := by
      rcases amount with rfl | rfl <;> decide +kernel
    rw [show (pathFeedbackFlight ++ [Entry.icmp 22 (pathNoticeWithMtu mtu),
      .user 23 .status]).take 4 = pathFeedbackFlight from rfl,
    show exWireConfig.pathVersion (if (pathNoticeWithMtu mtu).ipv6 = true then .v6 else .v4) =
        exWireConfig from rfl, ignored]
    intro next limit contradict
    cases contradict
  · rcases amount with rfl | rfl <;> decide +kernel

/-- An ignored IPv4 report cannot justify a reduction, even to a different
value that would itself be within the normal MTU bounds. -/
theorem nonreducing_ipv4_mtu_report_does_not_authorize_reduction :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu 1600), .wire (.pathMtuReduced 22 900)]) := by
  intro ok
  -- Name the trace, so reading `ok` at entry 4 evaluates nothing.
  generalize trace : pathFeedbackFlight ++
    [Entry.icmp 22 (pathNoticeWithMtu 1600), .wire (.pathMtuReduced 22 900)] = tr at ok
  have reaction := ok 4 22 (pathNoticeWithMtu 1600) (trace ▸ pathFeedbackFlight_next _ _)
  dsimp only at reaction
  have ignored : (pathNoticeWithMtu 1600).pathMtuFeedback agreed (proj pathFeedbackFlight)
      (pathLimit exWireConfig (proj pathFeedbackFlight)) = none := by decide +kernel
  rw [show tr.take 4 = pathFeedbackFlight by rw [← trace]; rfl,
      show exWireConfig.pathVersion (if (pathNoticeWithMtu 1600).ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, ignored] at reaction
  subst trace
  exact reaction 22 900 rfl

private theorem legacyPathNoticeRead :
    (pathNoticeWithMtu 0).pathMtuFeedback agreed (proj pathFeedbackFlight)
      (pathLimit exWireConfig (proj pathFeedbackFlight)) = some (.legacy 1500 false) := by
  decide +kernel

/-- A zero report allows different safe reductions rather than requiring a
particular plateau. -/
theorem legacy_ipv4_mtu_allows_different_reductions (limit : Nat) (floor : 48 ≤ limit) (lower : limit < 1500) :
    let tr := pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu 0), .wire (.pathMtuReduced 22 limit)]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = limit := by
  refine ⟨?_, ?_⟩
  · intro i t e found
    obtain ⟨rfl, rfl, rfl⟩ := pathNoticeIndex _ _ (by intro _ _ impossible; cases impossible) found
    dsimp only
    rw [show (pathFeedbackFlight ++ [Entry.icmp 22 (pathNoticeWithMtu 0),
      .wire (.pathMtuReduced 22 limit)]).take 4 = pathFeedbackFlight from rfl,
    show exWireConfig.pathVersion (if (pathNoticeWithMtu 0).ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, legacyPathNoticeRead]
    exact Or.inl ⟨limit, floor, lower, rfl⟩
  · change min 1500 limit = limit
    exact Nat.min_eq_right (Nat.le_of_lt lower)

/-- A legacy report cannot justify going below 68 IPv4 octets or keeping
the same limit under a reduction record. -/
theorem legacy_ipv4_mtu_rejects_unsafe_reductions (limit : Nat)
    (outOfRange : limit < 48 ∨ 1500 ≤ limit) :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu 0), .wire (.pathMtuReduced 22 limit)]) := by
  intro ok
  -- Name the trace, so reading `ok` at entry 4 evaluates nothing.
  generalize trace : pathFeedbackFlight ++
    [Entry.icmp 22 (pathNoticeWithMtu 0), .wire (.pathMtuReduced 22 limit)] = tr at ok
  have reaction := ok 4 22 (pathNoticeWithMtu 0) (trace ▸ pathFeedbackFlight_next _ _)
  dsimp only at reaction
  rw [show tr.take 4 = pathFeedbackFlight by rw [← trace]; rfl,
    show exWireConfig.pathVersion (if (pathNoticeWithMtu 0).ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, legacyPathNoticeRead] at reaction
  subst trace
  rcases reaction with ⟨chosen, floor, lower, record⟩ | ⟨below, _⟩
  · have same : limit = chosen := by
      change some (Entry.wire (.pathMtuReduced 22 limit)) =
        some (Entry.wire (.pathMtuReduced 22 chosen)) at record
      cases record
      rfl
    omega
  · cases below

#print axioms nonreducing_ipv4_mtu_reports_are_ignored
#print axioms nonreducing_ipv4_mtu_report_does_not_authorize_reduction
#print axioms legacy_ipv4_mtu_allows_different_reductions
#print axioms legacy_ipv4_mtu_rejects_unsafe_reductions


/-! ### The TSval of a reset (RFC 7323 §5.2, §5.4)

Inside a connection using Timestamps a reset carries the timestamp clock as
every other segment does; TSval 0 is allowed on the reset that closes the
connection and while no Timestamps are in use. `exWireConfig`'s clock reads `t`
at time `t`. -/

/-- The Timestamps handshake of `f1NegTsTr`: SYN, SYN,ACK and ACK, all with
Timestamps (`agreedTs`). -/
private def rstTsPre : List Event :=
  [.sent f1TsSyn, .received f1TsSynAck, .sent f1TsAck]

/-- A SYN with Timestamps <77, 11> in the window of the ESTABLISHED connection:
it closes with a reset (`rstClose`, RFC 9293 §3.10.7.4 fourth check). -/
private def rstTsCloseRx : Rx :=
  mkRx 40 5001 0 fSyn 5001 (action := .rstClose) (opts := [.timestamps 77 11])

/-- `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` with Timestamps <0, 77>. -/
private def rstTsCloseTx : Tx :=
  mkTx 41 0 5002 (fRst + fAck) (window := 0) (opts := [.timestamps 0 77])

/-- **Positive, the closing reset:** with Timestamps in use, the reset that
closes the connection may carry TSval 0. -/
theorem rst_tsval_zero_closing_pos :
    SendRules net exWireConfig agreedTs (rstTsPre ++ [.received rstTsCloseRx]) rstTsCloseTx := by
  have h1 : rstTsCloseTx.loc.held = fun _ => false := rfl
  have h2 : rstTsCloseTx.seg.sackValues = [] := rfl
  have h4 : owedReplies agreedTs (rstTsPre ++ [.received rstTsCloseRx]) =
      [.rst rstTsCloseRx.seg] := by
    decide +kernel
  have h3 : rstTsCloseTx.seg.tsValues = [(0, 77)] := rfl
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals first
    | decide +kernel
    | (intro q hq
       rw [List.mem_singleton] at hq
       subst hq
       exact ⟨Or.inr ⟨rfl, Or.inr (Or.inl (by decide +kernel)), rfl⟩,
         fun _ => Or.inr ⟨rfl, by decide +kernel⟩⟩)

/-- ESTABLISHED, this side's own reset `<SEQ=SND.NXT><CTL=RST>` (ABORT, §3.10.5)
at 30 ms with Timestamps <`v`, 0>. -/
private def rstTsInsideTx (v : UInt32) : Tx :=
  mkTx 30 1001 0 fRst (window := 0) (opts := [.timestamps v 0])

/-- **Negative, inside a connection using Timestamps:** the reset with TSval 0
while the clock reads 30 breaks `SendRules`. -/
theorem rst_tsval_zero_inside_neg :
    ¬ SendRules net exWireConfig agreedTs rstTsPre (rstTsInsideTx 0) := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hts, -⟩ := h
  have h3 : (rstTsInsideTx 0).seg.tsValues = [(0, 0)] := rfl
  rcases (hts (0, 0) (by rw [h3]; exact List.mem_singleton_self _)).1 with clock | ⟨-, outside, -⟩
  · revert clock; decide +kernel
  · revert outside; decide +kernel

/-- **Positive, inside a connection using Timestamps:** the same reset with the
clock's value, TSval 30, meets `SendRules`. -/
theorem rst_tsval_clock_inside_pos :
    SendRules net exWireConfig agreedTs rstTsPre (rstTsInsideTx 30) := by
  have h1 : (rstTsInsideTx 30).loc.held = fun _ => false := rfl
  have h2 : (rstTsInsideTx 30).seg.sackValues = [] := rfl
  have h4 : owedReplies agreedTs rstTsPre = [] := by decide +kernel
  have h3 : (rstTsInsideTx 30).seg.tsValues = [(30, 0)] := rfl
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals first
    | decide +kernel
    | (intro q hq
       rw [List.mem_singleton] at hq
       subst hq
       exact ⟨Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel)⟩)

/-- ESTABLISHED without Timestamps (`v21EstabPre`, `agreed`): this side's own reset
at 20 ms with Timestamps <0, 0>. -/
private def rstNoTsTx : Tx :=
  mkTx 20 5001 0 fRst (window := 0) (opts := [.timestamps 0 0])

/-- **Positive, no Timestamps in use:** a connection that agreed no Timestamps may
send its reset with TSval 0. -/
theorem rst_tsval_zero_no_timestamps_pos :
    SendRules net exWireConfig agreed v21EstabPre rstNoTsTx := by
  have h1 : rstNoTsTx.loc.held = fun _ => false := rfl
  have h2 : rstNoTsTx.seg.sackValues = [] := rfl
  have h4 : owedReplies agreed v21EstabPre = [] := by decide +kernel
  have h3 : rstNoTsTx.seg.tsValues = [(0, 0)] := rfl
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals first
    | decide +kernel
    | (intro q hq
       rw [List.mem_singleton] at hq
       subst hq
       exact ⟨Or.inr ⟨rfl, Or.inr (Or.inr (by decide +kernel)), rfl⟩,
         fun h => absurd h (by decide +kernel)⟩)

#print axioms rst_tsval_zero_closing_pos
#print axioms rst_tsval_zero_inside_neg
#print axioms rst_tsval_clock_inside_pos
#print axioms rst_tsval_zero_no_timestamps_pos

/-! ## RFC 6298 §5.7: `lastSend` takes the re-initialised RTO

The run of `layers/tcp/tests/closing_syn_unacked.rs`
(`closing_ack_of_our_syn_after_short_syn_timeouts`): the peer's SYN at 0, our
SYN,ACK at 0, 1000 and 3000 (RTO 1000, 2000, 4000; both expiries happen with
an RTO under 3 s, so `shortSyn`), CLOSE at 3500 sends our FIN at ISS+1 with
the RTO at 4000, the peer's FIN at ACK = ISS at 3600, and the peer's ACK of our
SYN alone (ACK = ISS+1) at 3700. That ACK completes the handshake, the RTO is
re-initialised to 3000 (§5.7), and the FIN's retransmission is governed by it:
`lastSend` of ISS+1 is `(3500, 4000)` before the ACK and `(3500, 3000)` after,
so the native restart at 3700 + 3000 is no earlier than 3500 + 3000. A later
ACK that does not complete the handshake leaves it. -/

def s57PeerSyn : Rx := mkRx 0 5000 0 fSyn 5001
def s57SynAck (t : Nat) : Tx := mkTx t 1000 5001 fSynAck
def s57Fin : Tx := mkTx 3500 1001 5001 fAckFin
def s57PeerFin : Rx := mkRx 3600 5001 1000 fAckFin 5002
def s57FinAck : Tx := mkTx 3600 1002 5002 fAck
def s57PeerAck : Rx := mkRx 3700 5002 1001 fAck 5002
def s57PeerDup : Rx := mkRx 3800 5002 1001 fAck 5002

def s57Tr : List (Entry Unit) :=
  [.received s57PeerSyn (rMore),   -- 0
   .sent (s57SynAck 0) (sMore),     -- 1 (RTO 1000)
   .timerExpired 1000,              -- 2 (RTO 2000, short SYN timeout)
   .sent (s57SynAck 1000) (sMore),  -- 3
   .timerExpired 3000,              -- 4 (RTO 4000)
   .sent (s57SynAck 3000) (sMore),  -- 5
   .user 3500 .close,               -- 6
   .sent s57Fin (sMore),            -- 7 (our FIN at ISS+1, RTO 4000)
   .received s57PeerFin (rMore),    -- 8 (ACK = ISS: CLOSING)
   .sent s57FinAck (sMore),         -- 9
   .received s57PeerAck (rMore),    -- 10 (ACK = ISS+1: handshake completes)
   .received s57PeerDup (rMore)]    -- 11 (a later ACK)

/-- **§5.7 positive:** the ACK that completes the handshake re-initialises the
RTO to 3000 and our outstanding FIN's `lastSend` takes it, keeping the send
time; the native timer restart 3700 + 3000 is no earlier. -/
theorem s57_lastSend_reinit :
    synRtoReinit rtoStd agreed (s57Tr.take 10) (.received s57PeerAck (rMore)) = true ∧
    (rtoAfter rtoStd agreed (s57Tr.take 11)).rto = 3000 ∧
    lastSend rtoStd agreed (s57Tr.take 11) 1001 = some (3500, 3000) ∧
    (3500 : Rat) + 3000 ≤ 3700 + 3000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **§5.7 negative:** before the completing ACK the FIN's `lastSend` carries the
RTO at its transmission (4000), and an ACK that does not complete the
handshake (the peer's FIN at ACK = ISS, the later ACK) does not re-initialise
anything. -/
theorem s57_lastSend_no_reinit :
    lastSend rtoStd agreed (s57Tr.take 10) 1001 = some (3500, 4000) ∧
    synRtoReinit rtoStd agreed (s57Tr.take 8) (.received s57PeerFin (rMore)) = false ∧
    synRtoReinit rtoStd agreed (s57Tr.take 11) (.received s57PeerDup (rMore)) = false ∧
    lastSend rtoStd agreed s57Tr 1001 = some (3500, 3000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms s57_lastSend_reinit
#print axioms s57_lastSend_no_reinit

end TcpProtoSpec.TcpAuditR3Witnesses
