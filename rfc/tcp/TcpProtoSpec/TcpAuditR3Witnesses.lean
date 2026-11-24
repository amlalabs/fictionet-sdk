import TcpProtoSpec.Endpoint
import TcpProtoSpec.Decide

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
  r1Syn := .count 3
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
  timestampsForNew := false

def sMore (addr : AddressesRoutes.Address := addr1) : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none, rcvBuff := 65535, rcvUser := 0, localAddress := addr }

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
    loc := { rcvWnd := window.toNat, mmsS := 1500, ipOptionSize := 0,
             sndUp := sndUp, held := fun _ => false } }

def mkRx (t : Nat) (seq ack : UInt32) (flags : Nat) (rcvNxt : UInt32)
    (data : Bytes := []) (window : UInt16 := 65535) (urgent : UInt16 := 0)
    (opts : List TcpOption := []) (ce : Bool := false) (ceHonored : Bool := false)
    (action : RxAction := .process) (verdict : PawsVerdict := .accept)
    (inWindow : Bool := true) (tsVal : Option UInt32 := none)
    (queued : List UInt32 := []) (returnRoute : Option (List Nat) := none) : Rx :=
  { t := t, bytes := [],
    arrival :=
      { segment := mkSeg rp lp seq ack flags window urgent opts data,
        ce := ce, returnRoute := returnRoute },
    d :=
      { rcvNxt := rcvNxt, rcvWnd := 65535, inWindow := inWindow, tsVal := tsVal,
        invalidate := false, verdict := verdict, action := action,
        ceHonored := ceHonored, queued := queued } }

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
    SendRules exWireConfig agreed (proj r3c2Pre) r3c2UrgAck := by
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
        by decide +kernel, 0, openSyn, sMore, by omega, rfl, by decide +kernel,
        ⟨1000, by decide +kernel⟩, rfl, .inl ?_⟩
      intro j hj _ _ _ _ _
      have : j < 1 := hj
      omega
    · refine ⟨6, r3c4AckUrg, rMore, by omega, rfl, by decide +kernel,
        by decide +kernel, 5, r3c4D1, sMore, by omega, rfl, by decide +kernel,
        ⟨1001, by decide +kernel⟩, rfl, .inl ?_⟩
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
    intro i j s n x m hij _ hs hx _ _ _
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
  · -- Clause 2: no .sent during lossEpisode
    intro i j s n x m e _ hs _ _ he
    have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hs).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c6PosTr] at hs; try cases hs)
    all_goals (change none = some e at he; cases he)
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
    dsimp only
    intro i t y hi _ h2
    have hlt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c6PosTr] at hi; try cases hi)
    have hep : lossEpisode agreed (r3c6PosTr.take 5) = (none, none) := rfl
    rw [hep] at h2
    rcases h2 with ⟨h1, _⟩ | ⟨_, w, hw, _⟩
    · cases h1
    · cases hw

def r3c6NegTr : List (Entry Unit) :=
  [.sent openSyn (sMore),         -- 0
   .received peerSynAck (rMore),  -- 1
   .sent synAckAck (sMore),       -- 2
   .congestion 11 r3c6CwndInit,   -- 3
   .sent r3c6D1 (sMore),          -- 4 (window 1: [1001, 1005))
   .lossDetected 20 1001,         -- 5
   .congestion 20 r3c6CwndRed,    -- 6 (cwnd = 2920 > 1460)
   .received r3c6Ack1 (rMore),    -- 7 (repairs episode 1 at R = 1005; next window [1005, 1009))
   .congestion 30 r3c6CwndRed,    -- 8
   .sent r3c6D2 (sMore),          -- 9 (window 2: [1005, 1009))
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
    h.2.2.2.2.2 10 40 1005 rfl (by decide +kernel) hcond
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
  [.sent openSyn (sMore),       -- 0
   .received peerSynAck (rMore),-- 1
   .sent synAckAck (sMore),     -- 2
   .congestion 11 r3c7Cwnd10,   -- 3
   .sent r3c7D1 (sMore),        -- 4
   .received r3c7Dup1 (rMore),  -- 5
   .received r3c7Dup2 (rMore),  -- 6
   .received r3c7Dup3 (rMore),  -- 7
   .congestion 22 r3c7CwndFR,   -- 8 (enters fast recovery: inRecovery = true, dupAcks = 3)
   .timerExpired 1020,          -- 9 (resets inRecovery = false, dupAcks = 0)
   .congestion 1020 r3c7CwndTO] -- 10 (cwnd = 1*smss, ssthresh = 10*smss)

def r3c7PosPre : List (Entry Unit) := r3c7AfterTo ++ [.received r3c7AckAdv (rMore)]

/-- **R3-C7 Positive:** After entering fast recovery and hitting `.timerExpired`, `inRecovery`
resets to `false` and `dupAcks` resets to `0`, and slow-start growth `cwnd = smss → 2 * smss` on
the next advancing ACK satisfies `CongestionStepOk`. -/
theorem r3_c7_pos :
    inRecovery agreed (r3c7AfterTo.take 9) = true ∧
    inRecovery agreed r3c7AfterTo = false ∧
    dupAcks agreed r3c7AfterTo = 0 ∧
    CongestionStepOk agreed r3c7PosPre (congestionNow r3c7PosPre) r3c7CwndSS := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hpc : congestionNow r3c7PosPre = some r3c7CwndTO := rfl
  have hlt : lastTrigger r3c7PosPre = some (11, .received r3c7AckAdv rMore) := rfl
  unfold CongestionStepOk
  rw [hpc, hlt]
  dsimp only
  decide +kernel

/-- **R3-C7 Negative (a):** Jumping `cwnd` from `1 * smss` straight to `ssthresh = 10 * smss`
on the advancing ACK after `.timerExpired` during fast recovery violates `CongestionStepOk`. -/
theorem r3_c7_neg_jump :
    ¬ CongestionStepOk agreed r3c7PosPre (congestionNow r3c7PosPre) r3c7CwndJump := by
  have hpc : congestionNow r3c7PosPre = some r3c7CwndTO := rfl
  have hlt : lastTrigger r3c7PosPre = some (11, .received r3c7AckAdv rMore) := rfl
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
    intro i x m hi _ _ hecn c _ _ j s n hj hs _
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
    intro i x m hi _ _ hecn c _ _ k t hk htk _
    have hlti : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r3c8PosTr] at hi; try cases hi)
    · exact absurd hecn (by decide +kernel)
    · have hltk : k < 8 := (List.getElem?_eq_some_iff.1 htk).1
      rcases (show k = 6 ∨ k = 7 by omega) with rfl | rfl <;>
        (dsimp only [r3c8PosTr] at htk; try cases htk)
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
    h.1 5 r3c8EceAll rMore rfl rfl rfl (by decide +kernel) r3c3CwndOne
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
    ⟨j, hj, _, hjt, _⟩ | ⟨j, hj, _, hjt⟩ <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> try cases hjt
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
    · exact Or.inr ⟨60, 1000, by decide +kernel, by decide +kernel, fun _ =>
        ⟨7, .timerExpired 1100, by omega, rfl, by decide, trivial,
          fun j hj1 hj2 => by rw [hlen8] at hj2; omega⟩⟩
    · exact Or.inr ⟨60, 1000, by decide +kernel, by decide +kernel, fun _ =>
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
   .timerExpired 1000,            -- 7
   .sent r3m5RetxEarly (sMore)]   -- 8 (retransmit prematurely at t = 1000 < 0 + 6000)

/-- **R3-M5 Negative:** After `RTO` grows from `1000` to `6000` via an `.rtt` sample,
retransmitting `1003` prematurely at `t = 1000` violates `RetransmitTimingOk`. -/
theorem r3_m5_neg :
    lastSend rtoStd agreed (r3m5NegTr.take 8) 1003 = some (0, 6000) ∧
    ¬ RetransmitTimingOk rtoStd agreed r3m5NegTr := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have h1 := h (r3m5NegTr.take 8, .sent r3m5RetxEarly (sMore)) (mem_prefixes_last _ _)
  rcases h1 (by decide +kernel) 1003 (by decide +kernel) with ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (r3m5NegTr.take 8) 1003 = some (0, 6000) := by decide +kernel
    rw [hls'] at hls
    cases hls
    revert hle
    decide +kernel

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
  intro i t hi _ _ _ y hout _ _ _ _
  have hlt : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> try cases hi
  have hnone : earliestOutstanding agreed (proj (r3m7PosKeepAliveTr.take 4)) = none := by decide +kernel
  rw [hnone] at hout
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
  intro i j x m z n y hij hx hz _ _ _ hoz hreach hnoAns _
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
    h 2 200000 rfl (by omega) 200000 rfl 1000 (by decide +kernel) (.elapsed 180000)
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
  intro i j x m z n y hij hx hz _ _ _ hoz hreach _ _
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
      (by decide +kernel) (by decide +kernel)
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
   .negativeAdvice 3100,                    -- 4
   .sent m3Retx1 (sMore)]                   -- 5 (missing report)

def m3NegReportBeforeR1Tr : List (Entry Unit) :=
  [.sent openSyn (sMore),                   -- 0
   .received peerSynAck (rMore),            -- 1
   .sent synAckAck (sMore),                 -- 2
   .sent m3Data (sMore),                    -- 3 (t = 100)
   .report 500 .excessiveRetransmission,    -- 4 (t = 500: 400 ms < R1 = 3000 ms!)
   .negativeAdvice 3100,                    -- 5
   .sent m3Retx1 (sMore)]                   -- 6 (t = 3100: R1 reached, no post-R1 report)

/-- **2G M3 Positive:** Two consecutive retransmissions past R1 in the same stall,
each preceded by fresh `.negativeAdvice` and sharing a single `.report _ .excessiveRetransmission`
from the start of the stall (once R1 is reached), satisfy the split `R1Ok`. -/
theorem m3_r1_split_pos : R1Ok ecfgM3 agreed m3PosTr := by
  intro i j x m z n y hij hx hz hsx hox hsz hoz hreach _ hmid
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
    refine ⟨⟨4, 3100, by omega, by omega, rfl⟩, fun _ => ⟨5, 3100, ?_, by decide +kernel, rfl⟩⟩
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r mr hl1 hl2 hr => ?_⟩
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
    refine ⟨⟨7, 7100, by omega, by omega, rfl⟩, fun _ => ⟨5, 3100, ?_, by decide +kernel, rfl⟩⟩
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r mr hl1 hl2 hr => ?_⟩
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
      (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 => by omega)).1
  omega

/-- **2G M3 Negative (b):** Omitting `.report _ .excessiveRetransmission` entirely
when `reportsOn = true` violates `R1Ok`. -/
theorem m3_r1_split_neg_no_report : ¬ R1Ok ecfgM3 agreed m3NegNoReportTr := by
  intro h
  obtain ⟨k, t, hstall, _, hrep⟩ :=
    (h 3 5 m3Data sMore m3Retx1 sMore 1001 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 w o hk => by
        rcases (show k = 4 by omega) with rfl; cases hk)).2 (by decide +kernel)
  have hlt : k < 5 := hstall.1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> cases hrep

/-- **2G M3 Negative (c):** Emitting `.report _ .excessiveRetransmission` before R1
is reached (`t = 500`, only 400 ms after `t = 100` vs `R1 = 3000 ms`) and none after
violates `R1Ok` (RFC 9293 §3.8.3 (e): "when R1 is reached and before R2"). -/
theorem m3_r1_split_neg_report_before_r1 : ¬ R1Ok ecfgM3 agreed m3NegReportBeforeR1Tr := by
  intro h
  obtain ⟨k, t, hstall, hreachk, hrep⟩ :=
    (h 3 6 m3Data sMore m3Retx1 sMore 1001 (by omega) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun k hk1 hk2 w o hk => by
        rcases (show k = 4 ∨ k = 5 by omega) with rfl | rfl <;> cases hk)).2 (by decide +kernel)
  have hlt : k < 6 := hstall.1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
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
  · -- Clause 2
    intro i j s n x m e hij hs hr hss hep hocc
    have hlti : i < 11 := (List.getElem?_eq_some_iff.1 hs).1
    have hltj : j < 11 := (List.getElem?_eq_some_iff.1 hr).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hs; try cases hs) <;>
      try (change none = some e at hep; cases hep)
    rcases (show j = 8 ∨ j = 9 ∨ j = 10 by omega) with rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hr; try cases hr)
    have heq : e = { recover := 1005, flight := 4, segments := 1 } := by
      have h7 : (lossEpisode agreed (i29Pos1Tr.take 7)).1 = some { recover := 1005, flight := 4, segments := 1 } := rfl
      rw [h7] at hep; exact Option.some.inj hep.symm
    subst heq
    decide +kernel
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
  · -- Clause 6
    dsimp only
    intro i t y hi _ h2
    have hlt : i < 11 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [i29Pos1Tr] at hi; try cases hi)
    have hep : lossEpisode agreed (i29Pos1Tr.take 5) = (none, none) := rfl
    rw [hep] at h2
    rcases h2 with ⟨h1, _⟩ | ⟨_, w, hw, _⟩
    · cases h1
    · cases hw

/-- **2G Item 29 Negative (a):** With `e.segments = 1`, sending 2 segments in one RTT
during recovery violates `LossRecoveryOk` Clause 2 (`2 > max (1 / 2) 1 = 1`). -/
theorem item29_loss_recovery_floor_neg_seg1 : ¬ LossRecoveryOk agreed i29Neg1Tr := by
  intro h
  have hcl := h.2.1 7 9 i29Retx1 sMore i29Ack1 rMore { recover := 1005, flight := 4, segments := 1 }
    (by omega) rfl rfl (by decide +kernel) rfl ⟨1001, by decide +kernel, by decide +kernel, by decide +kernel⟩
  revert hcl
  decide +kernel

/-- **2G Item 29 Negative (b):** With `e.segments = 4`, sending 3 segments in one RTT
during recovery violates `LossRecoveryOk` Clause 2 (`3 > max (4 / 2) 1 = 2`). -/
theorem item29_loss_recovery_floor_neg_seg4 : ¬ LossRecoveryOk agreed i29Neg4Tr := by
  intro h
  have hcl := h.2.1 10 13 i29Retx1 sMore i29Ack4 rMore { recover := 1017, flight := 16, segments := 4 }
    (by omega) rfl rfl (by decide +kernel) rfl ⟨1001, by decide +kernel, by decide +kernel, by decide +kernel⟩
  revert hcl
  decide +kernel

/-! ## Axiom Verification -/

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

end TcpProtoSpec.TcpAuditR3Witnesses
