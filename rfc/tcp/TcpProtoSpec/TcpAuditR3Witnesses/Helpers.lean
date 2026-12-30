import TcpProtoSpec.Endpoint
import TcpProtoSpec.Decide
import TcpProtoSpec.Lookup
import TcpProtoSpec.WireRoundTrip

/-!
# TCP spec: positive and negative witnesses

Self-contained positive (RFC-valid scenario satisfying the rule) and
negative (RFC-violating scenario proved `¬ SpecRule ...`) witnesses, one
section per rule.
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
  { localAddress := addr, ipOptions := [], diffserv := 0 }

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

/-- An ICMP error of type `typ` and code `code` quoting a TCP header whose
sequence number is `quotedSeq` (no quote when `none`), with a 20-octet IPv4
or 40-octet IPv6 quoted header between hosts 1 and 2. -/
def mkIcmp (ipv6 : Bool) (typ code : Nat) (quotedSeq : Option UInt32) : IcmpError Unit :=
  { ipv6 := ipv6
    messageLength := 8
    type := typ
    code := code
    rest := [0, 0, 0, 0]
    protocol := 6
    quotedSource := if ipv6 then .v6 1 else .v4 0x0A000001
    quotedDestination := if ipv6 then .v6 2 else .v4 0x0A000002
    quotedTotalLength := if ipv6 then 0 else 40
    quotedHeaderLength := if ipv6 then 0 else 20
    quoted := match quotedSeq with
      | some sq => [0, 0, 0, 0] ++ beBytes 4 sq.toNat
      | none => []
    message := () }

namespace PrivateHelpers

theorem inRange32_some {lo : UInt32} {n : Nat} {y : UInt32}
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

theorem forall_occupies (s : Segment) (P : UInt32 → Prop)
    (h : ∀ k < s.segLen, P (s.header.seq + UInt32.ofNat k)) :
    ∀ y, occupies s y = true → P y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := inRange32_some hy
  exact h k hk

theorem not_outstanding_of_eq (st : SndState) (h : st.una = st.nxt) (y : UInt32) :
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

theorem not_outstanding_of_none (st : SndState) (h : st.iss = none) (y : UInt32) :
    outstanding st y = false := by
  simp [outstanding, h]

theorem retransmits_none (a : Agreed) (p : List Event) (s : Segment)
    (h : (sndState a p).iss = none ∨ (sndState a p).una = (sndState a p).nxt) (y : UInt32) :
    retransmits a p s y = false := by
  unfold retransmits
  rcases h with h | h
  · rw [not_outstanding_of_none _ h]; simp
  · rw [not_outstanding_of_eq _ h]; simp

theorem prefixesAux_append {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

theorem mem_prefixes_last {α : Type} (l : List α) (e : α) :
    (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_append]

theorem lt32_of_toNat {a b : UInt32} (h1 : a.toNat < b.toNat)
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


end PrivateHelpers

end TcpProtoSpec.TcpAuditR3Witnesses
