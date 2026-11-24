import RfcFormIpHost

/-!
# Round-3 RFC Audit Positive & Negative Witnesses (`RfcFormIpHost`)

For every Round-3 audit finding residing in `RfcFormIpHost.lean` (`R3-C1`, `R3-C2`,
`R3-C3`, `R3-C4`, `R3-C5`, `R3-C6`, `R3-C8`, `R3-M2`, `R3-M6`, `R3-m4`), this
module provides:
* a **positive witness** (a concrete valid RFC scenario proved to satisfy `Step`
  / `whole`, ruling out deadlock or unsatisfiability), and
* a **negative witness** (a concrete RFC-violating scenario matching the
  auditor's counterexample proved to be rejected, ruling out vacuity).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole

/-! ## Shared concrete addresses, host configuration, choices, and helpers -/

def hostIp4 : List UInt8 := [192, 0, 2, 2]
def peerIp4 : List UInt8 := [192, 0, 2, 1]
def dirBcast4 : List UInt8 := [192, 0, 2, 255]
def offLink4 : List UInt8 := [198, 51, 100, 1]

def hostIp6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
def peerIp6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def offLink6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def unspecIp6 : List UInt8 := List.replicate 16 0
def solicitedHost6 : List UInt8 := [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, 0, 0, 2]
def allNodes1 : List UInt8 := [0xff, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def allNodes2 : List UInt8 := [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def testCfg : HostConfig where
  local4 := fun a => a == hostIp4
  broadcast4 := fun a => a == dirBcast4
  groups4 := fun a => a == [224, 0, 0, 1]
  own6 := fun a => a == hostIp6
  anycast6 := fun _ => false
  groups6 := fun a => a == allNodes1 || a == allNodes2 || a == solicitedHost6
  upper4 := fun n => n == 17 || n == 6
  upper6 := fun n => n == 17 || n == 6
  upperHeader := fun n => if n == 58 then 4 else if n == 17 then 8 else if n == 6 then 20 else 0
  knownOption6 := fun _ => false
  mask4 := fun _ => 0xFFFFFF00#32
  onLink6 := fun a => a.take 8 == hostIp6.take 8
  gateways4 := []
  gateways6 := []
  mtu4 := 1500
  mtu6 := 1280
  emtu4 := 1500
  emtu6 := 1500
  timeout4 := 60000
  mdl := 120000
  defaultTtl := 64
  defaultHopLimit := 64
  unreachable6 := true
  discover4 := true
  discover6 := true

def testCh : Choices where
  timestamps := false
  recognizes6 := fun _ => false
  burst := 10
  perSecond := 10

def testChRec135 : Choices where
  timestamps := false
  recognizes6 := fun n => n == 135
  burst := 10
  perSecond := 10

def initPaths : HostPaths := ⟨[], [], [], []⟩

def initState : State := ⟨initPaths, [], [], [], [], [], [], [], none⟩

def dummyFrame : StackBoundary.Frame := ⟨peerIp4, [1, 2, 3, 4], 0⟩

/-- Compute the ICMPv6 message with a valid RFC 4443 §2.3 checksum over its
IPv6 pseudo-header. -/
def withIcmp6Checksum (src dst msg : List UInt8) : List UInt8 :=
  (withChecksum (pseudoHeader6 (addr6 src) (addr6 dst) msg.length nhIcmpv6 ++ msg) 42).drop 40

/-- Helper: `SpecDest` for `hostIp4` under `testCfg`. -/
private theorem specDest_hostIp4 : SpecDest testCfg false hostIp4 (some hostIp4) := by
  unfold SpecDest
  have hbg : (broadcastTo4 testCfg hostIp4 || multicast4 hostIp4) = false := by
    unfold testCfg hostIp4; decide +kernel
  simp only [Bool.false_eq_true, ↓reduceIte, hbg]

/-- Helper: `InterfaceAddresses` for IPv4 under `testCfg`. -/
private theorem ifaceAddrs4 : InterfaceAddresses testCfg false [hostIp4] := by
  intro a
  simp only [List.mem_singleton, Bool.false_eq_true, ↓reduceIte, testCfg, beq_iff_eq]

/-- Helper: `CacheAfterSend` holds with `st' = st` whenever `direct = true`. -/
private theorem cacheAfterSend_direct (cfg : HostConfig) (st : HostPaths) (k : PathKey)
    (hop : List UInt8) (hd : direct cfg k.ipv6 k.source k.destination = true) :
    CacheAfterSend cfg st k hop st :=
  ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun h => by rw [hd] at h; cases h⟩

/-- Helper: `beNat (hdr ++ body) i n = beNat hdr i n` whenever `i + n ≤ hdr.length`. -/
private theorem beNat_append_left (hdr body : List UInt8) (i n : Nat)
    (h : i + n ≤ hdr.length) :
    beNat (hdr ++ body) i n = beNat hdr i n := by
  have hfold : ∀ (l : List Nat) (acc : Nat), (∀ k ∈ l, i + k < hdr.length) →
      l.foldl (fun a k => a * 256 + byteAt (hdr ++ body) (i + k)) acc =
      l.foldl (fun a k => a * 256 + byteAt hdr (i + k)) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons k ks ih =>
      intro acc hk
      simp only [List.foldl_cons]
      have hk0 : i + k < hdr.length := hk k List.mem_cons_self
      have hb : byteAt (hdr ++ body) (i + k) = byteAt hdr (i + k) := by
        unfold byteAt; rw [List.getElem?_append_left hk0]
      rw [hb]
      exact ih _ (fun m hm => hk m (List.mem_cons_of_mem _ hm))
  unfold beNat
  exact hfold (List.range n) 0 (fun k hk => by rw [List.mem_range] at hk; omega)

/-- Helper: `Reassembles` for two contiguous 8-byte IP fragments `[g0, g1]` covering 16 bytes. -/
private theorem reassembles_two_8 (g0 g1 : Fragment) (body : List UInt8)
    (hlen : body.length = 16)
    (h0s : g0.start = 0) (h0b : g0.bytes = body.take 8)
    (h1s : g1.start = 8) (h1b : g1.bytes = body.drop 8) :
    Reassembles [g0, g1] 16 body := by
  refine ⟨hlen, fun pos byte hget => ?_⟩
  by_cases h8 : pos < 8
  · refine ⟨g0, by simp, ?_⟩
    unfold Fragment.byteAt
    rw [h0s, h0b, Nat.sub_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    rw [List.getElem?_take_of_lt h8]
    exact hget
  · refine ⟨g1, by simp, ?_⟩
    unfold Fragment.byteAt
    rw [h1s, h1b]
    have hge8 : 8 ≤ pos := by omega
    simp only [hge8, ↓reduceIte]
    rw [List.getElem?_drop, Nat.add_sub_cancel' hge8]
    exact hget

/-- Helper: `Complete` for two contiguous 8-byte fragments covering 16 bytes. -/
private theorem complete_two_8 (g0 g1 : Fragment)
    (h0s : g0.start = 0) (h0f : g0.finish = 8)
    (h1s : g1.start = 8) (h1f : g1.finish = 16) :
    Complete [g0, g1] (some 16) := by
  refine ⟨16, rfl, fun pos hpos => ?_⟩
  by_cases h8 : pos < 8
  · exact ⟨g0, by simp, by omega, by omega⟩
  · exact ⟨g1, by simp, by omega, by omega⟩

/-- Helper: `Ipv6Valid` for a plain extension-free IPv6 packet with `v6NextHeader b ≠ 0`. -/
private theorem ipv6Valid_plain (cfg : Ipv6Config) (b : Bytes) (nh : Nat)
    (hlen : b.length = 40 + v6PacketPayloadLength b)
    (hv6 : v6Version b = 6)
    (hnh0 : v6NextHeader b ≠ 0)
    (hwalk : ipv6Walk cfg b = { exts := [], soft := [], result := .ok (.upper nh 40) }) :
    Ipv6Valid cfg b := by
  have hearth : v6EarlyHbhError cfg b = none := by
    unfold v6EarlyHbhError
    simp [nhHopByHop, hnh0]
  intro e
  cases e <;> simp [Ipv6HasError, hlen, hv6, hearth, hwalk]

/-- Helper: `Ipv6Encodes` for a plain extension-free IPv6 packet with upper-layer
protocol `nh ∉ {0, 46, 50, 51}`. -/
private theorem ipv6Encodes_plain (cfg : Ipv6Config) (p : Ipv6Packet) (b : Bytes) (nh : Nat)
    (hvalid : Ipv6Valid cfg b)
    (hlen : b.length = 40 + v6PacketPayloadLength b)
    (hmean : ipv6Meaning cfg b = some p)
    (hexts : p.exts = [])
    (htail : p.tail = .upper nh 40)
    (hnh0 : v6NextHeader b ≠ 0)
    (hnh46 : nh ≠ 46) :
    Ipv6Encodes cfg p b := by
  have hj : v6JumboField b = none := by
    unfold v6JumboField
    simp [hnh0]
  refine ⟨hvalid, hlen, hmean, (fun h => absurd hj h),
    (fun off h => by rw [htail] at h; cases h; exact absurd rfl hnh46),
    (fun e he => by rw [hexts] at he; cases he),
    (fun off h => by rw [htail] at h; cases h),
    (fun off h => by rw [htail] at h; cases h),
    (fun e he => by rw [hexts] at he; cases he)⟩

/-- Helper: `Ipv4Valid` for a clean 20-byte-header datagram `hdr ++ body`. -/
private theorem ipv4Valid_hdr20 (hdr body : List UInt8) (orig : Bool)
    (hlen : hdr.length = 20)
    (hv : v4Version hdr = 4) (hihl : v4Ihl hdr = 5)
    (htl : v4TotalLength hdr = 20 + body.length)
    (hres : v4ReservedFlag hdr = false)
    (hfrag : v4MF hdr = false ∨ body.length % 8 = 0)
    (hck : ChecksumVerifies hdr) :
    Ipv4Valid (hdr ++ body) orig := by
  have hbyte : ∀ i, i < 20 → byteAt (hdr ++ body) i = byteAt hdr i := by
    intro i hi; unfold byteAt; rw [List.getElem?_append_left (by omega)]
  have h1 : v4Version (hdr ++ body) = 4 := by unfold v4Version; rw [hbyte 0 (by omega)]; exact hv
  have h2 : v4Ihl (hdr ++ body) = 5 := by unfold v4Ihl; rw [hbyte 0 (by omega)]; exact hihl
  have h3 : v4HeaderLen (hdr ++ body) = 20 := by unfold v4HeaderLen; rw [h2]
  have h4 : v4TotalLength (hdr ++ body) = 20 + body.length := by
    unfold v4TotalLength be16; rw [beNat_append_left hdr body 2 2 (by omega)]; exact htl
  have h5 : v4ReservedFlag (hdr ++ body) = false := by
    unfold v4ReservedFlag; rw [hbyte 6 (by omega)]; exact hres
  have hmf : v4MF (hdr ++ body) = v4MF hdr := by unfold v4MF; rw [hbyte 6 (by omega)]
  have htake : (hdr ++ body).take 20 = hdr := List.take_left' hlen
  have hopt : slice (hdr ++ body) 20 (20 - 20) = [] := by simp [slice]
  have hlenFull : (hdr ++ body).length = 20 + body.length := by simp [hlen]
  have hnoOpt : ∀ e, ¬ Ipv4OptionsError [] e orig true := by
    intro e
    simp [Ipv4OptionsError, frameIpv4Options]
  intro e
  cases e with
  | truncated => simp [Ipv4HasError, hlenFull, h2, h3, h4]
  | badVersion => simp [Ipv4HasError, h1]
  | badIhl => simp [Ipv4HasError, h2]
  | badChecksum => simp [Ipv4HasError, h3, htake, hck]
  | badTotalLength => simp [Ipv4HasError, h3, h4]
  | reservedFlag => simp [Ipv4HasError, h5]
  | fragmentMisaligned =>
    intro h
    rcases h with ⟨_, _, hmfT, hmod⟩
    rw [hmf] at hmfT
    rw [h3, h4, Nat.add_sub_cancel_left] at hmod
    rcases hfrag with hf | hm8
    · rw [hf] at hmfT; cases hmfT
    · exact hmod hm8
  | optionNoLength _ | optionBadLength _ | optionBadPointer _ | optionBadFlag _
  | optionNoRoom _ | optionDuplicate _ | twoSourceRoutes _ | nonzeroPadding _ =>
    intro h
    have ho := h.2
    rw [h3, hopt] at ho
    exact hnoOpt _ ho

/-- Helper: `ipv4Meaning` on a 20-byte header with no options and a given payload. -/
private theorem ipv4Meaning_hdr20 (hdr body : List UInt8) (orig : Bool) (ts : Bool)
    (hlen : hdr.length = 20)
    (hv : v4Version hdr = 4) (hihl : v4Ihl hdr = 5)
    (htl : v4TotalLength hdr = 20 + body.length) :
    ipv4Meaning (hdr ++ body) orig ts =
      some ⟨⟨BitVec.ofNat 4 5, BitVec.ofNat 8 (v4Tos hdr), BitVec.ofNat 16 (20 + body.length),
             BitVec.ofNat 16 (v4Identification hdr), v4ReservedFlag hdr, v4DF hdr, v4MF hdr,
             BitVec.ofNat 13 (v4FragmentOffset hdr), BitVec.ofNat 8 (v4Ttl hdr),
             BitVec.ofNat 8 (v4Protocol hdr), BitVec.ofNat 16 (v4Checksum hdr),
             BitVec.ofNat 32 (v4Src hdr), BitVec.ofNat 32 (v4Dst hdr), []⟩, body⟩ := by
  have hbyte : ∀ i, i < 20 → byteAt (hdr ++ body) i = byteAt hdr i := by
    intro i hi; unfold byteAt; rw [List.getElem?_append_left (by omega)]
  have _ : v4Version (hdr ++ body) = 4 := by unfold v4Version; rw [hbyte 0 (by omega)]; exact hv
  have h2 : v4Ihl (hdr ++ body) = 5 := by unfold v4Ihl; rw [hbyte 0 (by omega)]; exact hihl
  have h3 : v4HeaderLen (hdr ++ body) = 20 := by unfold v4HeaderLen; rw [h2]
  have h4 : v4TotalLength (hdr ++ body) = 20 + body.length := by
    unfold v4TotalLength be16; rw [beNat_append_left hdr body 2 2 (by omega)]; exact htl
  have h5 : v4Tos (hdr ++ body) = v4Tos hdr := by unfold v4Tos; rw [hbyte 1 (by omega)]
  have h6 : v4Identification (hdr ++ body) = v4Identification hdr := by
    unfold v4Identification be16; exact beNat_append_left hdr body 4 2 (by omega)
  have h7 : v4ReservedFlag (hdr ++ body) = v4ReservedFlag hdr := by
    unfold v4ReservedFlag; rw [hbyte 6 (by omega)]
  have h8 : v4DF (hdr ++ body) = v4DF hdr := by unfold v4DF; rw [hbyte 6 (by omega)]
  have h9 : v4MF (hdr ++ body) = v4MF hdr := by unfold v4MF; rw [hbyte 6 (by omega)]
  have h10 : v4FragmentOffset (hdr ++ body) = v4FragmentOffset hdr := by
    unfold v4FragmentOffset be16; rw [beNat_append_left hdr body 6 2 (by omega)]
  have h11 : v4Ttl (hdr ++ body) = v4Ttl hdr := by unfold v4Ttl; rw [hbyte 8 (by omega)]
  have h12 : v4Protocol (hdr ++ body) = v4Protocol hdr := by
    unfold v4Protocol; rw [hbyte 9 (by omega)]
  have h13 : v4Checksum (hdr ++ body) = v4Checksum hdr := by
    unfold v4Checksum be16; exact beNat_append_left hdr body 10 2 (by omega)
  have h14 : v4Src (hdr ++ body) = v4Src hdr := by
    unfold v4Src be32; exact beNat_append_left hdr body 12 4 (by omega)
  have h15 : v4Dst (hdr ++ body) = v4Dst hdr := by
    unfold v4Dst be32; exact beNat_append_left hdr body 16 4 (by omega)
  have hopt : slice (hdr ++ body) 20 (20 - 20) = [] := by simp [slice]
  have hslice : slice (hdr ++ body) 20 (20 + body.length - 20) = body := by
    unfold slice
    rw [Nat.add_sub_cancel_left, List.drop_left' hlen, List.take_length]
  have hlenFull : (hdr ++ body).length = 20 + body.length := by simp [hlen]
  unfold ipv4Meaning
  simp only [hlenFull, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    hopt, hslice, frameIpv4Options, interpretAll,
    Nat.le_refl, ge_iff_le, Nat.le_add_right, and_self, ↓reduceIte, List.map_nil]

/-- Helper: `Accepted4` for `hdr ++ body` with 20-byte header. -/
private theorem accepted4_hdr20 (cfg : HostConfig) (hdr body : List UInt8)
    (link : StackBoundary.LinkCast) (ts : Bool)
    (hlen : hdr.length = 20)
    (hv : v4Version hdr = 4) (hihl : v4Ihl hdr = 5)
    (htl : v4TotalLength hdr = 20 + body.length)
    (hmf : v4MF hdr = false) (hoff : v4FragmentOffset hdr = 0)
    (hck : ChecksumVerifies hdr)
    (haddr : Addressed4 cfg hdr link) :
    Accepted4 cfg (hdr ++ body) link ts := by
  have hbyte : ∀ i, i < 20 → byteAt (hdr ++ body) i = byteAt hdr i := by
    intro i hi; unfold byteAt; rw [List.getElem?_append_left (by omega)]
  have h1 : v4Version (hdr ++ body) = 4 := by unfold v4Version; rw [hbyte 0 (by omega)]; exact hv
  have h2 : v4Ihl (hdr ++ body) = 5 := by unfold v4Ihl; rw [hbyte 0 (by omega)]; exact hihl
  have h3 : v4HeaderLen (hdr ++ body) = 20 := by unfold v4HeaderLen; rw [h2]
  have h4 : v4TotalLength (hdr ++ body) = 20 + body.length := by
    unfold v4TotalLength be16; rw [beNat_append_left hdr body 2 2 (by omega)]; exact htl
  have h5 : v4MF (hdr ++ body) = false := by unfold v4MF; rw [hbyte 6 (by omega)]; exact hmf
  have h6 : v4FragmentOffset (hdr ++ body) = 0 := by
    unfold v4FragmentOffset be16; rw [beNat_append_left hdr body 6 2 (by omega)]; exact hoff
  have hhdr : header4 (hdr ++ body) = hdr := by
    unfold header4; rw [h2]; exact List.take_left' hlen
  have hsrc : source4 (hdr ++ body) = source4 hdr := by
    unfold source4 slice
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
  have hdst : destination4 (hdr ++ body) = destination4 hdr := by
    unfold destination4 slice
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
  refine ⟨?_, ⟨h5, h6⟩, ?_, ?_⟩
  · refine ⟨by simp [hlen], h1, by omega, by omega, by simp [hlen]; omega, by rw [hhdr]; exact hck⟩
  · unfold Addressed4 at haddr ⊢; rw [hsrc, hdst]; exact haddr
  · unfold Clean4 optionsFault4 routeOpen4
    rw [hhdr, List.drop_of_length_le (Nat.le_of_eq hlen)]
    simp [frameIpv4Options, optionFault, interpretAll]

/-! ## R3-C1: `Step.frag4` and `Step.frag6` `∨`/`∧` precedence -/

def udp16Payload : List UInt8 :=
  [0x13, 0x88, 0x00, 0x35, 0x00, 0x10, 0x00, 0x00, 1, 2, 3, 4, 5, 6, 7, 8]

/-- First IPv4 fragment of a 36-byte UDP datagram: Total Length 28, ID 42, MF=1, Offset=0, ECN=2. -/
def frag4aHdr : List UInt8 :=
  withChecksum [0x45, 0x02, 0, 28, 0, 42, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def frag4a : List UInt8 := frag4aHdr ++ udp16Payload.take 8

/-- Second IPv4 fragment of the same UDP datagram: Total Length 28, ID 42, MF=0, Offset=1, ECN=3. -/
def frag4bHdr : List UInt8 :=
  withChecksum [0x45, 0x03, 0, 28, 0, 42, 0x00, 1, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def frag4b : List UInt8 := frag4bHdr ++ udp16Payload.drop 8

/-- First IPv6 fragment of a UDP packet: Next Header 44 at offset 40, `field = 6`, M=1, Offset=0. -/
def frag6a : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [17, 0, 0, 1, 0, 0, 0, 7] ++ udp16Payload.take 8

def qWithOwed : State := { initState with owed := [dummyFrame] }

def r4a : Reassembly :=
  { first := 0
    fragments := [piece4 frag4a]
    last := none
    zero := zeroIf4 testCfg frag4a .unicast (piece4 frag4a)
    abandoned := false }

def q4aAfterOwed : State :=
  { qWithOwed with reasm := [(Host.key4 frag4a, r4a)] }

def r6a : Reassembly :=
  { first := 0
    fragments := [piece6 frag6a (limit6 frag6a) 40]
    last := none
    zero := zeroIf6 testCfg frag6a (limit6 frag6a) 40 6 false (piece6 frag6a (limit6 frag6a) 40)
    abandoned := false }

def q6aAfterOwed : State :=
  { qWithOwed with reasm := [(Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40), r6a)] }

/-- Positive witness 1 (R3-C1): a valid first IPv4 fragment transitions cleanly via
`Step.frag4`, storing the new reassembly entry and preserving `q.owed`. -/
theorem r3_c1_positive_frag4_first :
    Step testCfg testCh qWithOwed (.frag4 0 frag4a .unicast) q4aAfterOwed ∧
    q4aAfterOwed.owed = qWithOwed.owed := by
  refine ⟨?_, rfl⟩
  have hwf : WellFormed4 frag4a := by
    unfold WellFormed4 ChecksumVerifies frag4a frag4aHdr udp16Payload; decide +kernel
  have hcl : Clean4 frag4a testCh.timestampOption := by
    unfold Clean4 optionsFault4 routeOpen4 testCh frag4a frag4aHdr udp16Payload; decide +kernel
  have had : Addressed4 testCfg frag4a .unicast := by
    unfold Addressed4 testCfg frag4a frag4aHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  have hnw : ¬ Whole4 frag4a := by
    unfold Whole4 frag4a frag4aHdr udp16Payload; decide +kernel
  have hal : Aligned (piece4 frag4a) := by
    unfold Aligned piece4 frag4a frag4aHdr udp16Payload; decide +kernel
  have hm : (piece4 frag4a).more = true := by
    unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
  refine ⟨rfl, hwf, hcl, had, hnw, hal, r4a, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl rfl⟩
  simp [r4a, hm]

/-- Positive witness 2 (R3-C1): a valid first IPv6 fragment transitions cleanly via
`Step.frag6`, storing the new reassembly entry and preserving `q.owed`. -/
theorem r3_c1_positive_frag6_first :
    Step testCfg testCh qWithOwed (.frag6 0 frag6a false 40 6) q6aAfterOwed ∧
    q6aAfterOwed.owed = qWithOwed.owed := by
  refine ⟨?_, rfl⟩
  have hwf : WellFormed6 frag6a := by
    unfold WellFormed6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have had : Addressed6 testCfg frag6a := by
    unfold Addressed6 testCfg frag6a peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload
    decide +kernel
  have hwalk : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hq : Queueable testCfg frag6a (limit6 frag6a) 40 := by
    unfold Queueable Aligned testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hm : (piece6 frag6a (limit6 frag6a) 40).more = true := by
    unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  refine ⟨rfl, hwf, had, hwalk, hq, r6a, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl rfl⟩
  simp [r6a, hm]

/-- Negative witness 1 (R3-C1): on the exact same first IPv4 fragment from a state
with `owed = [dummyFrame]`, wiping `owed := []` or `reasm := []` is REJECTED by
`Step.frag4` (the parenthesized disjunction binds `q'` in both branches). -/
theorem r3_c1_negative_frag4_corrupt_state_rejected :
    ¬ Step testCfg testCh qWithOwed (.frag4 0 frag4a .unicast) { qWithOwed with owed := [] } ∧
    ¬ Step testCfg testCh qWithOwed (.frag4 0 frag4a .unicast) { qWithOwed with reasm := [] } := by
  constructor
  · rintro ⟨_, _, _, _, _, _, r', _, hq | ⟨_, hq⟩⟩
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
  · rintro ⟨_, _, _, _, _, _, r', _, hq | ⟨_, hq⟩⟩
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed] at hreasm
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed] at hreasm

/-- Negative witness 2 (R3-C1): on the exact same first IPv6 fragment from a state
with `owed = [dummyFrame]`, wiping `owed := []` or `reasm := []` is REJECTED by
`Step.frag6`. -/
theorem r3_c1_negative_frag6_corrupt_state_rejected :
    ¬ Step testCfg testCh qWithOwed (.frag6 0 frag6a false 40 6) { qWithOwed with owed := [] } ∧
    ¬ Step testCfg testCh qWithOwed (.frag6 0 frag6a false 40 6) { qWithOwed with reasm := [] } := by
  constructor
  · rintro ⟨_, _, _, _, _, r', _, hq | ⟨_, hq⟩⟩
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
  · rintro ⟨_, _, _, _, _, r', _, hq | ⟨_, hq⟩⟩
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed] at hreasm
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed] at hreasm

/-! ## R3-C2: `Step.frag6` requires `WellFormed6` and `walkFrom = .fragment` -/

def q6aInit : State :=
  { initState with reasm := [(Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40), r6a)] }

/-- Positive witness (R3-C2): a valid IPv6 fragment packet (Next Header = 44 at
offset 40, `field = 6`) satisfies `Step.frag6`. -/
theorem r3_c2_positive_valid_frag6 :
    Step testCfg testCh initState (.frag6 0 frag6a false 40 6) q6aInit := by
  have hwf : WellFormed6 frag6a := by
    unfold WellFormed6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have had : Addressed6 testCfg frag6a := by
    unfold Addressed6 testCfg frag6a peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload
    decide +kernel
  have hwalk : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hq : Queueable testCfg frag6a (limit6 frag6a) 40 := by
    unfold Queueable Aligned testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hm : (piece6 frag6a (limit6 frag6a) 40).more = true := by
    unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  refine ⟨rfl, hwf, had, hwalk, hq, r6a, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl rfl⟩
  simp [r6a, hm]

/-- Auditor's R3-C2 counterexample: an unfragmented IPv6 TCP packet (Next Header = 6)
with TCP destination port 80 (`0x0050`) at bytes 42–43. -/
def unfragTcp6 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 20, 6, 64] ++ peerIp6 ++ hostIp6 ++
    [0x30, 0x39, 0x00, 0x50, 0, 0, 0, 1, 0, 0, 0, 0, 0x50, 0x02, 0x10, 0x00, 0, 0, 0, 0]

/-- Negative witness (R3-C2): the unfragmented IPv6 TCP packet (dst port 80 = `0x0050`)
is REJECTED by `Step.frag6`. -/
theorem r3_c2_negative_unfrag_tcp6_rejected :
    ¬ ∃ q', Step testCfg testCh initState (.frag6 0 unfragTcp6 false 40 6) q' := by
  rintro ⟨q', _, _, _, hwalk, _⟩
  revert hwalk
  unfold testCfg unfragTcp6 peerIp6 hostIp6
  decide +kernel

/-! ## R3-C3: `completeReasm4` checksum recomputation & `≤ limit4 cfg` / `≤ 65535` -/

def q4aInit : State :=
  { initState with reasm := [(Host.key4 frag4a, r4a)] }

def r4ab : Reassembly :=
  { first := 0
    fragments := [piece4 frag4a, piece4 frag4b]
    last := some 16
    zero := zeroIf4 testCfg frag4a .unicast (piece4 frag4a)
    abandoned := false }

def q4abInit : State :=
  { initState with reasm := [(Host.key4 frag4a, r4ab)] }

def fullUdp4 : List UInt8 :=
  reassembledEcn4 (header4 frag4a) 16 3 ++ udp16Payload

/-- Positive witness (R3-C3): a concrete 2-fragment IPv4 UDP datagram (20 + 8 + 8 = 36
bytes) reassembles through `Step.frag4` → `Step.frag4` → `Step.completeReasm4`,
recomputing a valid IPv4 header checksum and delivering `.transport 17 d ≠ .none`. -/
theorem r3_c3_positive_2frag_udp4_complete :
    Step testCfg testCh initState (.frag4 0 frag4a .unicast) q4aInit ∧
    Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abInit ∧
    ChecksumVerifies (header4 fullUdp4) ∧
    ∃ d, Step testCfg testCh q4abInit
      (.completeReasm4 (Host.key4 frag4a) fullUdp4 .unicast (.transport 17 d)) initState ∧
      ((.transport 17 d : Upward) ≠ .none) := by
  have hzero4a : zeroIf4 testCfg frag4a .unicast (piece4 frag4a) =
      some (zero4of testCfg frag4a .unicast) := by
    have hs0 : (piece4 frag4a).start = 0 := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    simp [zeroIf4, hs0]
  have hstep1 : Step testCfg testCh initState (.frag4 0 frag4a .unicast) q4aInit := by
    have hwf : WellFormed4 frag4a := by
      unfold WellFormed4 ChecksumVerifies frag4a frag4aHdr udp16Payload; decide +kernel
    have hcl : Clean4 frag4a testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh frag4a frag4aHdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg frag4a .unicast := by
      unfold Addressed4 testCfg frag4a frag4aHdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 frag4a := by
      unfold Whole4 frag4a frag4aHdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 frag4a) := by
      unfold Aligned piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    have hm : (piece4 frag4a).more = true := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, hcl, had, hnw, hal, r4a, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl rfl⟩
    simp [r4a, hm]
  have hstep2 : Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abInit := by
    have hwf : WellFormed4 frag4b := by
      unfold WellFormed4 ChecksumVerifies frag4b frag4bHdr udp16Payload; decide +kernel
    have hcl : Clean4 frag4b testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh frag4b frag4bHdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg frag4b .unicast := by
      unfold Addressed4 testCfg frag4b frag4bHdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 frag4b := by
      unfold Whole4 frag4b frag4bHdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 frag4b) := by
      unfold Aligned piece4 frag4b frag4bHdr udp16Payload; decide +kernel
    have hkeq : Host.key4 frag4b = Host.key4 frag4a := by
      unfold Host.key4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel
    have hm : (piece4 frag4b).more = false := by
      unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel
    have hf : (piece4 frag4b).finish = 16 := by
      unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, hcl, had, hnw, hal, r4ab, Or.inr ⟨r4a, ?_, ?_⟩, Or.inl ?_⟩
    · simp [q4aInit, hkeq]
    · simp [r4ab, r4a, hm, hf, hzero4a]
    · simp [q4abInit, q4aInit, hkeq]
  have hck : ChecksumVerifies (header4 fullUdp4) := by
    unfold ChecksumVerifies fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload
    decide +kernel
  have hacc : Accepted4 testCfg fullUdp4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr
      udp16Payload hostIp4 dirBcast4
    decide +kernel
  refine ⟨hstep1, hstep2, hck, received4 testCfg fullUdp4 .unicast (some hostIp4) [hostIp4], ?_,
    (fun h => nomatch h)⟩
  have hfin : Finished r4ab 16 (zero4of testCfg frag4a .unicast) := by
    refine ⟨rfl, ?_, hzero4a⟩
    exact complete_two_8 (piece4 frag4a) (piece4 frag4b)
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel)
  have hreasm : Reassembles r4ab.fragments 16 udp16Payload :=
    reassembles_two_8 (piece4 frag4a) (piece4 frag4b) udp16Payload rfl
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
  have hecn : ReassemblyEcn r4ab.fragments 3 := by
    unfold ReassemblyEcn EcnReassembly r4ab piece4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload
    decide +kernel
  have hlim : (zero4of testCfg frag4a .unicast).header.length + 16 ≤ limit4 testCfg := by
    unfold zero4of limit4 testCfg frag4a frag4aHdr udp16Payload; decide +kernel
  have hproto : v4Protocol fullUdp4 = 17 := by
    unfold fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload; decide +kernel
  have hdst : destination4 fullUdp4 = hostIp4 := by
    unfold fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload hostIp4
    decide +kernel
  refine ⟨r4ab, 16, zero4of testCfg frag4a .unicast, udp16Payload, 3,
    by simp [q4abInit],
    ⟨source4 frag4a, destination4 frag4a, v4Protocol frag4a, v4Identification frag4a, rfl⟩,
    hfin, hlim, hreasm, hecn, rfl, rfl,
    ⟨hacc, by omega, by omega, by simp [testCfg], some hostIp4, [hostIp4],
      by rw [hdst]; exact specDest_hostIp4, ifaceAddrs4, rfl⟩,
    (fun h => by omega),
    (fun h => by simp [q4abInit, initState] at h),
    by simp [q4abInit, initState]⟩

/-- Stale (pre-fix) reassembled IPv4 datagram whose header checksum was NOT recomputed. -/
def staleFullUdp4 : List UInt8 :=
  let h := header4 frag4a
  let total := h.length + 16
  let raw := (((h.set 2 (UInt8.ofNat (total / 256))).set 3 (UInt8.ofNat total)).set 6
    (UInt8.ofNat (byteAt h 6 / 64 * 64))).set 7 0
  let staleHdr := raw.set 1 (UInt8.ofNat (byteAt h 1 / 4 * 4 + 3))
  staleHdr ++ udp16Payload

/-- Negative witness 1 (R3-C3): a stale un-recomputed IPv4 header checksum fails
both `WellFormed4` and `Step.completeReasm4`. -/
theorem r3_c3_negative_stale_checksum_rejected :
    ¬ WellFormed4 staleFullUdp4 ∧
    ¬ ∃ out q', Step testCfg testCh q4abInit
      (.completeReasm4 (Host.key4 frag4a) staleFullUdp4 .unicast out) q' := by
  have hnwf : ¬ WellFormed4 staleFullUdp4 := by
    unfold WellFormed4 ChecksumVerifies staleFullUdp4 frag4a frag4aHdr udp16Payload
    decide +kernel
  refine ⟨hnwf, ?_⟩
  rintro ⟨out, q', r, n, z, body, code, hmem, _, hfin, _, _, hecn, hfull, _, _, _, _, _⟩
  simp only [q4abInit, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  have hn : n = 16 := by cases hfin.1; rfl
  subst hn
  have hz0 : r4ab.zero = some (zero4of testCfg frag4a .unicast) := by
    have hs0 : (piece4 frag4a).start = 0 := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    simp [r4ab, zeroIf4, hs0]
  have hz : z = zero4of testCfg frag4a .unicast := by
    have := hfin.2.2; rw [hz0] at this; cases this; rfl
  subst hz
  have hcode : code = 3 := by
    unfold ReassemblyEcn EcnReassembly at hecn
    have hmap : r4ab.fragments.map Fragment.ecn = [2, 3] := by
      unfold r4ab piece4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel
    rw [hmap] at hecn
    exact (hecn.2.1 (by simp)).2
  subst hcode
  have htake : staleFullUdp4.take 20 = reassembledEcn4 (header4 frag4a) 16 3 := by
    have hlen : (reassembledEcn4 (header4 frag4a) 16 3).length = 20 := by
      unfold reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload; decide +kernel
    rw [hfull]
    exact List.take_left' hlen
  revert htake
  unfold staleFullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload
  decide +kernel

/-- Host config with `emtu4 = 70000` so `limit4 cfgHuge = min 70000 65535 = 65535`. -/
def cfgHuge : HostConfig := { testCfg with emtu4 := 70000 }

def bigFrag0 : Fragment := { start := 0, bytes := List.replicate 65504 0, more := true, ecn := 0 }
def bigFrag1 : Fragment := { start := 65504, bytes := List.replicate 16 0, more := false, ecn := 0 }

def rOversize4 : Reassembly :=
  { first := 0
    fragments := [bigFrag0, bigFrag1]
    last := some 65520
    zero := some (zero4of cfgHuge frag4a .unicast)
    abandoned := false }

def qOversize4 : State :=
  { initState with reasm := [(Host.key4 frag4a, rOversize4)] }

/-- Negative witness 2 (R3-C3): an oversized finished IPv4 reassembly
(`20 + 65520 = 65540 > 65535 = limit4 cfgHuge`) is REJECTED by `Step.completeReasm4`
and cleanly dropped via `Step.dropReasm4`. -/
theorem r3_c3_negative_oversized_rejected_and_drops :
    (¬ ∃ full link out q',
      Step cfgHuge testCh qOversize4 (.completeReasm4 (Host.key4 frag4a) full link out) q') ∧
    Step cfgHuge testCh qOversize4 (.dropReasm4 (Host.key4 frag4a)) initState := by
  have hhdrLen : (zero4of cfgHuge frag4a .unicast).header.length = 20 := by
    unfold zero4of cfgHuge frag4a frag4aHdr udp16Payload; decide +kernel
  have hlim : limit4 cfgHuge = 65535 := by
    unfold limit4 cfgHuge testCfg; decide
  have hf0s : bigFrag0.start = 0 := rfl
  have hf0f : bigFrag0.finish = 65504 := by
    simp only [Fragment.finish, bigFrag0, List.length_replicate, Nat.zero_add]
  have hf1s : bigFrag1.start = 65504 := rfl
  have hf1f : bigFrag1.finish = 65520 := by
    simp only [Fragment.finish, bigFrag1, List.length_replicate]
  constructor
  · rintro ⟨full, link, out, q', r, n, z, _, _, hmem, _, hfin, hle, _⟩
    simp only [qOversize4, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hn : n = 65520 := by cases hfin.1; rfl
    have hz : z = zero4of cfgHuge frag4a .unicast := by cases hfin.2.2; rfl
    subst hn; subst hz
    omega
  · refine ⟨rOversize4, by simp [qOversize4],
      ⟨source4 frag4a, destination4 frag4a, v4Protocol frag4a, v4Identification frag4a, rfl⟩,
      Or.inl ⟨65520, zero4of cfgHuge frag4a .unicast, ⟨rfl, ⟨65520, rfl, fun pos hpos => ?_⟩, rfl⟩, Or.inl (by omega)⟩,
      by simp [qOversize4, initState]⟩
    by_cases h : pos < 65504
    · exact ⟨bigFrag0, List.mem_cons_self, by omega, by omega⟩
    · exact ⟨bigFrag1, List.mem_cons_of_mem _ List.mem_cons_self, by omega, by omega⟩

/-! ## R3-C4: Fragmented ICMPv4/ICMPv6 delivery, RFC 6980 §5 ND, & RFC 3168 §5.3 ECN drop -/

/-- 16-byte ICMPv4 Echo Request (type 8, code 0, id 1, seq 1, 8-byte data). -/
def icmp4EchoReqMsg : List UInt8 :=
  withChecksum [8, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8] 2

/-- 16-byte ICMPv4 Echo Reply matching `icmp4EchoReqMsg`. -/
def icmp4EchoRepMsg : List UInt8 :=
  withChecksum [0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8] 2

def icmp4Frag0Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 55, 0x20, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def icmp4Frag0 : List UInt8 := icmp4Frag0Hdr ++ icmp4EchoReqMsg.take 8

def icmp4Frag1Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 55, 0x00, 1, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def icmp4Frag1 : List UInt8 := icmp4Frag1Hdr ++ icmp4EchoReqMsg.drop 8

def fullIcmp4Echo : List UInt8 :=
  reassembledEcn4 (header4 icmp4Frag0) 16 0 ++ icmp4EchoReqMsg

def icmp4ReplyHdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, 56, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def icmp4ReplyBytes : List UInt8 := icmp4ReplyHdr ++ icmp4EchoRepMsg

def icmp4ReplyFrame : StackBoundary.Frame := ⟨peerIp4, icmp4ReplyBytes, 0⟩

def rIcmp4a : Reassembly :=
  { first := 0
    fragments := [piece4 icmp4Frag0]
    last := none
    zero := zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0)
    abandoned := false }

def qIcmp4a : State := { initState with reasm := [(Host.key4 icmp4Frag0, rIcmp4a)] }

def rIcmp4ab : Reassembly :=
  { first := 0
    fragments := [piece4 icmp4Frag0, piece4 icmp4Frag1]
    last := some 16
    zero := zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0)
    abandoned := false }

def qIcmp4ab : State := { initState with reasm := [(Host.key4 icmp4Frag0, rIcmp4ab)] }

/-- Positive witness 1 (R3-C4): a concrete 2-fragment IPv4 ICMP Echo Request
reassembles and completes via `Step.completeReasmIcmp4`, queueing an Echo Reply. -/
theorem r3_c4_positive_frag_icmp4_echo_reply :
    Step testCfg testCh initState (.frag4 0 icmp4Frag0 .unicast) qIcmp4a ∧
    Step testCfg testCh qIcmp4a (.frag4 5 icmp4Frag1 .unicast) qIcmp4ab ∧
    ∃ outDg, Step testCfg testCh qIcmp4ab
      (.completeReasmIcmp4 10 (Host.key4 icmp4Frag0) fullIcmp4Echo .unicast .none
        (.reply outDg) [icmp4ReplyFrame])
      { initState with owed := [icmp4ReplyFrame] } := by
  have hzeroI4 : zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0) =
      some (zero4of testCfg icmp4Frag0 .unicast) := by
    have hs0 : (piece4 icmp4Frag0).start = 0 := by
      unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    simp [zeroIf4, hs0]
  have hstep1 : Step testCfg testCh initState (.frag4 0 icmp4Frag0 .unicast) qIcmp4a := by
    have hwf : WellFormed4 icmp4Frag0 := by
      unfold WellFormed4 ChecksumVerifies icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    have hcl : Clean4 icmp4Frag0 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
      decide +kernel
    have had : Addressed4 testCfg icmp4Frag0 .unicast := by
      unfold Addressed4 testCfg icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4
      decide +kernel
    have hnw : ¬ Whole4 icmp4Frag0 := by
      unfold Whole4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    have hal : Aligned (piece4 icmp4Frag0) := by
      unfold Aligned piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    have hm : (piece4 icmp4Frag0).more = true := by
      unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    refine ⟨rfl, hwf, hcl, had, hnw, hal, rIcmp4a, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl rfl⟩
    simp [rIcmp4a, hm]
  have hstep2 : Step testCfg testCh qIcmp4a (.frag4 5 icmp4Frag1 .unicast) qIcmp4ab := by
    have hwf : WellFormed4 icmp4Frag1 := by
      unfold WellFormed4 ChecksumVerifies icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hcl : Clean4 icmp4Frag1 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg
      decide +kernel
    have had : Addressed4 testCfg icmp4Frag1 .unicast := by
      unfold Addressed4 testCfg icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg hostIp4 dirBcast4
      decide +kernel
    have hnw : ¬ Whole4 icmp4Frag1 := by
      unfold Whole4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hal : Aligned (piece4 icmp4Frag1) := by
      unfold Aligned piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hkeq : Host.key4 icmp4Frag1 = Host.key4 icmp4Frag0 := by
      unfold Host.key4 icmp4Frag0 icmp4Frag0Hdr icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg
      decide +kernel
    have hm : (piece4 icmp4Frag1).more = false := by
      unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hf : (piece4 icmp4Frag1).finish = 16 := by
      unfold piece4 Fragment.finish icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    refine ⟨rfl, hwf, hcl, had, hnw, hal, rIcmp4ab, Or.inr ⟨rIcmp4a, ?_, ?_⟩, Or.inl ?_⟩
    · simp [qIcmp4a, hkeq]
    · simp [rIcmp4ab, rIcmp4a, hm, hf, hzeroI4]
    · simp [qIcmp4ab, qIcmp4a, hkeq]
  cases hmReq : ipv4Meaning fullIcmp4Echo false testCh.timestampOption with
  | none =>
    exfalso; revert hmReq
    unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg testCh
    decide +kernel
  | some dReq =>
    cases hmRep : ipv4Meaning icmp4ReplyBytes true with
    | none =>
      exfalso; revert hmRep
      unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
    | some dRep =>
      refine ⟨hstep1, hstep2, dRep, ?_⟩
      have hfin : Finished rIcmp4ab 16 (zero4of testCfg icmp4Frag0 .unicast) := by
        refine ⟨rfl, ?_, hzeroI4⟩
        exact complete_two_8 (piece4 icmp4Frag0) (piece4 icmp4Frag1)
          (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 Fragment.finish icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 Fragment.finish icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
      have hreasm : Reassembles rIcmp4ab.fragments 16 icmp4EchoReqMsg :=
        reassembles_two_8 (piece4 icmp4Frag0) (piece4 icmp4Frag1) icmp4EchoReqMsg
          (by unfold icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
      have hecn : ReassemblyEcn rIcmp4ab.fragments 0 := by
        unfold ReassemblyEcn EcnReassembly rIcmp4ab piece4 icmp4Frag0 icmp4Frag0Hdr icmp4Frag1
          icmp4Frag1Hdr icmp4EchoReqMsg
        decide +kernel
      have hlim : (zero4of testCfg icmp4Frag0 .unicast).header.length + 16 ≤ limit4 testCfg := by
        unfold zero4of limit4 testCfg icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
      have hacc : Accepted4 testCfg fullIcmp4Echo .unicast testCh.timestampOption := by
        unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
          ChecksumVerifies testCfg testCh fullIcmp4Echo reassembledEcn4 reassembled4
          icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4
        decide +kernel
      have hproto : v4Protocol fullIcmp4Echo = 1 := by
        unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
        decide +kernel
      have hrecvIcmp : RecvIcmp4 testCfg fullIcmp4Echo .unicast .none testCh.timestampOption := by
        rintro ⟨_, q, prot, hq, _⟩
        have hnone : errorQuote4 (icmp4Message (payload4 fullIcmp4Echo)) = none := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        rw [hnone] at hq; cases hq
      have hvalidIcmp : ∀ spec, ValidIcmp (control4 fullIcmp4Echo spec) := by
        have hck : ChecksumVerifies (payload4 fullIcmp4Echo) := by
          unfold ChecksumVerifies fullIcmp4Echo reassembledEcn4 reassembled4
            icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        have hlen8 : 8 ≤ (payload4 fullIcmp4Echo).length := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        have ht8 : byteAt (payload4 fullIcmp4Echo) 0 = 8 := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        intro spec
        exact ⟨hck, hlen8, Or.inr (Or.inr (Or.inl ht8))⟩
      have hiacc : IcmpAccepted4 testCfg fullIcmp4Echo .unicast testCh.timestampOption :=
        ⟨hacc, hproto, hvalidIcmp⟩
      have hdst : destination4 fullIcmp4Echo = hostIp4 := by
        unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          hostIp4
        decide +kernel
      have hrepEnc : Ipv4Encodes dRep icmp4ReplyBytes := by
        refine ⟨?_, ?_, ?_, ?_, hmRep⟩
        · exact ipv4Valid_hdr20 icmp4ReplyHdr icmp4EchoRepMsg true
            (by unfold icmp4ReplyHdr; decide +kernel)
            (by unfold icmp4ReplyHdr; decide +kernel)
            (by unfold icmp4ReplyHdr; decide +kernel)
            (by unfold icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel)
            (by unfold icmp4ReplyHdr; decide +kernel)
            (Or.inl (by unfold icmp4ReplyHdr; decide +kernel))
            (by unfold ChecksumVerifies icmp4ReplyHdr; decide +kernel)
        · unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
        · unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
        · have hno : dRep.header.options = [] := by
            have h1 : (ipv4Meaning icmp4ReplyBytes true).map (·.header.options.isEmpty) = some true := by
              unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
            rw [hmRep] at h1
            simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
            exact h1
          rw [hno]; intro _ hm; cases hm
      have hReqProps : dReq.header.src = addr4 peerIp4 ∧ dReq.header.dst = addr4 hostIp4 ∧
          dReq.header.options = [] ∧ dReq.payload = icmp4EchoReqMsg := by
        have h1 : (ipv4Meaning fullIcmp4Echo false testCh.timestampOption).map
            (fun d => (d.header.src == addr4 peerIp4, d.header.dst == addr4 hostIp4,
              d.header.options.isEmpty, d.payload == icmp4EchoReqMsg)) =
            some (true, true, true, true) := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr
            icmp4EchoReqMsg testCh peerIp4 hostIp4
          decide +kernel
        rw [hmReq] at h1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq,
          List.isEmpty_iff] at h1
        exact h1
      have hRepProps : dRep.header.src = addr4 hostIp4 ∧ dRep.header.dst = addr4 peerIp4 ∧
          dRep.header.protocol.toNat = 1 ∧ dRep.header.ttl.toNat = 64 ∧
          dRep.header.tos.toNat = 0 ∧ dRep.header.ihl.toNat = 5 ∧
          dRep.header.totalLength.toNat = 36 ∧ dRep.header.mf = false ∧
          dRep.header.fragmentOffset.toNat = 0 ∧ dRep.header.options = [] ∧
          dRep.payload = icmp4EchoRepMsg := by
        have h1 : (ipv4Meaning icmp4ReplyBytes true).map
            (fun d => (d.header.src == addr4 hostIp4 && d.header.dst == addr4 peerIp4 &&
              d.header.protocol.toNat == 1 && d.header.ttl.toNat == 64 &&
              d.header.tos.toNat == 0 && d.header.ihl.toNat == 5 &&
              d.header.totalLength.toNat == 36 && d.header.mf == false &&
              d.header.fragmentOffset.toNat == 0 && d.header.options.isEmpty &&
              d.payload == icmp4EchoRepMsg)) = some true := by
          unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg hostIp4 peerIp4; decide +kernel
        rw [hmRep] at h1
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
          List.isEmpty_iff] at h1
        exact ⟨h1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2,
          h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2, h1.1.1.1.1.2,
          h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
      have hReqIcmp : icmp4Meaning dReq.payload =
          some (.echo 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8]) := by
        rw [hReqProps.2.2.2]
        unfold icmp4EchoReqMsg; decide +kernel
      have hRepIcmpEnc : Icmp4Encodes (.echoReply 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8])
          dRep.payload := by
        rw [hRepProps.2.2.2.2.2.2.2.2.2.2]
        refine ⟨fun e => ?_, by unfold icmp4EchoRepMsg; decide +kernel,
          by unfold icmp4EchoRepMsg; decide +kernel,
          by unfold icmp4EchoRepMsg; decide +kernel, trivial, trivial⟩
        cases e <;> (unfold Icmp4HasError ChecksumVerifies icmp4EchoRepMsg; decide +kernel)
      have hlim2 : min testCfg.mtu4 (initPaths.sendLimit testCfg (key4Datagram dRep)) = 1500 := by
        have hk : key4Datagram dRep = ⟨false, hostIp4, peerIp4, 0⟩ := by
          unfold key4Datagram; rw [hRepProps.1, hRepProps.2.1, hRepProps.2.2.2.2.1]
          unfold hostIp4 peerIp4; decide +kernel
        rw [hk]
        unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
          initPaths testCfg
        simp
      have hnoErr4 : ∀ e, ¬ Icmp4HasError dReq.payload e := by
        rw [hReqProps.2.2.2]
        intro e; cases e <;> (unfold Icmp4HasError ChecksumVerifies icmp4EchoReqMsg; decide +kernel)
      have hAns : Answer4 testCfg testCh 10 initPaths fullIcmp4Echo .unicast
          (.reply dRep) [icmp4ReplyFrame] initPaths := by
        refine ⟨fun _ => ?_, fun h => absurd hiacc h⟩
        refine ⟨dReq, hmReq, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoErr4 e)⟩⟩
        refine ⟨.echo 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8], some hostIp4,
          hReqIcmp, by rw [hdst]; exact specDest_hostIp4,
          false, none, none, 0, 0, ?_, Or.inl ⟨?_, (fun h => nomatch h)⟩, rfl⟩
        · refine ⟨?_, ?_, hReqIcmp, Or.inl ⟨dRep, rfl, ?_, ?_, ?_⟩⟩
          · intro _; unfold hostAddresses testCfg hostIp4; decide +kernel
          · intro _; exact hReqProps.2.1.symm
          · unfold Ipv4HostMaySend
            rw [hRepProps.1, hRepProps.2.1]
            have httl : dRep.header.ttl.toNat ≠ 0 := by omega
            refine ⟨httl, Or.inl ?_, ?_, (fun _ => ?_), (fun h => nomatch h)⟩
            · unfold hostAddresses testCfg v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
                hostIp4 dirBcast4
              decide +kernel
            · unfold v4IsThisNetwork peerIp4; decide +kernel
            · unfold v4IsLoopback hostIp4 peerIp4; decide +kernel
          · rw [hRepProps.2.1]; unfold hostAddresses testCfg dirBcast4 peerIp4; decide +kernel
          · refine ⟨⟨icmp4ReplyBytes, hrepEnc⟩,
              ⟨hRepProps.2.2.2.2.2.2.2.2.1, hRepProps.2.2.2.2.2.2.2.1⟩,
              by omega, ?_, ?_, ?_, ?_, ?_, ?_,
              0#8, 1#16, 1#16, [1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7, 8],
              hReqIcmp, hRepProps.1, hRepProps.2.2.1, hRepIcmpEnc, ?_, ?_⟩
            · rw [hReqProps.1]; unfold v4IsThisNetwork peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsThisNetwork peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsLoopback peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsLimitedBroadcast peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsMulticast peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsClassE v4IsLimitedBroadcast peerIp4; decide +kernel
            · dsimp only
              rw [hlim2, hRepProps.2.2.2.2.2.1]
              simp
            · unfold ReturnRouteRule
              rw [hReqProps.2.2.1, hRepProps.2.1, hReqProps.1]
              rfl
        · refine Or.inl ⟨icmp4ReplyFrame, rfl, ⟨hrepEnc, by rw [hRepProps.2.2.2.2.1]; rfl⟩, ?_⟩
          rw [hlim2]
          unfold icmp4ReplyFrame icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
      refine ⟨rIcmp4ab, 16, zero4of testCfg icmp4Frag0 .unicast, icmp4EchoReqMsg, 0,
        by simp [qIcmp4ab],
        ⟨source4 icmp4Frag0, destination4 icmp4Frag0, v4Protocol icmp4Frag0,
          v4Identification icmp4Frag0, rfl⟩,
        hfin, hlim, hreasm, hecn, rfl, rfl, hproto, hacc, hrecvIcmp,
        initPaths, hAns, by simp [qIcmp4ab, initState]⟩

/-- 16-byte ICMPv6 Echo Request (type 128, code 0, id 1, seq 1, 8-byte data). -/
def icmp6EchoReqMsg : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 [128, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8]

/-- 16-byte ICMPv6 Echo Reply matching `icmp6EchoReqMsg`. -/
def icmp6EchoRepMsg : List UInt8 :=
  withIcmp6Checksum hostIp6 peerIp6 [129, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8]

def icmp6Frag0 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 1, 0, 0, 0, 9] ++ icmp6EchoReqMsg.take 8

def icmp6Frag1 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 8, 0, 0, 0, 9] ++ icmp6EchoReqMsg.drop 8

def kIcmp6Echo : Key := Key.v6 peerIp6 hostIp6 9

def rIcmp6a : Reassembly :=
  { first := 0
    fragments := [piece6 icmp6Frag0 (limit6 icmp6Frag0) 40]
    last := none
    zero := zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
    abandoned := false }

def qIcmp6a : State := { initState with reasm := [(kIcmp6Echo, rIcmp6a)] }

def rIcmp6ab : Reassembly :=
  { first := 0
    fragments := [piece6 icmp6Frag0 (limit6 icmp6Frag0) 40,
                  piece6 icmp6Frag1 (limit6 icmp6Frag1) 40]
    last := some 16
    zero := zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
    abandoned := false }

def qIcmp6ab : State := { initState with reasm := [(kIcmp6Echo, rIcmp6ab)] }

def fullIcmp6Echo : List UInt8 :=
  rebuildEcn6 (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) icmp6EchoReqMsg 0

def icmp6ReplyBytes : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 58, 64] ++ hostIp6 ++ peerIp6 ++ icmp6EchoRepMsg

def icmp6ReplyFrame : StackBoundary.Frame := ⟨peerIp6, icmp6ReplyBytes, 0⟩

/-- Positive witness 2 (R3-C4): a concrete 2-fragment IPv6 ICMPv6 Echo Request
reassembles and completes via `Step.completeReasmIcmp6`, queueing an Echo Reply. -/
theorem r3_c4_positive_frag_icmp6_echo_reply :
    Step testCfg testCh initState (.frag6 0 icmp6Frag0 false 40 6) qIcmp6a ∧
    Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6ab ∧
    Step testCfg testCh qIcmp6ab
      (.completeReasmIcmp6 10 kIcmp6Echo fullIcmp6Echo false .none
        (.reply icmp6ReplyBytes) [icmp6ReplyFrame])
      { initState with owed := [icmp6ReplyFrame] } := by
  have hzeroI6 : zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40) =
      some (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) := by
    have hs0 : (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40).start = 0 := by
      unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    simp [zeroIf6, hs0]
  have hk0 : Key.v6 (source6 icmp6Frag0) (destination6 icmp6Frag0) (fragId icmp6Frag0 40) =
      kIcmp6Echo := by
    unfold kIcmp6Echo icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  have hk1 : Key.v6 (source6 icmp6Frag1) (destination6 icmp6Frag1) (fragId icmp6Frag1 40) =
      kIcmp6Echo := by
    unfold kIcmp6Echo icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  have hstep1 : Step testCfg testCh initState (.frag6 0 icmp6Frag0 false 40 6) qIcmp6a := by
    have hwf : WellFormed6 icmp6Frag0 := by
      unfold WellFormed6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have had : Addressed6 testCfg icmp6Frag0 := by
      unfold Addressed6 testCfg icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
        allNodes1 allNodes2 solicitedHost6
      decide +kernel
    have hwalk : walkFrom testCfg icmp6Frag0 (limit6 icmp6Frag0) (byteAt icmp6Frag0 6) 40 6 true =
        .fragment 40 6 := by
      unfold testCfg icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have hq : Queueable testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 := by
      unfold Queueable Aligned testCfg icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    have hm : (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40).more = true := by
      unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    refine ⟨rfl, hwf, had, hwalk, hq, rIcmp6a, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl ?_⟩
    · simp [rIcmp6a, hm]
    · simp [qIcmp6a, initState, hk0]
  have hstep2 : Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6ab := by
    have hwf : WellFormed6 icmp6Frag1 := by
      unfold WellFormed6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have had : Addressed6 testCfg icmp6Frag1 := by
      unfold Addressed6 testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
        allNodes1 allNodes2 solicitedHost6
      decide +kernel
    have hwalk : walkFrom testCfg icmp6Frag1 (limit6 icmp6Frag1) (byteAt icmp6Frag1 6) 40 6 true =
        .fragment 40 6 := by
      unfold testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have hq : Queueable testCfg icmp6Frag1 (limit6 icmp6Frag1) 40 := by
      unfold Queueable Aligned testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    have hm : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).more = false := by
      unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have hf : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).finish = 16 := by
      unfold piece6 Fragment.finish icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    have hnobad : ¬ (rIcmp6a.abandoned = true ∨ ∃ h ∈ rIcmp6a.fragments,
        Overlap (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) h ∧
        (testCh.dropDuplicates6 = true ∨ ¬ SameFragment (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) h)) := by
      rintro (hc | ⟨h, hh, hov, _⟩)
      · cases hc
      · simp only [rIcmp6a, List.mem_singleton] at hh; subst hh
        revert hov
        unfold Overlap piece6 Fragment.finish icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
    refine ⟨rfl, hwf, had, hwalk, hq, rIcmp6ab, Or.inr ⟨rIcmp6a, ?_, Or.inr ⟨hnobad, ?_⟩⟩, Or.inl ?_⟩
    · simp [qIcmp6a, hk1]
    · simp only [rIcmp6ab, rIcmp6a, hm, hf, hzeroI6, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append]
    · simp [qIcmp6ab, qIcmp6a, hk1]
  refine ⟨hstep1, hstep2, ?_⟩
  have hntoolong : ¬ rIcmp6ab.TooLong := by
    unfold Reassembly.TooLong Reassembly.reach rIcmp6ab piece6 Fragment.finish
      icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
    decide +kernel
  have hfin : Finished rIcmp6ab 16 (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) := by
    refine ⟨rfl, ?_, hzeroI6⟩
    exact complete_two_8 (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
      (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40)
      (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 Fragment.finish icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 Fragment.finish icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
  have hreasm : Reassembles rIcmp6ab.fragments 16 icmp6EchoReqMsg :=
    reassembles_two_8 (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
      (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) icmp6EchoReqMsg
      (by unfold icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
  have hecn : ReassemblyEcn rIcmp6ab.fragments 0 := by
    unfold ReassemblyEcn EcnReassembly rIcmp6ab piece6 icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg
      withIcmp6Checksum peerIp6 hostIp6
    decide +kernel
  have hacc6 : Accepted6 testCfg fullIcmp6Echo 58 40 := by
    unfold Accepted6 WellFormed6 Addressed6 testCfg fullIcmp6Echo rebuildEcn6 rebuild zero6of
      icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6
    decide +kernel
  have hnoerr : ∀ e, ¬ Icmp6HasError (addr6 (source6 fullIcmp6Echo))
      (addr6 (destination6 fullIcmp6Echo))
      (slice fullIcmp6Echo 40 (limit6 fullIcmp6Echo - 40)) e := by
    intro e
    cases e <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies fullIcmp6Echo rebuildEcn6 rebuild
        zero6of icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  have hAns6 : Answer6 testCfg testCh 10 initPaths [] [] fullIcmp6Echo 40
      (.reply icmp6ReplyBytes) [icmp6ReplyFrame] [] initPaths true := by
    refine ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoerr e)⟩
    have hm6 : icmp6Meaning (slice fullIcmp6Echo 40 (limit6 fullIcmp6Echo - 40)) =
        some (.echoRequest 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8]) := by
      unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    refine ⟨.echoRequest 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8], false, hm6,
      (fun h => nomatch h), ?_, Or.inl ⟨none, Or.inl ⟨rfl, icmp6ReplyFrame, rfl, rfl, ?_, ?_⟩,
      rfl, (fun h => nomatch h)⟩, rfl⟩
    · unfold Icmp6AllowedAction Icmp6MessageAction
      have hnd : icmp6NdNoFragmentType
          (icmpType (slice fullIcmp6Echo 40 (limit6 fullIcmp6Echo - 40))) = false := by
        unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      simp only [hnd, Bool.false_eq_true, and_false, ↓reduceIte]
      refine ⟨hm6, Or.inl ⟨icmp6ReplyBytes, rfl, ?_⟩⟩
      have hsrc : addr6 (source6 fullIcmp6Echo) = addr6 peerIp6 := by
        unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      have hdst : addr6 (destination6 fullIcmp6Echo) = addr6 hostIp6 := by
        unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      unfold Icmp6EchoReplyFor
      rw [hsrc, hdst]
      refine ⟨by unfold peerIp6; decide +kernel, by unfold peerIp6; decide +kernel,
        (fun _ => by unfold peerIp6; decide +kernel),
        0#8, 1#16, 1#16, [1, 2, 3, 4, 5, 6, 7, 8], hm6, ?_,
        by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel,
        (fun h => by exfalso; revert h; unfold nodeAddresses testCfg hostIp6; decide +kernel),
        (fun _ => by
          unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)⟩
      cases hmOut : ipv6Meaning (protocolConfig6 testCfg) icmp6ReplyBytes with
      | none =>
        exfalso; revert hmOut
        unfold testCfg icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
        decide +kernel
      | some pkOut =>
        have hpkOut : pkOut.exts = [] ∧ pkOut.tail = .upper nhIcmpv6 40 ∧
            pkOut.header.src = addr6 hostIp6 ∧ pkOut.header.dst = addr6 peerIp6 ∧
            pkOut.body = icmp6EchoRepMsg := by
          have h1 : (ipv6Meaning (protocolConfig6 testCfg) icmp6ReplyBytes).map
              (fun p => p.exts.isEmpty && (p.tail == .upper nhIcmpv6 40) &&
                (p.header.src == addr6 hostIp6) && (p.header.dst == addr6 peerIp6) &&
                (p.body == icmp6EchoRepMsg)) = some true := by
            unfold testCfg icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
            decide +kernel
          rw [hmOut] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, List.isEmpty_iff,
            beq_iff_eq] at h1
          exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        refine ⟨pkOut, 40, ?_, ?_, hpkOut.2.1, ?_⟩
        · have hwalkOut : ipv6Walk (protocolConfig6 testCfg) icmp6ReplyBytes =
              { exts := [], soft := [], result := .ok (.upper nhIcmpv6 40) } := by
            have hpl : v6PayloadLength icmp6ReplyBytes = 16 := by
              unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel
            have hnh : v6NextHeader icmp6ReplyBytes = 58 := by
              unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel
            unfold ipv6Walk
            simp only [hpl, hnh, Nat.reduceEqDiff, false_and, ↓reduceIte]
            unfold walkChain
            simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]
          exact ipv6Encodes_plain (protocolConfig6 testCfg) pkOut icmp6ReplyBytes nhIcmpv6
            (ipv6Valid_plain (protocolConfig6 testCfg) icmp6ReplyBytes nhIcmpv6
              (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
              (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
              (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
              hwalkOut)
            (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
            hmOut hpkOut.1 hpkOut.2.1
            (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
            (by decide)
        · unfold Ipv6NodeMaySend
          rw [hpkOut.2.2.1, hpkOut.2.2.2.1]
          unfold nodeAddresses testCfg hostIp6 peerIp6; decide +kernel
        · rw [hpkOut.2.2.2.2]
          have hv6src : BitVec.ofNat 128 (v6Src icmp6ReplyBytes) = addr6 hostIp6 := by
            unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel
          rw [hv6src]
          refine ⟨fun e => ?_,
            by unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel,
            by unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel,
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)⟩
          cases e <;> (
            unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies icmp6EchoRepMsg
              withIcmp6Checksum hostIp6 peerIp6
            decide +kernel)
    · have hlim6 : min testCfg.mtu6 (initPaths.sendLimit testCfg (key6 icmp6ReplyBytes)) = 1280 := by
        unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
          initPaths testCfg key6
        simp
      rw [hlim6]
      unfold icmp6ReplyFrame icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
      decide +kernel
    · unfold icmp6ReplyFrame icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
      decide +kernel
  refine ⟨rIcmp6ab, 16, zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false,
    icmp6EchoReqMsg, 0, by simp [qIcmp6ab], ⟨peerIp6, hostIp6, 9, rfl⟩,
    rfl, hntoolong, hfin, hreasm, hecn, rfl, rfl, rfl,
    40, initPaths, [], hacc6, hAns6, by simp [qIcmp6ab, initState]⟩

/-- 2-fragment IPv4 datagram with Fragment 0 `Not-ECT` (`0`) and Fragment 1 `CE` (`3`). -/
def ecnFrag0Hdr : List UInt8 :=
  withChecksum [0x45, 0x00, 0, 28, 0, 77, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def ecnFrag0 : List UInt8 := ecnFrag0Hdr ++ udp16Payload.take 8

def ecnFrag1Hdr : List UInt8 :=
  withChecksum [0x45, 0x03, 0, 28, 0, 77, 0x00, 1, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def ecnFrag1 : List UInt8 := ecnFrag1Hdr ++ udp16Payload.drop 8

def rEcn0 : Reassembly :=
  { first := 0
    fragments := [piece4 ecnFrag0]
    last := none
    zero := zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0)
    abandoned := false }

def qEcn0 : State := { initState with reasm := [(Host.key4 ecnFrag0, rEcn0)] }

def rEcn01 : Reassembly :=
  { first := 0
    fragments := [piece4 ecnFrag0, piece4 ecnFrag1]
    last := some 16
    zero := zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0)
    abandoned := false }

def qEcn01 : State := { initState with reasm := [(Host.key4 ecnFrag0, rEcn01)] }

/-- Helper: `Not-ECT` (`0`) + `CE` (`3`) has no valid `ReassemblyEcn` codepoint (RFC 3168 §5.3). -/
private theorem no_ecn_notect_ce : ¬ ∃ code, ReassemblyEcn rEcn01.fragments code := by
  rintro ⟨code, hecn⟩
  unfold ReassemblyEcn EcnReassembly at hecn
  have hmap : rEcn01.fragments.map Fragment.ecn = [0, 3] := by
    unfold rEcn01 piece4 ecnFrag0 ecnFrag0Hdr ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
  rw [hmap] at hecn
  exact (hecn.2.1 (by simp)).1 (by simp)

/-- Positive witness 3 (R3-C4): a `Not-ECT` (`0`) + `CE` (`3`) 2-fragment IPv4
datagram is silently dropped via `Step.dropReasm4` (clearing `q.reasm` with
`owed = []` — NO spurious ICMPv4 Time Exceeded!). -/
theorem r3_c4_positive_ecn_notect_ce_silent_drop :
    Step testCfg testCh initState (.frag4 0 ecnFrag0 .unicast) qEcn0 ∧
    Step testCfg testCh qEcn0 (.frag4 5 ecnFrag1 .unicast) qEcn01 ∧
    Step testCfg testCh qEcn01 (.dropReasm4 (Host.key4 ecnFrag0)) initState := by
  have hzeroEcn : zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0) =
      some (zero4of testCfg ecnFrag0 .unicast) := by
    have hs0 : (piece4 ecnFrag0).start = 0 := by
      unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    simp [zeroIf4, hs0]
  have hstep1 : Step testCfg testCh initState (.frag4 0 ecnFrag0 .unicast) qEcn0 := by
    have hwf : WellFormed4 ecnFrag0 := by
      unfold WellFormed4 ChecksumVerifies ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have hcl : Clean4 ecnFrag0 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg ecnFrag0 .unicast := by
      unfold Addressed4 testCfg ecnFrag0 ecnFrag0Hdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 ecnFrag0 := by
      unfold Whole4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 ecnFrag0) := by
      unfold Aligned piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have hm : (piece4 ecnFrag0).more = true := by
      unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, hcl, had, hnw, hal, rEcn0, Or.inl ⟨(fun _ hr => nomatch hr), ?_⟩, Or.inl rfl⟩
    simp [rEcn0, hm]
  have hstep2 : Step testCfg testCh qEcn0 (.frag4 5 ecnFrag1 .unicast) qEcn01 := by
    have hwf : WellFormed4 ecnFrag1 := by
      unfold WellFormed4 ChecksumVerifies ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hcl : Clean4 ecnFrag1 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg ecnFrag1 .unicast := by
      unfold Addressed4 testCfg ecnFrag1 ecnFrag1Hdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 ecnFrag1 := by
      unfold Whole4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 ecnFrag1) := by
      unfold Aligned piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hkeq : Host.key4 ecnFrag1 = Host.key4 ecnFrag0 := by
      unfold Host.key4 ecnFrag0 ecnFrag0Hdr ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hm : (piece4 ecnFrag1).more = false := by
      unfold piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hf : (piece4 ecnFrag1).finish = 16 := by
      unfold piece4 Fragment.finish ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, hcl, had, hnw, hal, rEcn01, Or.inr ⟨rEcn0, ?_, ?_⟩, Or.inl ?_⟩
    · simp [qEcn0, hkeq]
    · simp [rEcn01, rEcn0, hm, hf, hzeroEcn]
    · simp [qEcn01, qEcn0, hkeq]
  have hfin : Finished rEcn01 16 (zero4of testCfg ecnFrag0 .unicast) := by
    refine ⟨rfl, ?_, hzeroEcn⟩
    exact complete_two_8 (piece4 ecnFrag0) (piece4 ecnFrag1)
      (by unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel)
      (by unfold piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel)
  refine ⟨hstep1, hstep2, rEcn01, by simp [qEcn01],
    ⟨source4 ecnFrag0, destination4 ecnFrag0, v4Protocol ecnFrag0, v4Identification ecnFrag0, rfl⟩,
    Or.inr (Or.inl no_ecn_notect_ce), by simp [qEcn01, initState]⟩

/-- Negative witness 1 (R3-C4): the fragmented IPv4 Echo Request CANNOT be silently
swallowed via `Step.completeReasm4` with `out = .none`. -/
theorem r3_c4_negative_frag_icmp4_swallow_rejected :
    ¬ ∃ q', Step testCfg testCh qIcmp4ab
      (.completeReasm4 (Host.key4 icmp4Frag0) fullIcmp4Echo .unicast .none) q' := by
  rintro ⟨q', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnotIcmp, _, _⟩
  have hproto : v4Protocol fullIcmp4Echo = 1 := by
    unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
    decide +kernel
  have hacc : Accepted4 testCfg fullIcmp4Echo .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh fullIcmp4Echo reassembledEcn4 reassembled4
      icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4
    decide +kernel
  exact hnotIcmp ⟨hproto, hacc⟩

/-- 24-byte ICMPv6 Neighbor Solicitation (type 135, code 0, RFC 6980 §5). -/
def ndNsMsg6 : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 ([135, 0, 0, 0, 0, 0, 0, 0] ++ hostIp6)

def ndFrag0 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 24, 44, 255] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 1, 0, 0, 0, 11] ++ ndNsMsg6.take 16

def ndFrag1 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 255] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 16, 0, 0, 0, 11] ++ ndNsMsg6.drop 16

def kNd6 : Key := Key.v6 peerIp6 hostIp6 11

def rNd6 : Reassembly :=
  { first := 0
    fragments := [piece6 ndFrag0 (limit6 ndFrag0) 40, piece6 ndFrag1 (limit6 ndFrag1) 40]
    last := some 24
    zero := zeroIf6 testCfg ndFrag0 (limit6 ndFrag0) 40 6 false (piece6 ndFrag0 (limit6 ndFrag0) 40)
    abandoned := false }

def qNd6 : State := { initState with reasm := [(kNd6, rNd6)] }

def fullNd6 : List UInt8 :=
  rebuildEcn6 (zero6of testCfg ndFrag0 (limit6 ndFrag0) 40 6 false) ndNsMsg6 0

/-- Negative witness 2 (R3-C4): a reassembled IPv6 Neighbor Solicitation (type 135,
RFC 6980 §5) passed to `Step.completeReasmIcmp6` — even when `ch.recognizes6 135 = true` —
CANNOT be passed to an upper layer, type handler, or replied to; only `act = .discard`
is allowed. -/
theorem r3_c4_negative_reasm_nd6_rfc6980_rejected :
    (∀ out act owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out act owe) q' →
      act = .discard) ∧
    (¬ ∃ out p x owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out (.toUpperLayer p x) owe) q') ∧
    (¬ ∃ out x owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out (.toTypeHandler x) owe) q') := by
  have hforce : ∀ out act owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out act owe) q' →
      act = .discard := by
    intro out act owe q' hstep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pos, _, _, hacc, hans, _⟩ := hstep
    have hpos : pos = 40 := by
      have hw := hacc.2.2
      have h40 : walkFrom testCfg fullNd6 (limit6 fullNd6) (byteAt fullNd6 6) 40 6 true =
          .upper 58 40 := by
        unfold testCfg fullNd6 rebuildEcn6 rebuild zero6of ndFrag0 ndNsMsg6
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      rw [h40] at hw
      cases hw; rfl
    subst hpos
    have hnoerr : ∀ e, ¬ Icmp6HasError (addr6 (source6 fullNd6)) (addr6 (destination6 fullNd6))
        (slice fullNd6 40 (limit6 fullNd6 - 40)) e := by
      intro e
      cases e <;> (
        unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies fullNd6 rebuildEcn6 rebuild
          zero6of ndFrag0 ndNsMsg6 withIcmp6Checksum peerIp6 hostIp6
        decide +kernel)
    obtain ⟨x, refused, hx, _, hact, _⟩ := hans.1 hnoerr
    have hxEq : x = .otherInformational 135#8 0#8 (ndNsMsg6.drop 4) := by
      have h1 : icmp6Meaning (slice fullNd6 40 (limit6 fullNd6 - 40)) =
          some (.otherInformational 135#8 0#8 (ndNsMsg6.drop 4)) := by
        unfold fullNd6 rebuildEcn6 rebuild zero6of ndFrag0 ndNsMsg6
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      rw [h1] at hx; cases hx; rfl
    subst hxEq
    unfold Icmp6AllowedAction Icmp6MessageAction at hact
    have hnd : icmp6NdNoFragmentType (icmpType (slice fullNd6 40 (limit6 fullNd6 - 40))) = true := by
      unfold fullNd6 rebuildEcn6 rebuild zero6of ndFrag0 ndNsMsg6
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    simpa [hnd] using hact.2
  refine ⟨hforce, ?_, ?_⟩
  · rintro ⟨out, p, x, owe, q', h⟩
    have hc := hforce out (.toUpperLayer p x) owe q' h
    cases hc
  · rintro ⟨out, x, owe, q', h⟩
    have hc := hforce out (.toTypeHandler x) owe q' h
    cases hc

/-- Negative witness 3 (R3-C4): the `Not-ECT + CE` IPv4 fragment set CANNOT be
delivered via `Step.completeReasm4`. -/
theorem r3_c4_negative_ecn_notect_ce_complete_rejected :
    ¬ ∃ full link out q',
      Step testCfg testCh qEcn01 (.completeReasm4 (Host.key4 ecnFrag0) full link out) q' := by
  rintro ⟨full, link, out, q', r, _, _, _, code, hmem, _, _, _, _, hecn, _⟩
  simp only [qEcn01, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  exact no_ecn_notect_ce ⟨code, hecn⟩

/-! ## R3-C5: `Step.send6` with `dontFragment = true` (bad args, no route, `cfg.mtu6 < len ≤ pmtu`) -/

def dfBadArgsReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := unspecIp6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dontFragment := true
  options := []
  payload := [1, 2, 3, 4, 5, 6, 7, 8]

def dfNoRouteReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := offLink6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dontFragment := true
  options := []
  payload := [1, 2, 3, 4, 5, 6, 7, 8]

def dfOversizeReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := peerIp6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dontFragment := true
  options := []
  payload := List.replicate 1360 0

def cached1500Paths : HostPaths :=
  ⟨[], [], [], [⟨sendKey dfOversizeReq6, 1500, none, none⟩]⟩

def cached1500State : State := { initState with paths := cached1500Paths }

def oversizeHdr6 : List UInt8 :=
  [0x60, 0, 0, 0, 0x05, 0x50, 17, 64] ++ hostIp6 ++ peerIp6

def oversizeBytes6 : List UInt8 := oversizeHdr6 ++ List.replicate 1360 0

def oversizeFrame6 : StackBoundary.Frame := ⟨peerIp6, oversizeBytes6, 0⟩

/-- Positive witness 1 (R3-C5): `Step.send6` cleanly refuses `dontFragment = true`
with invalid destination `::` via `.refused .arguments` and `frames = []`. -/
theorem r3_c5_positive_send6_df_bad_args :
    Step testCfg testCh initState (.send6 0 dfBadArgsReq6 [] (.refused .arguments)) initState := by
  refine ⟨rfl, (fun h => nomatch h),
    Or.inr ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩,
    (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (fun _ _ _ hm => nomatch hm),
    initPaths, [], Or.inl ⟨rfl, rfl, rfl⟩, by simp [initState]⟩
  rintro ⟨f, _, _, _, _, pk, off, _, hmay, _, _, _, _, hdst, _, _, _, _⟩
  have h0 : pk.header.dst.toNat = 0 := by rw [hdst]; decide
  exact hmay.2.2.1 h0

/-- Positive witness 2 (R3-C5): `Step.send6` cleanly refuses `dontFragment = true`
with no route (`gateways6 = []`, off-link dst) via `.refused .noRoute` and `frames = []`. -/
theorem r3_c5_positive_send6_df_no_route :
    Step testCfg testCh initState (.send6 0 dfNoRouteReq6 [] (.refused .noRoute)) initState := by
  refine ⟨rfl, (fun h => nomatch h),
    Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩,
    (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    (fun _ _ _ hm => nomatch hm),
    initPaths, [], Or.inl ⟨rfl, rfl, rfl⟩, by simp [initState]⟩
  rintro ⟨hop, hfh⟩
  cases hfh with
  | onLink here =>
    revert here
    unfold direct sendKey dfNoRouteReq6 testCfg offLink6 hostIp6; decide +kernel
  | cached e _ found _ =>
    simp [HostPaths.route, initState, initPaths] at found
  | byDefault g _ _ listed _ =>
    simp [defaultGateways, sendKey, dfNoRouteReq6, testCfg] at listed

/-- Positive witness 3 (R3-C5): with `cfg.mtu6 = 1280` and cached `pmtu = 1500`
(`sendLimit = 1500`), a 1400-byte `dontFragment = true` packet succeeds via
`Step.send6` with `u = .refused .tooLarge` and `frames = []`. -/
theorem r3_c5_positive_send6_df_mtu6_below_pmtu :
    cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6) = 1500 ∧
    Step testCfg testCh cached1500State (.send6 0 dfOversizeReq6 [] (.refused .tooLarge))
      cached1500State := by
  have hlim : cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6) = 1500 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers cached1500Paths
      testCfg
    simp
  refine ⟨hlim, rfl, (fun h => nomatch h),
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨?_, ?_⟩, ?_⟩))⟩,
    (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    (fun _ _ _ hm => nomatch hm),
    cached1500Paths, [], Or.inl ⟨rfl, rfl, rfl⟩, by simp [cached1500State, initState]⟩
  · refine ⟨oversizeFrame6, rfl, rfl, rfl, (fun h => by revert h; decide), ?_⟩
    have hhdrLen : oversizeHdr6.length = 40 := by unfold oversizeHdr6 hostIp6 peerIp6; decide +kernel
    have hbyte : ∀ i, i < 40 → byteAt oversizeBytes6 i = byteAt oversizeHdr6 i := by
      intro i hi; unfold oversizeBytes6 byteAt; rw [List.getElem?_append_left (by omega)]
    have hlen : oversizeBytes6.length = 1400 := by
      simp only [oversizeBytes6, List.length_append, hhdrLen, List.length_replicate]
    have hv6 : v6Version oversizeBytes6 = 6 := by
      unfold v6Version; rw [hbyte 0 (by omega)]; unfold oversizeHdr6; decide +kernel
    have hpl : v6PayloadLength oversizeBytes6 = 1360 := by
      unfold v6PayloadLength be16 oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 4 2 (by omega)]
      unfold oversizeHdr6; decide +kernel
    have hnh : v6NextHeader oversizeBytes6 = 17 := by
      unfold v6NextHeader; rw [hbyte 6 (by omega)]; unfold oversizeHdr6; decide +kernel
    have hppl : v6PacketPayloadLength oversizeBytes6 = 1360 := by
      unfold v6PacketPayloadLength; simp [hpl]
    have hwalk : ipv6Walk (protocolConfig6 testCfg) oversizeBytes6 =
        { exts := [], soft := [], result := .ok (.upper 17 40) } := by
      unfold ipv6Walk
      simp only [hpl, hnh, Nat.reduceEqDiff, false_and, ↓reduceIte]
      unfold walkChain
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6,
        protocolConfig6, testCfg]
    have hbody : slice oversizeBytes6 40 1360 = List.replicate 1360 0 := by
      unfold slice oversizeBytes6
      rw [List.drop_left' hhdrLen,
        List.take_of_length_le (by simp only [List.length_replicate]; exact Nat.le_refl _)]
    have hsrc : v6Src oversizeBytes6 = (addr6 hostIp6).toNat := by
      unfold v6Src oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 8 16 (by omega)]
      unfold oversizeHdr6 addr6 hostIp6 peerIp6; decide +kernel
    have hdst : v6Dst oversizeBytes6 = (addr6 peerIp6).toNat := by
      unfold v6Dst oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 24 16 (by omega)]
      unfold oversizeHdr6 addr6 hostIp6 peerIp6; decide +kernel
    have htc : v6TrafficClass oversizeBytes6 = 0 := by
      unfold v6TrafficClass be16 oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 0 2 (by omega)]
      unfold oversizeHdr6; decide +kernel
    have hfl : v6FlowLabel oversizeBytes6 = 0 := by
      unfold v6FlowLabel be32 oversizeBytes6
      rw [beNat_append_left oversizeHdr6 _ 0 4 (by omega)]
      unfold oversizeHdr6; decide +kernel
    have hhl : v6HopLimit oversizeBytes6 = 64 := by
      unfold v6HopLimit; rw [hbyte 7 (by omega)]; unfold oversizeHdr6; decide +kernel
    let hdr : Ipv6Header :=
      { trafficClass := 0#8, flowLabel := 0#20, payloadLength := 1360#16,
        nextHeader := 17#8, hopLimit := 64#8, src := addr6 hostIp6, dst := addr6 peerIp6 }
    let pk : Ipv6Packet := ⟨hdr, [], .upper 17 40, List.replicate 1360 0⟩
    have hpk : ipv6Meaning (protocolConfig6 testCfg) oversizeBytes6 = some pk := by
      unfold ipv6Meaning
      simp only [hlen, hppl, hv6, hwalk, htc, hfl, hpl, hnh, hhl, hsrc, hdst, Ipv6Tail.offset,
        hbody, Option.some.injEq, ge_iff_le, Nat.reduceAdd, Nat.reduceLeDiff, and_self, ↓reduceIte]
      have h1 : BitVec.ofNat 128 (addr6 hostIp6).toNat = addr6 hostIp6 := by
        unfold addr6 hostIp6; decide +kernel
      have h2 : BitVec.ofNat 128 (addr6 peerIp6).toNat = addr6 peerIp6 := by
        unfold addr6 peerIp6; decide +kernel
      simp only [pk, hdr, h1, h2]
    have hslice40 : slice oversizeFrame6.bytes 40 (40 - 40) = dfOversizeReq6.options := by
      simp only [Nat.sub_self, slice, List.take_zero, dfOversizeReq6]
    refine ⟨pk, 40, ?_, ?_, rfl, hslice40,
      (fun _ => ⟨rfl, rfl⟩), rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ipv6Encodes_plain (protocolConfig6 testCfg) pk oversizeBytes6 17
        (ipv6Valid_plain (protocolConfig6 testCfg) oversizeBytes6 17
          (by rw [hlen, hppl]) hv6 (by omega) hwalk)
        (by rw [hlen, hppl]) hpk rfl rfl (by omega) (by decide)
    · dsimp only [Ipv6NodeMaySend, pk, hdr]
      unfold nodeAddresses testCfg addr6 hostIp6 peerIp6 v6Unspecified v6Loopback v6IsMulticast
        v6MulticastScope
      decide +kernel
  · intro f hf
    change min testCfg.mtu6 (cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6)) <
      f.bytes.length
    rw [hlim]
    obtain ⟨_, _, _, _, pk, off, henc, _, htail, _, hnoext, _, _, _, _, hbody, _⟩ := hf
    have hoff : off = 40 := (hnoext rfl).2
    have hmean := henc.2.2.1
    have hbl := henc.2.1
    have hlen40 : f.bytes.length ≥ 40 := by
      unfold ipv6Meaning at hmean
      by_contra hc; simp [hc] at hmean
    have hlen_body : pk.body.length = 1360 := by
      rw [hbody]; exact List.length_replicate
    have hbody_eq : pk.body = slice f.bytes off (40 + v6PacketPayloadLength f.bytes - off) := by
      unfold ipv6Meaning at hmean
      split_ifs at hmean with hc
      cases hw : (ipv6Walk (protocolConfig6 testCfg) f.bytes).result with
      | error e => simp [hw] at hmean
      | ok t =>
        simp only [hw, Option.some.injEq] at hmean
        have ht : t = .upper 17 off := (congrArg Ipv6Packet.tail hmean).trans htail
        have hb := (congrArg Ipv6Packet.body hmean).symm
        simpa [ht, Ipv6Tail.offset] using hb
    have hle : pk.body.length ≤ 40 + v6PacketPayloadLength f.bytes - off := by
      rw [hbody_eq, slice]; exact List.length_take_le _ _
    have hmtu : testCfg.mtu6 = 1280 := rfl
    omega
  · refine ⟨peerIp6, FirstHop.onLink ?_⟩
    unfold direct sendKey dfOversizeReq6 testCfg hostIp6 peerIp6; decide +kernel

def fragmentedFrame6 : StackBoundary.Frame :=
  ⟨peerIp6, [0x60, 0, 0, 0, 0, 16, 44, 64] ++ hostIp6 ++ peerIp6 ++
    [17, 0, 0, 1, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8], 0⟩

/-- Negative witness (R3-C5): `Step.send6` REJECTS emitting a frame with a Fragment
Header (`Next Header = 44`) and `u = .sent` when `req.dontFragment = true`. -/
theorem r3_c5_negative_send6_df_fragmented_rejected :
    ¬ ∃ q', Step testCfg testCh cached1500State
      (.send6 0 dfOversizeReq6 [fragmentedFrame6] .sent) q' := by
  rintro ⟨q', _, _, _, hdf, _⟩
  have h1 := hdf rfl rfl
  rcases h1 with ⟨_, _, hall⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · have hcf := hall fragmentedFrame6 List.mem_cons_self
    revert hcf
    unfold fragmentedFrame6 chainHasFragment v6NextHeader v6Payload hostIp6 peerIp6 byteAt
    decide +kernel
  all_goals cases hc

/-! ## R3-C6: `Answer4` outbound reply key & `Carries4Reply` / `Step.out` IPv4 fragmentation -/

/-- Outbound path key from host `H` to peer `P` (TOS 0). -/
def kOutHP : PathKey := ⟨false, hostIp4, peerIp4, 0⟩

/-- Host paths with reduced PMTU = 576 cached on the outbound key `kOutHP` (while
the reversed inbound key `⟨false, peerIp4, hostIp4, 0⟩` still defaults to 1500). -/
def pmtu576Paths : HostPaths :=
  ⟨[], [], [], [⟨kOutHP, 576, some 0, none⟩]⟩

def pmtu576State : State := { initState with paths := pmtu576Paths }

/-- Helper: appending `2 * k` zero wire octets leaves `(Wire.words16 _).sum` unchanged. -/
private theorem words16_sum_append_zeros :
    ∀ (xs : Wire.Bytes) (k : Nat), xs.length % 2 = 0 →
      (Wire.words16 (xs ++ List.replicate (2 * k) ⟨0#8⟩)).sum = (Wire.words16 xs).sum
  | [], 0, _ => rfl
  | [], k + 1, _ => by
    have hrep : List.replicate (2 * (k + 1)) (⟨0#8⟩ : Wire.Byte) =
        ⟨0#8⟩ :: ⟨0#8⟩ :: List.replicate (2 * k) ⟨0#8⟩ := by
      have : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [this]; rfl
    have h0 : (⟨0#8⟩ : Wire.Byte).val = 0 := rfl
    simp only [List.nil_append, hrep, Wire.words16, List.sum_cons, h0, Nat.zero_mul,
      Nat.add_zero, Nat.zero_add]
    exact words16_sum_append_zeros [] k rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, k, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, Wire.words16, List.sum_cons]
    rw [words16_sum_append_zeros rest k hrest]

/-- Helper: appending `2 * k` zero octets leaves `Wire.onesSum (toWire _)` unchanged. -/
private theorem onesSum_append_zeros (xs : List UInt8) (k : Nat) (heven : xs.length % 2 = 0) :
    Wire.onesSum (toWire (xs ++ List.replicate (2 * k) 0)) = Wire.onesSum (toWire xs) := by
  have htw : toWire (xs ++ List.replicate (2 * k) 0) =
      toWire xs ++ List.replicate (2 * k) ⟨0#8⟩ := by
    unfold toWire
    rw [List.map_append, List.map_replicate]
    rfl
  unfold Wire.onesSum
  rw [htw, words16_sum_append_zeros (toWire xs) k (by unfold toWire; simp [heven])]

/-- Helper: `overwrite` inside prefix `hdr` distributes over `hdr ++ tail`. -/
private theorem overwrite_append_left (hdr tail v : List UInt8) (off : Nat)
    (h : off + v.length ≤ hdr.length) :
    overwrite (hdr ++ tail) off v = overwrite hdr off v ++ tail := by
  unfold overwrite
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h]
  simp only [List.append_assoc]

/-- Helper: `withChecksum` on an 8-byte header followed by `2 * k` zero octets. -/
private theorem withChecksum_echo_zeros (hdr : List UInt8) (k : Nat)
    (hlen : hdr.length = 8) (hck : hdr = withChecksum hdr 2) :
    hdr ++ List.replicate (2 * k) 0 = withChecksum (hdr ++ List.replicate (2 * k) 0) 2 := by
  have hz : overwrite (hdr ++ List.replicate (2 * k) 0) 2 [0, 0] =
      overwrite hdr 2 [0, 0] ++ List.replicate (2 * k) 0 :=
    overwrite_append_left hdr _ [0, 0] 2 (by simp [hlen])
  have hlenZ : (overwrite hdr 2 [0, 0]).length = 8 := by
    unfold overwrite; simp [hlen]
  have hsum :
      Wire.internetChecksum (toWire (overwrite (hdr ++ List.replicate (2 * k) 0) 2 [0, 0])) =
      Wire.internetChecksum (toWire (overwrite hdr 2 [0, 0])) := by
    unfold Wire.internetChecksum
    rw [hz, onesSum_append_zeros _ k (by omega)]
  have hnatLen : (natBytes 2 (Wire.internetChecksum (toWire (overwrite hdr 2 [0, 0])))).length = 2 := by
    simp [natBytes]
  unfold withChecksum at hck ⊢
  dsimp only at hck ⊢
  rw [hsum, hz, overwrite_append_left _ _ _ 2 (by rw [hlenZ, hnatLen]; omega)]
  exact congrArg (· ++ List.replicate (2 * k) 0) hck

/-- 600-byte IPv4 Echo Request from peer `P` to host `H` (20-byte header + 8-byte ICMP + 572 zeros). -/
def echoReqHdr600 : List UInt8 :=
  withChecksum [0x45, 0, 0x02, 0x58, 0, 61, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def echoReqIcmpHdr : List UInt8 := withChecksum [8, 0, 0, 0, 0, 1, 0, 1] 2

def echoReq600 : List UInt8 := echoReqHdr600 ++ echoReqIcmpHdr ++ List.replicate 572 0

/-- 576-byte truncated IPv4 Echo Reply from host `H` to peer `P` (20-byte header + 8-byte ICMP + 548 zeros). -/
def echoRepHdr576 : List UInt8 :=
  withChecksum [0x45, 0, 0x02, 0x40, 0, 62, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def echoRepIcmpHdr : List UInt8 := withChecksum [0, 0, 0, 0, 0, 1, 0, 1] 2

def echoRep576 : List UInt8 := echoRepHdr576 ++ echoRepIcmpHdr ++ List.replicate 548 0

def echoRepFrame576 : StackBoundary.Frame := ⟨peerIp4, echoRep576, 0⟩

/-- Positive witness 1 (R3-C6): on reduced-PMTU (`576`) outbound path `kOutHP`
(while inbound key misses at `1500`), peer `P`'s 600-byte Echo Request is answered
by `Step.icmp4` with a 576-byte truncated Echo Reply that THEN succeeds in `Step.out`
with zero deadlock! -/
theorem r3_c6_positive_reduced_pmtu_echo_reply_and_out :
    pmtu576Paths.sendLimit testCfg ⟨false, peerIp4, hostIp4, 0⟩ = 1500 ∧
    pmtu576Paths.sendLimit testCfg kOutHP = 576 ∧
    ∃ dRep,
      Step testCfg testCh pmtu576State
        (.icmp4 10 echoReq600 .unicast .none (.reply dRep) [echoRepFrame576])
        { pmtu576State with owed := [echoRepFrame576] } ∧
      Step testCfg testCh { pmtu576State with owed := [echoRepFrame576] }
        (.out 11 echoRepFrame576)
        { pmtu576State with sent4 := [(11, dRep)] } := by
  have hlimIn : pmtu576Paths.sendLimit testCfg ⟨false, peerIp4, hostIp4, 0⟩ = 1500 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
      pmtu576Paths kOutHP testCfg peerIp4 hostIp4
    decide +kernel
  have hlimOut : pmtu576Paths.sendLimit testCfg kOutHP = 576 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
      pmtu576Paths kOutHP testCfg peerIp4 hostIp4
    decide +kernel
  have hreqBodyLen : (echoReqIcmpHdr ++ List.replicate 572 0).length = 580 := by
    have h8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
    rw [List.length_append, List.length_replicate, h8]
  have hrepBodyLen : (echoRepIcmpHdr ++ List.replicate 548 0).length = 556 := by
    have h8 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    rw [List.length_append, List.length_replicate, h8]
  have hreqEq : echoReq600 = echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0) := by
    simp only [echoReq600, List.append_assoc]
  have hrepEq : echoRep576 = echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0) := by
    simp only [echoRep576, List.append_assoc]
  let dReq : Ipv4Datagram :=
    ⟨⟨5#4, 0#8, 600#16, 61#16, false, false, false, 0#13, 64#8, 1#8,
      BitVec.ofNat 16 (v4Checksum echoReqHdr600), addr4 peerIp4, addr4 hostIp4, []⟩,
     echoReqIcmpHdr ++ List.replicate 572 0⟩
  let dRep : Ipv4Datagram :=
    ⟨⟨5#4, 0#8, 576#16, 62#16, false, false, false, 0#13, 64#8, 1#8,
      BitVec.ofNat 16 (v4Checksum echoRepHdr576), addr4 hostIp4, addr4 peerIp4, []⟩,
     echoRepIcmpHdr ++ List.replicate 548 0⟩
  have hreqMean : ipv4Meaning echoReq600 false testCh.timestampOption = some dReq := by
    rw [hreqEq]
    have hm := ipv4Meaning_hdr20 echoReqHdr600 (echoReqIcmpHdr ++ List.replicate 572 0)
      false testCh.timestampOption
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by rw [hreqBodyLen]; unfold echoReqHdr600; decide +kernel)
    have hfields :
        v4Tos echoReqHdr600 = 0 ∧ v4Identification echoReqHdr600 = 61 ∧
        v4ReservedFlag echoReqHdr600 = false ∧ v4DF echoReqHdr600 = false ∧
        v4MF echoReqHdr600 = false ∧ v4FragmentOffset echoReqHdr600 = 0 ∧
        v4Ttl echoReqHdr600 = 64 ∧ v4Protocol echoReqHdr600 = 1 ∧
        BitVec.ofNat 32 (v4Src echoReqHdr600) = addr4 peerIp4 ∧
        BitVec.ofNat 32 (v4Dst echoReqHdr600) = addr4 hostIp4 := by
      unfold echoReqHdr600 peerIp4 hostIp4; decide +kernel
    rcases hfields with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
    rw [hreqBodyLen, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at hm
    exact hm
  have hrepMean : ∀ orig ts, ipv4Meaning echoRep576 orig ts = some dRep := by
    intro orig ts
    rw [hrepEq]
    have hm := ipv4Meaning_hdr20 echoRepHdr576 (echoRepIcmpHdr ++ List.replicate 548 0) orig ts
      (by unfold echoRepHdr576; decide +kernel)
      (by unfold echoRepHdr576; decide +kernel)
      (by unfold echoRepHdr576; decide +kernel)
      (by rw [hrepBodyLen]; unfold echoRepHdr576; decide +kernel)
    have hfields :
        v4Tos echoRepHdr576 = 0 ∧ v4Identification echoRepHdr576 = 62 ∧
        v4ReservedFlag echoRepHdr576 = false ∧ v4DF echoRepHdr576 = false ∧
        v4MF echoRepHdr576 = false ∧ v4FragmentOffset echoRepHdr576 = 0 ∧
        v4Ttl echoRepHdr576 = 64 ∧ v4Protocol echoRepHdr576 = 1 ∧
        BitVec.ofNat 32 (v4Src echoRepHdr576) = addr4 hostIp4 ∧
        BitVec.ofNat 32 (v4Dst echoRepHdr576) = addr4 peerIp4 := by
      unfold echoRepHdr576 peerIp4 hostIp4; decide +kernel
    rcases hfields with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
    rw [hrepBodyLen, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at hm
    exact hm
  have hrepEnc : Ipv4Encodes dRep echoRep576 := by
    refine ⟨?_, ?_, ?_, (fun _ h => nomatch h), hrepMean true true⟩
    · rw [hrepEq]
      exact ipv4Valid_hdr20 echoRepHdr576 (echoRepIcmpHdr ++ List.replicate 548 0) true
        (by unfold echoRepHdr576; decide +kernel)
        (by unfold echoRepHdr576; decide +kernel)
        (by unfold echoRepHdr576; decide +kernel)
        (by rw [hrepBodyLen]; unfold echoRepHdr576; decide +kernel)
        (by unfold echoRepHdr576; decide +kernel)
        (Or.inl (by unfold echoRepHdr576; decide +kernel))
        (by unfold ChecksumVerifies echoRepHdr576; decide +kernel)
    · rw [hrepEq, List.length_append, hrepBodyLen]
      have hl : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
      have htl : v4TotalLength (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = 576 := by
        unfold v4TotalLength be16
        rw [beNat_append_left echoRepHdr576 _ 2 2 (by omega)]
        unfold echoRepHdr576; decide +kernel
      rw [hl, htl]
    · rw [hrepEq]
      have hhl : v4HeaderLen (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = 20 := by
        unfold v4HeaderLen v4Ihl byteAt
        rw [List.getElem?_append_left (by unfold echoRepHdr576; decide +kernel)]
        unfold echoRepHdr576; decide +kernel
      rw [hhl, List.take_left' (by unfold echoRepHdr576; decide +kernel)]
      unfold echoRepHdr576; decide +kernel
  have hreqAcc : Accepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
    rw [hreqEq]
    exact accepted4_hdr20 testCfg echoReqHdr600 (echoReqIcmpHdr ++ List.replicate 572 0)
      .unicast testCh.timestampOption
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by rw [hreqBodyLen]; unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold ChecksumVerifies echoReqHdr600; decide +kernel)
      (by unfold Addressed4 testCfg echoReqHdr600 hostIp4 dirBcast4; decide +kernel)
  have hreqProto : v4Protocol echoReq600 = 1 := by
    rw [hreqEq]; unfold v4Protocol byteAt
    rw [List.getElem?_append_left (by unfold echoReqHdr600; decide +kernel)]
    unfold echoReqHdr600; decide +kernel
  have hreqPayload : payload4 echoReq600 = echoReqIcmpHdr ++ List.replicate 572 0 := by
    rw [hreqEq]; unfold payload4 slice
    have hihl : v4Ihl (echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0)) = 5 := by
      unfold v4Ihl byteAt
      rw [List.getElem?_append_left (by unfold echoReqHdr600; decide +kernel)]
      unfold echoReqHdr600; decide +kernel
    have htl : v4TotalLength (echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0)) = 600 := by
      unfold v4TotalLength be16
      rw [beNat_append_left echoReqHdr600 _ 2 2 (by unfold echoReqHdr600; decide +kernel)]
      unfold echoReqHdr600; decide +kernel
    rw [hihl, htl, List.drop_left' (by unfold echoReqHdr600; decide +kernel)]
    exact List.take_of_length_le (by rw [hreqBodyLen])
  have hreqCk : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
    unfold ChecksumVerifies
    have h := onesSum_append_zeros echoReqIcmpHdr 286
      (by unfold echoReqIcmpHdr; decide +kernel)
    change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
    rw [h]
    unfold echoReqIcmpHdr; decide +kernel
  have hrepCk : ChecksumVerifies (echoRepIcmpHdr ++ List.replicate 548 0) := by
    unfold ChecksumVerifies
    have h := onesSum_append_zeros echoRepIcmpHdr 274
      (by unfold echoRepIcmpHdr; decide +kernel)
    change Wire.onesSum (toWire (echoRepIcmpHdr ++ List.replicate (2 * 274) 0)) = 65535
    rw [h]
    unfold echoRepIcmpHdr; decide +kernel
  have hreqIcmpMean : icmp4Meaning (echoReqIcmpHdr ++ List.replicate 572 0) =
      some (.echo 0#8 1#16 1#16 (List.replicate 572 0)) := by
    have hlen8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
    have ht : icmpType (echoReqIcmpHdr ++ List.replicate 572 0) = 8 := by
      unfold icmpType byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    have hc : icmpCode (echoReqIcmpHdr ++ List.replicate 572 0) = 0 := by
      unfold icmpCode byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    have hid : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 4 = 1 := by
      unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 4 2 (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    have hsq : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 6 = 1 := by
      unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 6 2 (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    unfold icmp4Meaning
    simp only [hreqBodyLen, ht, hc, hid, hsq, List.drop_left' hlen8]
    rfl
  have hrepIcmpMean : icmp4Meaning (echoRepIcmpHdr ++ List.replicate 548 0) =
      some (.echoReply 0#8 1#16 1#16 (List.replicate 548 0)) := by
    have hlen8 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    have ht : icmpType (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpType byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hc : icmpCode (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpCode byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hid : be16 (echoRepIcmpHdr ++ List.replicate 548 0) 4 = 1 := by
      unfold be16; rw [beNat_append_left echoRepIcmpHdr _ 4 2 (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hsq : be16 (echoRepIcmpHdr ++ List.replicate 548 0) 6 = 1 := by
      unfold be16; rw [beNat_append_left echoRepIcmpHdr _ 6 2 (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    unfold icmp4Meaning
    simp only [hrepBodyLen, ht, hc, hid, hsq, List.drop_left' hlen8]
    rfl
  have hrepIcmpEnc : Icmp4Encodes (.echoReply 0#8 1#16 1#16 (List.replicate 548 0))
      (echoRepIcmpHdr ++ List.replicate 548 0) := by
    have hlen8 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    have ht0 : icmpType (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpType byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hc0 : icmpCode (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpCode byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    refine ⟨fun e => ?_, hrepIcmpMean, ?_, ?_, trivial, trivial⟩
    · cases e with
      | truncated =>
        simp only [Icmp4HasError, hrepBodyLen, ht0, icmp4MinLength]
        decide
      | badChecksum => intro h; exact h.2 hrepCk
      | trailingOctets =>
        simp only [Icmp4HasError, ht0, icmp4FixedLength]
        decide
      | undefinedCode =>
        simp only [Icmp4HasError, hrepBodyLen, ht0, hc0, icmp4CodeZeroTypes]
        decide
      | shortQuote =>
        simp only [Icmp4HasError, ht0]
        intro h; rcases h.1 with hc | hc | hc | hc | hc <;> cases hc
    · exact withChecksum_echo_zeros echoRepIcmpHdr 274 hlen8
        (by unfold echoRepIcmpHdr; decide +kernel)
    · intro k hk
      simp only [ht0, hc0, icmp4UnusedOctets] at hk
      cases hk
  have hkeyRep : key4Datagram dRep = kOutHP := by
    unfold key4Datagram kOutHP dRep hostIp4 peerIp4; decide +kernel
  have hkeyRepBytes : key4 echoRep576 = kOutHP := by
    rw [hrepEq]
    have hlen : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
    have hs : source4 (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = hostIp4 := by
      unfold source4 slice
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
      unfold echoRepHdr576 hostIp4; decide +kernel
    have hd : destination4 (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = peerIp4 := by
      unfold destination4 slice
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
      unfold echoRepHdr576 peerIp4; decide +kernel
    have ht : v4Tos (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = 0 := by
      unfold v4Tos byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepHdr576; decide +kernel
    unfold Whole.key4 kOutHP; rw [hs, hd, ht]
  have hdstReq : destination4 echoReq600 = hostIp4 := by
    rw [hreqEq]
    have hlen : echoReqHdr600.length = 20 := by unfold echoReqHdr600; decide +kernel
    unfold destination4 slice
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
    unfold echoReqHdr600 hostIp4; decide +kernel
  refine ⟨hlimIn, hlimOut, dRep, ?_, ?_⟩
  · have hrecvIcmp : RecvIcmp4 testCfg echoReq600 .unicast .none testCh.timestampOption := by
      rintro ⟨_, q, prot, hq, _⟩
      rw [hreqPayload] at hq
      have hm : icmp4Message (echoReqIcmpHdr ++ List.replicate 572 0) =
          .echo 0#8 1#16 1#16 (List.replicate 572 0) := by
        unfold icmp4Message
        have hlen8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
        have ht : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 0 = 8 := by
          unfold byteAt; rw [List.getElem?_append_left (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        have hc : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 1 = 0 := by
          unfold byteAt; rw [List.getElem?_append_left (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        have hid : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 4 = 1 := by
          unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 4 2 (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        have hsq : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 6 = 1 := by
          unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 6 2 (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        simp only [ht, hc, hid, hsq, List.drop_left' hlen8]
      rw [hm] at hq; cases hq
    have hiacc : IcmpAccepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
      have ht8 : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 0 = 8 := by
        unfold byteAt
        rw [List.getElem?_append_left (by unfold echoReqIcmpHdr; decide +kernel)]
        unfold echoReqIcmpHdr; decide +kernel
      refine ⟨hreqAcc, hreqProto, fun spec => ?_⟩
      unfold ValidIcmp ValidChecksum Control.checksumBytes control4
      dsimp only
      rw [hreqPayload, hreqBodyLen]
      exact ⟨hreqCk, by decide, Or.inr (Or.inr (Or.inl ht8))⟩
    have hnoErrReq : ∀ e, ¬ Icmp4HasError dReq.payload e := by
      have hlen : (echoReqIcmpHdr ++ List.replicate 572 0).length = 580 := by
        rw [List.length_append, show echoReqIcmpHdr.length = 8 by decide, List.length_replicate]
      have h0 : icmpType (echoReqIcmpHdr ++ List.replicate 572 0) = 8 := by
        unfold icmpType byteAt; rw [List.getElem?_append_left (by decide)]; decide
      have h1 : icmpCode (echoReqIcmpHdr ++ List.replicate 572 0) = 0 := by
        unfold icmpCode byteAt; rw [List.getElem?_append_left (by decide)]; decide
      have hck : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
        unfold ChecksumVerifies
        have h := onesSum_append_zeros echoReqIcmpHdr 286
          (by unfold echoReqIcmpHdr; decide +kernel)
        change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
        rw [h]; unfold echoReqIcmpHdr; decide +kernel
      intro e; cases e with
      | truncated =>
        intro h
        have hm8 : icmp4MinLength 8 = 8 := by decide
        simp only [Icmp4HasError, dReq, hlen, h0, hm8] at h; omega
      | badChecksum =>
        intro h; exact h.2 hck
      | trailingOctets =>
        intro h; simp only [Icmp4HasError, dReq, h0, icmp4FixedLength] at h; exact Bool.noConfusion h.1
      | undefinedCode =>
        intro h; simp only [Icmp4HasError, dReq, h1] at h; exact h.2.2 rfl
      | shortQuote =>
        intro h; simp only [Icmp4HasError, dReq, h0] at h; omega
    refine ⟨hreqProto, hreqAcc, hrecvIcmp, pmtu576Paths, ⟨fun _ => ?_, fun h => absurd hiacc h⟩,
      by simp only [pmtu576State, initState, List.nil_append]⟩
    refine ⟨dReq, hreqMean, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoErrReq e)⟩⟩
    refine ⟨.echo 0#8 1#16 1#16 (List.replicate 572 0), some hostIp4,
      hreqIcmpMean, by rw [hdstReq]; exact specDest_hostIp4,
      false, none, none, 0, 0, ?_, Or.inl ⟨?_, (fun h => nomatch h)⟩, rfl⟩
    · refine ⟨?_, ?_, hreqIcmpMean, Or.inl ⟨dRep, rfl, ?_, ?_, ?_⟩⟩
      · intro _; unfold hostAddresses testCfg hostIp4; decide +kernel
      · intro _; rfl
      · dsimp only [Ipv4HostMaySend, dRep]
        refine ⟨by decide,
          Or.inl (by
            unfold hostAddresses testCfg v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
              hostIp4 dirBcast4
            decide +kernel),
          by unfold v4IsThisNetwork peerIp4; decide +kernel,
          (fun _ => by unfold v4IsLoopback hostIp4 peerIp4; decide +kernel),
          (fun h => nomatch h)⟩
      · dsimp only [dRep]; unfold hostAddresses testCfg dirBcast4 peerIp4; decide +kernel
      · dsimp only [EchoReplyFor, dRep, dReq]
        refine ⟨⟨echoRep576, hrepEnc⟩, ⟨rfl, rfl⟩, by decide,
          by unfold v4IsThisNetwork peerIp4; decide +kernel,
          by unfold v4IsThisNetwork peerIp4; decide +kernel,
          by unfold v4IsLoopback peerIp4; decide +kernel,
          by unfold v4IsLimitedBroadcast peerIp4; decide +kernel,
          by unfold v4IsMulticast peerIp4; decide +kernel,
          by unfold v4IsClassE v4IsLimitedBroadcast peerIp4; decide +kernel,
          0#8, 1#16, 1#16, List.replicate 572 0, List.replicate 548 0,
          hreqIcmpMean, rfl, rfl, hrepIcmpEnc, ?_, rfl⟩
        have hkEq : ∀ (d : Ipv4Datagram), d.header.src = addr4 hostIp4 →
            d.header.dst = addr4 peerIp4 → d.header.tos = 0#8 → key4Datagram d = kOutHP := by
          intro d hs hd ht
          unfold key4Datagram
          rw [hs, hd, ht]
          unfold kOutHP hostIp4 peerIp4; decide +kernel
        have hpathsEq : pmtu576State.paths = pmtu576Paths := rfl
        rw [hpathsEq, hkEq]
        · rw [hlimOut]
          have hmin : min testCfg.mtu4 576 = 576 := by unfold testCfg; decide
          rw [hmin]
          have hgt : ¬ ((5#4).toNat * 4 + 8 + (List.replicate 572 (0 : UInt8)).length ≤ 576) := by
            simp only [List.length_replicate]; decide
          simp only [Bool.false_eq_true, ↓reduceIte, hgt]
          refine ⟨⟨List.replicate 24 0, by rw [← List.replicate_add]⟩, by decide⟩
        · rfl
        · rfl
        · rfl
    · have hmin : min testCfg.mtu4 (pmtu576Paths.sendLimit testCfg (key4Datagram dRep)) = 576 := by
        rw [hkeyRep, hlimOut]; unfold testCfg; decide
      change Carries4Reply (min testCfg.mtu4 (pmtu576Paths.sendLimit testCfg (key4Datagram dRep)))
        dRep [echoRepFrame576]
      rw [hmin]
      refine Or.inl ⟨echoRepFrame576, rfl, ⟨hrepEnc, rfl⟩, ?_⟩
      have hlen576 : echoRep576.length = 576 := by
        have h20 : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
        rw [hrepEq, List.length_append, h20, hrepBodyLen]
      simp only [echoRepFrame576, hlen576, Nat.le_refl]
  · have hlen576 : echoRep576.length = 576 := by
      have h20 : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
      rw [hrepEq, List.length_append, h20, hrepBodyLen]
    have hnot6 : decide (echoRepFrame576.bytes.length ≥ 40 ∧
        FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨_, h6⟩
      have hb0 : FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 = 0x45 := by
        simp only [echoRepFrame576]
        rw [hrepEq]; unfold FictionetSpec.Ip.byteAt
        rw [List.getElem?_append_left (by unfold echoRepHdr576; decide +kernel)]
        unfold echoRepHdr576; decide +kernel
      rw [hb0] at h6
      cases h6
    have hdir : direct testCfg kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
      unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel
    refine ⟨[], pmtu576Paths, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hlen576]
      unfold testCfg; decide
    · change echoRepFrame576.bytes.length ≤ pmtu576Paths.sendLimit testCfg
        (if decide (echoRepFrame576.bytes.length ≥ 40 ∧
            FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) then
          key6 echoRepFrame576.bytes else key4 echoRepFrame576.bytes)
      rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hkeyRepBytes, hlimOut, hlen576]
      exact Nat.le_refl 576
    · change FirstHop testCfg pmtu576Paths
        (if decide (echoRepFrame576.bytes.length ≥ 40 ∧
            FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) then
          key6 echoRepFrame576.bytes else key4 echoRepFrame576.bytes)
        echoRepFrame576.nextHop
      rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hkeyRepBytes]
      exact FirstHop.onLink hdir
    · change CacheAfterSend testCfg pmtu576Paths
        (if decide (echoRepFrame576.bytes.length ≥ 40 ∧
            FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) then
          key6 echoRepFrame576.bytes else key4 echoRepFrame576.bytes)
        echoRepFrame576.nextHop pmtu576Paths
      rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hkeyRepBytes]
      exact cacheAfterSend_direct testCfg pmtu576Paths kOutHP peerIp4 hdir
    · rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨dRep, hrepMean false testCh.timestampOption, ?_,
        by simp only [pmtu576State, initState, dRep, BitVec.toNat_ofNat, Nat.reducePow,
          Nat.zero_mod, ↓reduceIte, List.nil_append]⟩
      refine ⟨by unfold testCfg; decide, fun i j t1 t2 d1 d2 hij hi hj => ?_⟩
      exfalso
      cases i with
      | zero =>
        cases j with
        | zero => exact hij rfl
        | succ j' =>
          simp only [pmtu576State, initState, dRep, BitVec.toNat_ofNat, Nat.reducePow,
            Nat.zero_mod, ↓reduceIte, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_nil] at hj
          cases hj
      | succ i' =>
        simp only [pmtu576State, initState, dRep, BitVec.toNat_ofNat, Nat.reducePow,
          Nat.zero_mod, ↓reduceIte, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_nil] at hi
        cases hi

/-- Minimum-MTU (`cfg.mtu4 = 68`) host config. -/
def cfg68 : HostConfig := { testCfg with mtu4 := 68 }

/-- 76-byte ICMPv4 Port Unreachable payload (8-byte ICMP header + 68-byte quote of
a 60-byte-header + 8-byte-data offending datagram). -/
def errPayload76 : List UInt8 :=
  withChecksum ([3, 3, 0, 0, 0, 0, 0, 0, 0x4F, 0, 0, 68, 0, 1, 0, 0, 64, 17, 0, 0,
    192, 0, 2, 1, 192, 0, 2, 2] ++ List.replicate 48 0) 2

def errOrigHdr96 : List UInt8 :=
  withChecksum [0x45, 0, 0, 96, 0, 88, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def errOrig96 : List UInt8 := errOrigHdr96 ++ errPayload76

/-- Fragment 0 of `errOrig96`: 20-byte header (TL=68, ID=88, MF=1, off=0) + 48 bytes. -/
def errFrag0Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 68, 0, 88, 0x20, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def errFrag0Bytes : List UInt8 := errFrag0Hdr ++ errPayload76.take 48

/-- Fragment 1 of `errOrig96`: 20-byte header (TL=48, ID=88, MF=0, off=6) + 28 bytes. -/
def errFrag1Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 48, 0, 88, 0x00, 6, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def errFrag1Bytes : List UInt8 := errFrag1Hdr ++ errPayload76.drop 48

def errFrag0Frame : StackBoundary.Frame := ⟨peerIp4, errFrag0Bytes, 0⟩
def errFrag1Frame : StackBoundary.Frame := ⟨peerIp4, errFrag1Bytes, 0⟩

/-- Positive witness 2 (R3-C6): on a 68-octet minimum-MTU link (`cfg68`), a 96-byte
IPv4 ICMP error fragments via `Carries4Reply 68` into 2 fragments `≤ 68` bytes, and
BOTH fragments leave sequentially via `Step.out` (the second fragment has
`fragmentOffset = 6 > 0`, so `Ipv4IdentificationUnique` does NOT falsely reject it!). -/
theorem r3_c6_positive_mtu68_carries4reply_frag_and_out :
    ∃ (errDg f0Dg f1Dg : Ipv4Datagram),
      Carries4Reply 68 errDg [errFrag0Frame, errFrag1Frame] ∧
      f1Dg.header.fragmentOffset.toNat = 6 ∧
      Step cfg68 testCh { initState with owed := [errFrag0Frame, errFrag1Frame] }
        (.out 10 errFrag0Frame)
        { initState with owed := [errFrag1Frame], sent4 := [(10, f0Dg)] } ∧
      Step cfg68 testCh { initState with owed := [errFrag1Frame], sent4 := [(10, f0Dg)] }
        (.out 11 errFrag1Frame)
        { initState with owed := [], sent4 := [(10, f0Dg)] } := by
  cases hmOrig : ipv4Meaning errOrig96 true with
  | none => exfalso; revert hmOrig; unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel
  | some errDg =>
    cases hm0 : ipv4Meaning errFrag0Bytes true with
    | none => exfalso; revert hm0; unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
    | some f0Dg =>
      cases hm1 : ipv4Meaning errFrag1Bytes true with
      | none => exfalso; revert hm1; unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
      | some f1Dg =>
        have hEncOrig : Ipv4Encodes errDg errOrig96 := by
          refine ⟨?_,
            by unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel,
            by unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel, ?_, hmOrig⟩
          · exact ipv4Valid_hdr20 errOrigHdr96 errPayload76 true
              (by unfold errOrigHdr96; decide +kernel)
              (by unfold errOrigHdr96; decide +kernel)
              (by unfold errOrigHdr96; decide +kernel)
              (by unfold errOrigHdr96 errPayload76; decide +kernel)
              (by unfold errOrigHdr96; decide +kernel)
              (Or.inl (by unfold errOrigHdr96; decide +kernel))
              (by unfold ChecksumVerifies errOrigHdr96; decide +kernel)
          · have hno : errDg.header.options = [] := by
              have h1 : (ipv4Meaning errOrig96 true).map (·.header.options.isEmpty) = some true := by
                unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel
              rw [hmOrig] at h1
              simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
              exact h1
            rw [hno]; intro _ hm; cases hm
        have hEnc0 : Ipv4Encodes f0Dg errFrag0Bytes := by
          refine ⟨?_,
            by unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel,
            by unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel, ?_, hm0⟩
          · exact ipv4Valid_hdr20 errFrag0Hdr (errPayload76.take 48) true
              (by unfold errFrag0Hdr; decide +kernel)
              (by unfold errFrag0Hdr; decide +kernel)
              (by unfold errFrag0Hdr; decide +kernel)
              (by unfold errFrag0Hdr errPayload76; decide +kernel)
              (by unfold errFrag0Hdr; decide +kernel)
              (Or.inr (by unfold errPayload76; decide +kernel))
              (by unfold ChecksumVerifies errFrag0Hdr; decide +kernel)
          · have hno : f0Dg.header.options = [] := by
              have h1 : (ipv4Meaning errFrag0Bytes true).map (·.header.options.isEmpty) = some true := by
                unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
              rw [hm0] at h1
              simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
              exact h1
            rw [hno]; intro _ hm; cases hm
        have hEnc1 : Ipv4Encodes f1Dg errFrag1Bytes := by
          refine ⟨?_,
            by unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel,
            by unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel, ?_, hm1⟩
          · exact ipv4Valid_hdr20 errFrag1Hdr (errPayload76.drop 48) true
              (by unfold errFrag1Hdr; decide +kernel)
              (by unfold errFrag1Hdr; decide +kernel)
              (by unfold errFrag1Hdr; decide +kernel)
              (by unfold errFrag1Hdr errPayload76; decide +kernel)
              (by unfold errFrag1Hdr; decide +kernel)
              (Or.inl (by unfold errFrag1Hdr; decide +kernel))
              (by unfold ChecksumVerifies errFrag1Hdr; decide +kernel)
          · have hno : f1Dg.header.options = [] := by
              have h1 : (ipv4Meaning errFrag1Bytes true).map (·.header.options.isEmpty) = some true := by
                unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
              rw [hm1] at h1
              simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
              exact h1
            rw [hno]; intro _ hm; cases hm
        have hOrigProps : errDg.header.df = false ∧ errDg.header.totalLength.toNat = 96 ∧
            errDg.header.fragmentOffset.toNat = 0 ∧ errDg.header.mf = false ∧
            errDg.header.tos = 0#8 ∧ errDg.header.identification = 88#16 ∧
            errDg.header.ttl = 64#8 ∧ errDg.header.protocol = 1#8 ∧
            errDg.header.src = addr4 hostIp4 ∧ errDg.header.dst = addr4 peerIp4 ∧
            errDg.header.options = [] ∧ errDg.payload = errPayload76 := by
          have h1 : (ipv4Meaning errOrig96 true).map
              (fun d => (d.header.df == false) && (d.header.totalLength.toNat == 96) &&
                (d.header.fragmentOffset.toNat == 0) && (d.header.mf == false) &&
                (d.header.tos == 0#8) && (d.header.identification == 88#16) &&
                (d.header.ttl == 64#8) && (d.header.protocol == 1#8) &&
                (d.header.src == addr4 hostIp4) && (d.header.dst == addr4 peerIp4) &&
                d.header.options.isEmpty && (d.payload == errPayload76)) = some true := by
            unfold errOrig96 errOrigHdr96 errPayload76 hostIp4 peerIp4; decide +kernel
          rw [hmOrig] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        have h0Props : f0Dg.header.df = false ∧ f0Dg.header.reservedFlag = false ∧
            f0Dg.header.totalLength.toNat = 68 ∧ f0Dg.header.ihl.toNat = 5 ∧
            f0Dg.header.fragmentOffset.toNat = 0 ∧ f0Dg.header.mf = true ∧
            f0Dg.header.tos = 0#8 ∧ f0Dg.header.identification = 88#16 ∧
            f0Dg.header.ttl = 64#8 ∧ f0Dg.header.protocol = 1#8 ∧
            f0Dg.header.src = addr4 hostIp4 ∧ f0Dg.header.dst = addr4 peerIp4 ∧
            f0Dg.header.options = [] ∧ f0Dg.payload = errPayload76.take 48 := by
          have h1 : (ipv4Meaning errFrag0Bytes true).map
              (fun d => (d.header.df == false) && (d.header.reservedFlag == false) &&
                (d.header.totalLength.toNat == 68) && (d.header.ihl.toNat == 5) &&
                (d.header.fragmentOffset.toNat == 0) && (d.header.mf == true) &&
                (d.header.tos == 0#8) && (d.header.identification == 88#16) &&
                (d.header.ttl == 64#8) && (d.header.protocol == 1#8) &&
                (d.header.src == addr4 hostIp4) && (d.header.dst == addr4 peerIp4) &&
                d.header.options.isEmpty && (d.payload == errPayload76.take 48)) = some true := by
            unfold errFrag0Bytes errFrag0Hdr errPayload76 hostIp4 peerIp4; decide +kernel
          rw [hm0] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        have h1Props : f1Dg.header.df = false ∧ f1Dg.header.reservedFlag = false ∧
            f1Dg.header.totalLength.toNat = 48 ∧ f1Dg.header.ihl.toNat = 5 ∧
            f1Dg.header.fragmentOffset.toNat = 6 ∧ f1Dg.header.mf = false ∧
            f1Dg.header.tos = 0#8 ∧ f1Dg.header.identification = 88#16 ∧
            f1Dg.header.ttl = 64#8 ∧ f1Dg.header.protocol = 1#8 ∧
            f1Dg.header.src = addr4 hostIp4 ∧ f1Dg.header.dst = addr4 peerIp4 ∧
            f1Dg.header.options = [] ∧ f1Dg.payload = errPayload76.drop 48 := by
          have h1 : (ipv4Meaning errFrag1Bytes true).map
              (fun d => (d.header.df == false) && (d.header.reservedFlag == false) &&
                (d.header.totalLength.toNat == 48) && (d.header.ihl.toNat == 5) &&
                (d.header.fragmentOffset.toNat == 6) && (d.header.mf == false) &&
                (d.header.tos == 0#8) && (d.header.identification == 88#16) &&
                (d.header.ttl == 64#8) && (d.header.protocol == 1#8) &&
                (d.header.src == addr4 hostIp4) && (d.header.dst == addr4 peerIp4) &&
                d.header.options.isEmpty && (d.payload == errPayload76.drop 48)) = some true := by
            unfold errFrag1Bytes errFrag1Hdr errPayload76 hostIp4 peerIp4; decide +kernel
          rw [hm1] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        have h0MeanFalse : ipv4Meaning errFrag0Bytes false testCh.timestampOption = some f0Dg := by
          have heq : ipv4Meaning errFrag0Bytes false testCh.timestampOption =
              ipv4Meaning errFrag0Bytes true := by
            unfold errFrag0Bytes errFrag0Hdr errPayload76 testCh; decide +kernel
          rw [heq, hm0]
        have h1MeanFalse : ipv4Meaning errFrag1Bytes false testCh.timestampOption = some f1Dg := by
          have heq : ipv4Meaning errFrag1Bytes false testCh.timestampOption =
              ipv4Meaning errFrag1Bytes true := by
            unfold errFrag1Bytes errFrag1Hdr errPayload76 testCh; decide +kernel
          rw [heq, hm1]
        refine ⟨errDg, f0Dg, f1Dg, ?_, h1Props.2.2.2.2.1, ?_, ?_⟩
        · refine Or.inr ⟨by omega, [f0Dg, f1Dg], ?_, rfl, ?_⟩
          · refine ⟨hOrigProps.1, by simp, Nat.le_refl 68, ⟨errOrig96, hEncOrig⟩, ?_, ?_⟩
            · simp only [List.map, List.foldr, List.append_nil, h0Props.2.2.2.2.2.2.2.2.2.2.2.2.2,
                h1Props.2.2.2.2.2.2.2.2.2.2.2.2.2, hOrigProps.2.2.2.2.2.2.2.2.2.2.2,
                List.take_append_drop]
            · intro i f hget
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hpl0 : f0Dg.payload.length = 48 := by
                  rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold errPayload76; decide +kernel
                refine ⟨⟨errFrag0Bytes, hEnc0⟩,
                  (fun _ hc => by rw [hc] at hpl0; cases hpl0),
                  by simp, by simp [h0Props.2.2.2.2.1, hOrigProps.2.2.1],
                  (fun _ => ⟨h0Props.2.2.2.2.2.1, by omega⟩), (fun h => by simp at h),
                  by omega, by omega, by rw [h0Props.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.1],
                  by rw [h0Props.1, hOrigProps.1], h0Props.2.1,
                  by rw [h0Props.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.1],
                  (fun _ => by rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.2.1]),
                  (fun h => absurd rfl h)⟩
              | succ j =>
                cases j with
                | zero =>
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
                  subst hget
                  have hpl0 : f0Dg.payload.length = 48 := by
                    rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold errPayload76; decide +kernel
                  have hpl1 : f1Dg.payload.length = 28 := by
                    rw [h1Props.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold errPayload76; decide +kernel
                  refine ⟨⟨errFrag1Bytes, hEnc1⟩,
                    (fun _ hc => by rw [hc] at hpl1; cases hpl1),
                    by simp [hpl0], by simp [hpl0, h1Props.2.2.2.2.1, hOrigProps.2.2.1],
                    (fun h => by simp at h), (fun _ => by rw [h1Props.2.2.2.2.2.1, hOrigProps.2.2.2.1]),
                    by omega, by omega, by rw [h1Props.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.1],
                    by rw [h1Props.1, hOrigProps.1], h1Props.2.1,
                    by rw [h1Props.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.1],
                    (fun h => nomatch h),
                    (fun _ => by
                      rw [h1Props.2.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.2.1]
                      rfl)⟩
                | succ k => simp at hget
          · intro p hp
            simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨⟨hEnc0, by rw [h0Props.2.2.2.2.2.2.1]; rfl⟩,
                by dsimp only; unfold errFrag0Frame errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel⟩
            · exact ⟨⟨hEnc1, by rw [h1Props.2.2.2.2.2.2.1]; rfl⟩,
                by dsimp only; unfold errFrag1Frame errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel⟩
        · have hnot6 : decide (errFrag0Frame.bytes.length ≥ 40 ∧
              FictionetSpec.Ip.byteAt errFrag0Frame.bytes 0 / 16 = 6) = false := by
            unfold errFrag0Frame errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
          have hk : Whole.key4 errFrag0Bytes = kOutHP := by
            unfold Whole.key4 kOutHP errFrag0Bytes errFrag0Hdr errPayload76 hostIp4 peerIp4
            decide +kernel
          have hdir : direct cfg68 kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
            unfold direct cfg68 kOutHP testCfg hostIp4 peerIp4; decide +kernel
          refine ⟨[errFrag1Frame], initPaths, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold cfg68 errFrag0Frame errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag0Frame, hk]
            have hl68 : initPaths.sendLimit cfg68 kOutHP = 68 := by
              unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
                initPaths cfg68 testCfg kOutHP
              simp
            change errFrag0Bytes.length ≤ initPaths.sendLimit cfg68 kOutHP
            rw [hl68]
            unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag0Frame, hk]
            exact FirstHop.onLink hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag0Frame, hk]
            exact cacheAfterSend_direct cfg68 initPaths kOutHP peerIp4 hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨f0Dg, h0MeanFalse, ?_, ?_⟩
            · simp only [h0Props.2.2.2.2.1, ↓reduceIte]
              refine ⟨by unfold cfg68 testCfg; decide, fun i j t1 t2 d1 d2 hij hi hj => ?_⟩
              exfalso
              cases i with
              | zero =>
                cases j with
                | zero => exact hij rfl
                | succ j' => simp [initState] at hj
              | succ i' => simp [initState] at hi
            · simp [h0Props.2.2.2.2.1, initState]
        · have hnot6 : decide (errFrag1Frame.bytes.length ≥ 40 ∧
              FictionetSpec.Ip.byteAt errFrag1Frame.bytes 0 / 16 = 6) = false := by
            unfold errFrag1Frame errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
          have hk : Whole.key4 errFrag1Bytes = kOutHP := by
            unfold Whole.key4 kOutHP errFrag1Bytes errFrag1Hdr errPayload76 hostIp4 peerIp4
            decide +kernel
          have hdir : direct cfg68 kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
            unfold direct cfg68 kOutHP testCfg hostIp4 peerIp4; decide +kernel
          refine ⟨[], initPaths, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold cfg68 errFrag1Frame errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag1Frame, hk]
            have hl68 : initPaths.sendLimit cfg68 kOutHP = 68 := by
              unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
                initPaths cfg68 testCfg kOutHP
              simp
            change errFrag1Bytes.length ≤ initPaths.sendLimit cfg68 kOutHP
            rw [hl68]
            unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag1Frame, hk]
            exact FirstHop.onLink hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag1Frame, hk]
            exact cacheAfterSend_direct cfg68 initPaths kOutHP peerIp4 hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨f1Dg, h1MeanFalse, ?_, ?_⟩
            · simp only [h1Props.2.2.2.2.1, Nat.reduceEqDiff, ↓reduceIte, List.append_nil]
              refine ⟨by unfold cfg68 testCfg; decide, fun i j t1 t2 d1 d2 hij hi hj => ?_⟩
              exfalso
              cases i with
              | zero =>
                cases j with
                | zero => exact hij rfl
                | succ j' => simp at hj
              | succ i' => simp at hi
            · simp only [h1Props.2.2.2.2.1, Nat.reduceEqDiff, ↓reduceIte, List.append_nil]; rfl

/-- Unfragmented 600-byte Echo Reply (exceeding reduced PMTU = 576 on `kOutHP`). -/
def echoRepHdr600 : List UInt8 :=
  withChecksum [0x45, 0, 0x02, 0x58, 0, 63, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def echoRep600 : List UInt8 := echoRepHdr600 ++ echoRepIcmpHdr ++ List.replicate 572 0

def echoRepFrame600 : StackBoundary.Frame := ⟨peerIp4, echoRep600, 0⟩

/-- Negative witness (R3-C6): on the reduced-PMTU (`576`) path `kOutHP`, queuing
an unfragmented 600-byte Echo Reply fails `Carries4Reply 576`, fails `Answer4`,
AND fails `Step.out`. -/
theorem r3_c6_negative_unfrag600_rejected :
    (∀ d600, ¬ Carries4Reply 576 d600 [echoRepFrame600]) ∧
    (∀ d600, key4Datagram d600 = kOutHP →
      ¬ Answer4 testCfg testCh 10 pmtu576Paths echoReq600 .unicast
          (.reply d600) [echoRepFrame600] pmtu576Paths) ∧
    (¬ ∃ q', Step testCfg testCh { pmtu576State with owed := [echoRepFrame600] }
      (.out 11 echoRepFrame600) q') := by
  have hlen600 : echoRep600.length = 600 := by
    have h1 : echoRepHdr600.length = 20 := by unfold echoRepHdr600; decide +kernel
    have h2 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    rw [echoRep600, List.length_append, List.length_append, List.length_replicate, h1, h2]
  have hnoCarries : ∀ d600, ¬ Carries4Reply 576 d600 [echoRepFrame600] := by
    intro d600 hc
    rcases hc with ⟨f, hfs, _, hle⟩ | ⟨_, dgs, _, hlen, hall⟩
    · simp only [List.cons.injEq, and_true] at hfs; subst hfs
      simp only [echoRepFrame600, hlen600] at hle
      omega
    · cases dgs with
      | nil => simp at hlen
      | cons d0 ds =>
        cases ds with
        | nil =>
          have hmem : (d0, echoRepFrame600) ∈ List.zip [d0] [echoRepFrame600] := by simp
          have hle := (hall _ hmem).2
          simp only [echoRepFrame600, hlen600] at hle
          omega
        | cons _ _ => simp at hlen
  have hlimOut : pmtu576Paths.sendLimit testCfg kOutHP = 576 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
      pmtu576Paths kOutHP testCfg peerIp4 hostIp4
    decide +kernel
  refine ⟨hnoCarries, ?_, ?_⟩
  · intro d600 hk hans
    have hreqEq : echoReq600 = echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0) := by
      simp only [echoReq600, List.append_assoc]
    have hreqBodyLen : (echoReqIcmpHdr ++ List.replicate 572 0).length = 580 := by
      have h8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
      rw [List.length_append, List.length_replicate, h8]
    have hreqAcc : Accepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
      rw [hreqEq]
      exact accepted4_hdr20 testCfg echoReqHdr600 (echoReqIcmpHdr ++ List.replicate 572 0)
        .unicast testCh.timestampOption
        (by unfold echoReqHdr600; decide +kernel)
        (by unfold echoReqHdr600; decide +kernel)
        (by unfold echoReqHdr600; decide +kernel)
        (by rw [hreqBodyLen]; unfold echoReqHdr600; decide +kernel)
        (by unfold echoReqHdr600; decide +kernel)
        (by unfold echoReqHdr600; decide +kernel)
        (by unfold ChecksumVerifies echoReqHdr600; decide +kernel)
        (by unfold Addressed4 testCfg echoReqHdr600 hostIp4 dirBcast4; decide +kernel)
    have hreqProto : v4Protocol echoReq600 = 1 := by
      rw [hreqEq]; unfold v4Protocol byteAt
      rw [List.getElem?_append_left (by unfold echoReqHdr600; decide +kernel)]
      unfold echoReqHdr600; decide +kernel
    have hreqPayload : payload4 echoReq600 = echoReqIcmpHdr ++ List.replicate 572 0 := by
      rw [hreqEq]; unfold payload4 slice
      have hihl : v4Ihl (echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0)) = 5 := by
        unfold v4Ihl byteAt
        rw [List.getElem?_append_left (by unfold echoReqHdr600; decide +kernel)]
        unfold echoReqHdr600; decide +kernel
      have htl : v4TotalLength (echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0)) = 600 := by
        unfold v4TotalLength be16
        rw [beNat_append_left echoReqHdr600 _ 2 2 (by unfold echoReqHdr600; decide +kernel)]
        unfold echoReqHdr600; decide +kernel
      rw [hihl, htl, List.drop_left' (by unfold echoReqHdr600; decide +kernel)]
      exact List.take_of_length_le (by rw [hreqBodyLen])
    have hiacc : IcmpAccepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
      have hreqCk : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
        unfold ChecksumVerifies
        have h := onesSum_append_zeros echoReqIcmpHdr 286
          (by unfold echoReqIcmpHdr; decide +kernel)
        change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
        rw [h]; unfold echoReqIcmpHdr; decide +kernel
      have ht8 : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 0 = 8 := by
        unfold byteAt
        rw [List.getElem?_append_left (by unfold echoReqIcmpHdr; decide +kernel)]
        unfold echoReqIcmpHdr; decide +kernel
      refine ⟨hreqAcc, hreqProto, fun spec => ?_⟩
      unfold ValidIcmp ValidChecksum Control.checksumBytes control4
      dsimp only
      rw [hreqPayload, hreqBodyLen]
      exact ⟨hreqCk, by decide, Or.inr (Or.inr (Or.inl ht8))⟩
    obtain ⟨dReq', hmReq', hans_ok, hans_err⟩ := hans.1 hiacc
    have hpay_eq : dReq'.payload = echoReqIcmpHdr ++ List.replicate 572 0 := by
      have hpay4 : dReq'.payload = payload4 echoReq600 := by
        unfold ipv4Meaning at hmReq'
        dsimp only at hmReq'
        split at hmReq'
        · split at hmReq'
          · cases hmReq'; rfl
          · cases hmReq'
        · cases hmReq'
      rw [hpay4, hreqPayload]
    have hnoErr600 : ∀ e, ¬ Icmp4HasError dReq'.payload e := by
      rw [hpay_eq]
      have h0 : icmpType (echoReqIcmpHdr ++ List.replicate 572 0) = 8 := by
        unfold icmpType byteAt; rw [List.getElem?_append_left (by decide)]; decide
      have h1 : icmpCode (echoReqIcmpHdr ++ List.replicate 572 0) = 0 := by
        unfold icmpCode byteAt; rw [List.getElem?_append_left (by decide)]; decide
      have hck : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
        unfold ChecksumVerifies
        have h := onesSum_append_zeros echoReqIcmpHdr 286
          (by unfold echoReqIcmpHdr; decide +kernel)
        change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
        rw [h]; unfold echoReqIcmpHdr; decide +kernel
      intro e; cases e with
      | truncated =>
        intro h
        have hm8 : icmp4MinLength 8 = 8 := by decide
        simp only [Icmp4HasError, hreqBodyLen, h0, hm8] at h; omega
      | badChecksum => intro h; exact h.2 hck
      | trailingOctets => intro h; simp only [Icmp4HasError, h0, icmp4FixedLength] at h; exact Bool.noConfusion h.1
      | undefinedCode => intro h; simp only [Icmp4HasError, h1] at h; exact h.2.2 rfl
      | shortQuote => intro h; simp only [Icmp4HasError, h0] at h; omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcar_or, _⟩ := hans_ok hnoErr600
    rcases hcar_or with ⟨hcar, _⟩ | ⟨hne, _⟩
    · simp only [hk, hlimOut] at hcar
      have hmin : min testCfg.mtu4 576 = 576 := by unfold testCfg; decide
      rw [hmin] at hcar
      exact hnoCarries d600 hcar
    · cases hne
  · rintro ⟨q', rest, paths, _, _, hle, _⟩
    have hrepEq : echoRep600 = echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0) := by
      simp only [echoRep600, List.append_assoc]
    have hnot6 : decide (echoRepFrame600.bytes.length ≥ 40 ∧
        FictionetSpec.Ip.byteAt echoRepFrame600.bytes 0 / 16 = 6) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨_, h6⟩
      have hb0 : FictionetSpec.Ip.byteAt echoRepFrame600.bytes 0 = 0x45 := by
        simp only [echoRepFrame600]
        rw [hrepEq]; unfold FictionetSpec.Ip.byteAt
        rw [List.getElem?_append_left (by unfold echoRepHdr600; decide +kernel)]
        unfold echoRepHdr600; decide +kernel
      rw [hb0] at h6
      cases h6
    have hkey600 : Whole.key4 echoRep600 = kOutHP := by
      rw [hrepEq]
      have hlen : echoRepHdr600.length = 20 := by unfold echoRepHdr600; decide +kernel
      have hs : source4 (echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0)) = hostIp4 := by
        unfold source4 slice
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
        unfold echoRepHdr600 hostIp4; decide +kernel
      have hd : destination4 (echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0)) = peerIp4 := by
        unfold destination4 slice
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
        unfold echoRepHdr600 peerIp4; decide +kernel
      have ht : v4Tos (echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0)) = 0 := by
        unfold v4Tos byteAt; rw [List.getElem?_append_left (by omega)]
        unfold echoRepHdr600; decide +kernel
      unfold Whole.key4 kOutHP; rw [hs, hd, ht]
    rw [hnot6] at hle
    simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame600, pmtu576State, hkey600, hlimOut,
      hlen600] at hle
    omega

/-! ## R3-C8: `Step.icmp6` discards invalid (`MTU < 1280`) / spoofed Packet Too Big -/

/-- Quoted 40-byte IPv6 + 20-byte TCP header (protocol = 6). -/
def quotedTcp6 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 20, 6, 64] ++ hostIp6 ++ peerIp6 ++
    [0x30, 0x39, 0x00, 0x50, 0, 0, 0, 1, 0, 0, 0, 0, 0x50, 0x02, 0x10, 0x00, 0, 0, 0, 0]

/-- ICMPv6 Packet Too Big reporting `MTU = 500 < 1280` quoting `quotedTcp6`. -/
def ptb500Msg : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 ([2, 0, 0, 0, 0, 0, 1, 0xF4] ++ quotedTcp6)

def ptb500Pkt : List UInt8 :=
  [0x60, 0, 0, 0, 0, 68, 58, 64] ++ peerIp6 ++ hostIp6 ++ ptb500Msg

/-- Positive witness (R3-C8): an ICMPv6 PTB reporting `MTU = 500 < 1280` succeeds
via `Step.icmp6` with `act = .discard`, `out = .none`, and `owe = []`. -/
theorem r3_c8_positive_ptb500_discard :
    Step testCfg testCh initState (.icmp6 10 ptb500Pkt false .none .discard []) initState := by
  have hacc : Accepted6 testCfg ptb500Pkt 58 40 := by
    unfold Accepted6 WellFormed6 Addressed6 testCfg ptb500Pkt ptb500Msg quotedTcp6
      withIcmp6Checksum peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6
    decide +kernel
  have hnoerr : ∀ e, ¬ Icmp6HasError (addr6 (source6 ptb500Pkt)) (addr6 (destination6 ptb500Pkt))
      (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) e := by
    intro e
    cases e <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies ptb500Pkt ptb500Msg quotedTcp6
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  have hm : icmp6Meaning (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) =
      some (.packetTooBig 500#32 quotedTcp6) := by
    unfold ptb500Pkt ptb500Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  refine ⟨rfl, 40, initPaths, [], hacc, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoerr e)⟩,
    by simp [initState]⟩
  refine ⟨.packetTooBig 500#32 quotedTcp6, true, hm,
    (fun _ => ⟨500#32, quotedTcp6, rfl, Or.inl (by decide)⟩), ?_, rfl, rfl, rfl⟩
  unfold Icmp6AllowedAction
  simp only [ipv6MinMtu, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT,
    true_or, ↓reduceIte]
  exact ⟨hm, trivial⟩

/-- Negative witness (R3-C8): on the same `MTU = 500` PTB, delivering
`out = .error 6 e` via `Step.icmp6` is REJECTED. -/
theorem r3_c8_negative_ptb500_deliver_rejected :
    ¬ ∃ e act owe q',
      Step testCfg testCh initState (.icmp6 10 ptb500Pkt false (.error 6 e) act owe) q' := by
  rintro ⟨e, act, owe, q', hout, pos, _, _, hacc, hans, _⟩
  have hpos : pos = 40 := by
    have hw := hacc.2.2
    have h40 : walkFrom testCfg ptb500Pkt (limit6 ptb500Pkt) (byteAt ptb500Pkt 6) 40 6 true =
        .upper 58 40 := by
      unfold testCfg ptb500Pkt ptb500Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    rw [h40] at hw; cases hw; rfl
  subst hpos
  have hnoerr : ∀ err, ¬ Icmp6HasError (addr6 (source6 ptb500Pkt)) (addr6 (destination6 ptb500Pkt))
      (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) err := by
    intro err
    cases err <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies ptb500Pkt ptb500Msg quotedTcp6
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  obtain ⟨x, refused, hx, _, hact, _⟩ := hans.1 hnoerr
  have hxEq : x = .packetTooBig 500#32 quotedTcp6 := by
    have hm : icmp6Meaning (slice ptb500Pkt 40 (limit6 ptb500Pkt - 40)) =
        some (.packetTooBig 500#32 quotedTcp6) := by
      unfold ptb500Pkt ptb500Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    rw [hm] at hx; cases hx; rfl
  subst hxEq
  unfold Icmp6AllowedAction at hact
  simp only [ipv6MinMtu, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT,
    true_or, ↓reduceIte] at hact
  have hdisc : act = .discard := hact.2
  subst hdisc
  cases hout

/-! ## R3-M2: `Step.recv4` with `ch.timestamps = false` / `timestampOption = false` -/

/-- Valid IPv4 UDP datagram carrying an IP Timestamp option with `overflow = 15`. -/
def tsOverflowDatagram4 : List UInt8 :=
  let hdr := withChecksum
    [0x47, 0, 0, 36, 0, 7, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
     68, 8, 9, 0xF0, 0, 0, 0, 0] 10
  hdr ++ [0x13, 0x88, 0x00, 0x35, 0x00, 0x08, 0x00, 0x00]

/-- Positive witness (R3-M2): with `testCh.timestamps = false` (`timestampOption = false`),
a valid IPv4 UDP datagram with a Timestamp option (`overflow = 15`) succeeds via
`Step.recv4` with `out = .transport 17 d`. -/
theorem r3_m2_positive_recv4_ts_false :
    testCh.timestampOption = false ∧
    ∃ d, Step testCfg testCh initState
      (.recv4 tsOverflowDatagram4 .unicast (.transport 17 d)) initState := by
  have hacc : Accepted4 testCfg tsOverflowDatagram4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh tsOverflowDatagram4 hostIp4 dirBcast4
    decide +kernel
  have hproto : v4Protocol tsOverflowDatagram4 = 17 := by
    unfold tsOverflowDatagram4; decide +kernel
  have hdst : destination4 tsOverflowDatagram4 = hostIp4 := by
    unfold tsOverflowDatagram4 hostIp4; decide +kernel
  refine ⟨rfl, received4 testCfg tsOverflowDatagram4 .unicast (some hostIp4) [hostIp4],
    ⟨hacc, by omega, by omega, by simp [testCfg], some hostIp4, [hostIp4],
      by rw [hdst]; exact specDest_hostIp4, ifaceAddrs4, rfl⟩,
    (fun h => by omega),
    (fun h => by simp [initState] at h),
    rfl⟩

/-- Negative witness (R3-M2): with the same `testCh` (`timestampOption = false`),
silently dropping that datagram (`out = .none`) is REJECTED by `Step.recv4`. -/
theorem r3_m2_negative_recv4_ts_false_drop_rejected :
    ¬ Step testCfg testCh initState (.recv4 tsOverflowDatagram4 .unicast .none) initState := by
  rintro ⟨hrecv, _, _, _⟩
  have hacc : Accepted4 testCfg tsOverflowDatagram4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh tsOverflowDatagram4 hostIp4 dirBcast4
    decide +kernel
  exact hrecv ⟨hacc, by unfold tsOverflowDatagram4; decide +kernel,
    by unfold testCfg tsOverflowDatagram4; decide +kernel⟩

/-! ## R3-M6: IPsec wired to real I/O, no zero-I/O ghost steps, reassembly before IPsec -/

def saIn4 : IpsecSa where
  id := 1
  ipv6 := false
  protocol := 50
  spi := 0x00001000
  source := some peerIp4
  destination := some hostIp4
  tunnel := false
  esn := false
  integrity := true
  replay := true
  window := 64
  sent := 0
  highest := 0
  seen := []
  inbound := true
  ivLength := 0
  blockSize := 4
  defaultPadding := true
  tagLength := 4

def saOut4 : IpsecSa :=
  { saIn4 with id := 2, inbound := false, source := some hostIp4, destination := some peerIp4 }

def qIpsec : State := { initState with ipsec := [saIn4, saOut4] }

def espInPkt4 : List UInt8 :=
  withChecksum [0x45, 0, 0, 32, 0, 91, 0, 0, 64, 50, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [0, 0, 0x10, 0, 0, 0, 0, 1, 1, 2, 3, 4]

def espOutReq : Send where
  ipv6 := false
  source := hostIp4
  destination := peerIp4
  protocol := 17
  tos := 0
  hopLimit := some 64
  dontFragment := false
  options := []
  payload := [0xAA, 0xBB]

def espOutPlaintext : List UInt8 := [0xAA, 0xBB, 0, 17]
def espOutCipherTag : List UInt8 := [0xAA, 0xBB, 0, 17, 0xDE, 0xAD, 0xBE, 0xEF]
def espOutSealed : List UInt8 := [0, 0, 0x10, 0, 0, 0, 0, 1] ++ espOutCipherTag

def espOutOuterHdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, 92, 0, 0, 64, 50, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def espOutFrame : StackBoundary.Frame := ⟨peerIp4, espOutOuterHdr ++ espOutSealed, 0⟩

def testCrypto : IpsecTransforms where
  openPacket := fun _ _ _ => some (17, [0xCA, 0xFE])
  protectEsp := fun _ _ pt => some (pt ++ [0xDE, 0xAD, 0xBE, 0xEF])
  sealPacket := fun sa seq _ _ _ =>
    some (natBytes 4 sa.spi ++ natBytes 4 seq ++ espOutCipherTag)

/-- Positive witness 1 (R3-M6): an inbound IPv4 ESP packet arriving on the wire
(`whole.below = [.input (.ipv4 ...)]`, `whole.up = [.ipsec (.transport ...)]`)
succeeds via `Step.ipsecIn4`. -/
theorem r3_m6_positive_ipsecIn4_real_io :
    (whole testCfg testCh).below
      (.ipsecIn4 testCrypto espInPkt4 .unicast (.transport 17 [0xCA, 0xFE])) =
      [.input (.ipv4 espInPkt4 .unicast)] ∧
    (whole testCfg testCh).up
      (.ipsecIn4 testCrypto espInPkt4 .unicast (.transport 17 [0xCA, 0xFE])) =
      [.ipsec (.transport 17 [0xCA, 0xFE])] ∧
    Step testCfg testCh qIpsec
      (.ipsecIn4 testCrypto espInPkt4 .unicast (.transport 17 [0xCA, 0xFE]))
      { qIpsec with ipsec := [saIn4.record 1, saOut4] } := by
  refine ⟨rfl, rfl, ?_⟩
  have hacc : Accepted4 testCfg espInPkt4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh espInPkt4 hostIp4 dirBcast4
    decide +kernel
  have hproto : v4Protocol espInPkt4 = 50 := by unfold espInPkt4; decide +kernel
  have hdst : destination4 espInPkt4 = hostIp4 := by unfold espInPkt4 hostIp4; decide +kernel
  refine ⟨hacc, Or.inl hproto, some hostIp4, [saIn4.record 1, saOut4],
    by rw [hdst]; exact specDest_hostIp4, ?_, rfl⟩
  let d : Delivery :=
    ⟨false, source4 espInPkt4, destination4 espInPkt4, v4Protocol espInPkt4, header4 espInPkt4,
      some hostIp4, payload4 espInPkt4, datagram4 espInPkt4, mayReport4 testCfg espInPkt4 .unicast⟩
  have hmap : qIpsec.ipsec.map (fun b => if b.id = saIn4.id then saIn4.record 1 else b) =
      [saIn4.record 1, saOut4] := by
    simp [qIpsec, saIn4, saOut4]
  have hres : IpsecOpenResult saIn4 (ecnField d.ipv6 d.header) 17 [0xCA, 0xFE] =
      .transport 17 [0xCA, 0xFE] := by
    simp [IpsecOpenResult, saIn4]
  rw [← hmap, ← hres]
  refine IpsecReceive.accept saIn4 1 17 [0xCA, 0xFE] ?_ ?_ ?_ ?_ ?_ rfl
    (fun h => by rw [hproto] at h; cases h)
  · intro _; unfold espInPkt4; decide +kernel
  · refine ⟨by simp [qIpsec], ?_, ?_⟩
    · refine ⟨rfl, rfl, by simp [saIn4, hproto],
        by unfold saIn4 espInPkt4; decide +kernel,
        (fun s hs => by
          simp only [saIn4, Option.some.injEq] at hs; subst hs
          unfold espInPkt4 peerIp4; decide +kernel),
        (fun t ht => by
          simp only [saIn4, Option.some.injEq] at ht; subst ht
          exact hdst.symm)⟩
    · intro b hb hm
      simp only [qIpsec, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact Nat.le_refl _
      · exact absurd hm.1 (by simp [saOut4])
  · unfold IpsecSa.Valid saIn4; decide +kernel
  · unfold IpsecStructure espInPkt4; decide +kernel
  · unfold IpsecSequenceFits saIn4 espInPkt4; decide +kernel

/-- Positive witness 2 (R3-M6): outbound `Step.ipsecOut` consumes `above = [.send req]`
and emits `down = [.frame espOutFrame]`. -/
theorem r3_m6_positive_ipsecOut_real_io :
    (whole testCfg testCh).above
      (.ipsecOut 10 testCrypto espOutReq saOut4 { saOut4 with sent := 1 } espOutFrame) =
      [.send espOutReq] ∧
    (whole testCfg testCh).down
      (.ipsecOut 10 testCrypto espOutReq saOut4 { saOut4 with sent := 1 } espOutFrame) =
      [.frame espOutFrame] ∧
    Step testCfg testCh qIpsec
      (.ipsecOut 10 testCrypto espOutReq saOut4 { saOut4 with sent := 1 } espOutFrame)
      { qIpsec with ipsec := [saIn4, { saOut4 with sent := 1 }] } := by
  refine ⟨rfl, rfl, by simp [qIpsec], rfl, rfl, espOutOuterHdr, espOutSealed, initPaths, ?_,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold IpsecSa.Valid saOut4 saIn4; decide +kernel, rfl,
      (fun _ => by unfold saOut4 saIn4; decide),
      by unfold testCrypto saOut4 saIn4 espOutSealed espOutCipherTag; decide +kernel,
      by unfold saOut4 saIn4 espOutSealed espOutCipherTag; decide +kernel,
      by unfold saOut4 saIn4 espOutSealed espOutCipherTag; decide +kernel,
      rfl, (fun _ => ?_), (fun h => nomatch h)⟩
    let pkt : EspPacket := ⟨0x00001000#32, 1#32, espOutCipherTag⟩
    let pl : EspPlaintext := ⟨[0xAA, 0xBB], [], 17#8⟩
    refine ⟨pkt, pl, espOutPlaintext, ?_, rfl, rfl, ?_,
      by unfold testCrypto espOutPlaintext espOutCipherTag; decide +kernel,
      by dsimp only [pkt]; unfold saOut4 saIn4 espOutPlaintext espOutCipherTag; decide +kernel⟩
    · unfold EspEncodes pkt espOutSealed espOutCipherTag; decide +kernel
    · unfold EspPlaintextEncodes pl saOut4 saIn4 espOutPlaintext; decide +kernel
  · unfold testCfg espOutReq espOutFrame espOutOuterHdr espOutSealed espOutCipherTag; decide +kernel
  · have hlim : initPaths.sendLimit testCfg (sendKey espOutReq) = 1500 := by
      unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
        initPaths testCfg espOutReq sendKey
      simp
    change espOutFrame.bytes.length ≤ initPaths.sendLimit testCfg (sendKey espOutReq)
    rw [hlim]
    unfold espOutFrame espOutOuterHdr espOutSealed espOutCipherTag; decide +kernel
  · exact FirstHop.onLink (by unfold direct sendKey espOutReq testCfg hostIp4 peerIp4; decide +kernel)
  · exact cacheAfterSend_direct testCfg initPaths (sendKey espOutReq) peerIp4
      (by unfold direct sendKey espOutReq testCfg hostIp4 peerIp4; decide +kernel)
  · simp [qIpsec, saIn4, saOut4]; rfl

/-- Negative witness 1 (R3-M6): when an IPsec SA is installed (`qIpsec.ipsec ≠ []`),
raw protocol 50 delivery via `Step.recv4` is REJECTED (even if `upper4 50 = true`). -/
theorem r3_m6_negative_raw_esp_recv4_rejected :
    ¬ ∃ out q', Step { testCfg with upper4 := fun n => n == 17 || n == 6 || n == 50 }
      testCh qIpsec (.recv4 espInPkt4 .unicast out) q' := by
  rintro ⟨out, q', _, _, hnoEsp, _⟩
  have hacc : Accepted4 { testCfg with upper4 := fun n => n == 17 || n == 6 || n == 50 }
      espInPkt4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh espInPkt4 hostIp4 dirBcast4
    decide +kernel
  exact hnoEsp ⟨by simp [qIpsec], Or.inl (by unfold espInPkt4; decide +kernel), hacc⟩

/-- Fragmented IPv4 ESP packet (`MF = 1`). -/
def espFragPkt4 : List UInt8 :=
  withChecksum [0x45, 0, 0, 32, 0, 93, 0x20, 0, 64, 50, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [0, 0, 0x10, 0, 0, 0, 0, 1, 1, 2, 3, 4]

/-- Negative witness 2 (R3-M6): a fragmented IPv4 ESP packet (`MF = 1`) is REJECTED
by `Step.ipsecIn4` (reassembly MUST precede IPsec, RFC 4303 §3.4.1). -/
theorem r3_m6_negative_fragmented_esp_ipsecIn4_rejected :
    ¬ ∃ res q', Step testCfg testCh qIpsec (.ipsecIn4 testCrypto espFragPkt4 .unicast res) q' := by
  rintro ⟨res, q', hacc, _⟩
  have hmf := hacc.2.1.1
  revert hmf
  unfold espFragPkt4
  decide +kernel

/-! ## R3-m4: `Step.outUnsent` checks `FirstHop` (while accepting any link `SendRefusal`) -/

def validOwedBytes4 : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 10, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    [1, 2, 3, 4, 5, 6, 7, 8]

def validOwedFrame4 : StackBoundary.Frame := ⟨peerIp4, validOwedBytes4, 0⟩
def bogusHopFrame4 : StackBoundary.Frame := ⟨[], validOwedBytes4, 0⟩

/-- Positive witness (R3-m4): `Step.outUnsent` succeeds with a valid `FirstHop`. -/
theorem r3_m4_positive_outUnsent_valid :
    Step testCfg testCh { initState with owed := [validOwedFrame4] }
      (.outUnsent validOwedFrame4 .localNetwork) initState := by
  have hnot6 : decide (validOwedFrame4.bytes.length ≥ 40 ∧
      FictionetSpec.Ip.byteAt validOwedFrame4.bytes 0 / 16 = 6) = false := by
    unfold validOwedFrame4 validOwedBytes4; decide +kernel
  have hk : Whole.key4 validOwedBytes4 = kOutHP := by
    unfold Whole.key4 kOutHP validOwedBytes4 hostIp4 peerIp4; decide +kernel
  refine ⟨[], rfl, ?_, rfl⟩
  rw [hnot6]
  simp only [Bool.false_eq_true, ↓reduceIte, validOwedFrame4, hk]
  exact FirstHop.onLink (by unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel)

/-- Negative witness (R3-m4): `Step.outUnsent` REJECTS a frame with bogus `f.nextHop = []`. -/
theorem r3_m4_negative_outUnsent_bad_hop_rejected :
    ¬ ∃ q', Step testCfg testCh { initState with owed := [bogusHopFrame4] }
      (.outUnsent bogusHopFrame4 .localNetwork) q' := by
  rintro ⟨q', _, _, hfh, _⟩
  have hnot6 : decide (bogusHopFrame4.bytes.length ≥ 40 ∧
      FictionetSpec.Ip.byteAt bogusHopFrame4.bytes 0 / 16 = 6) = false := by
    unfold bogusHopFrame4 validOwedBytes4; decide +kernel
  have hk : Whole.key4 validOwedBytes4 = kOutHP := by
    unfold Whole.key4 kOutHP validOwedBytes4 hostIp4 peerIp4; decide +kernel
  rw [hnot6] at hfh
  simp only [Bool.false_eq_true, ↓reduceIte, bogusHopFrame4, hk] at hfh
  have hdir : direct testCfg kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
    unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel
  generalize hhop : ([] : List UInt8) = hop at hfh
  cases hfh with
  | onLink _ =>
    have : ([] : List UInt8) = peerIp4 := hhop
    cases this
  | cached _ remote _ _ =>
    rw [hdir] at remote; cases remote
  | byDefault _ remote _ _ _ =>
    rw [hdir] at remote; cases remote

/-! ## Held-key binding and upper-release gating on `Ev.releaseHeld` -/

/-- Positive witness (`releaseHeld`): a completing IPv4 fragment may mark its
key `held := some k`, after which `.releaseHeld t k` clears both `reasm` and
`held` while consuming `FromTransport.releaseHeld` on the upper side (an IPv4
datagram leaves the paths as they are). -/
theorem hole_positive_frag4_held_and_releaseHeld :
    Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast)
      { q4abInit with held := some (Host.key4 frag4a) } ∧
    Step testCfg testCh { q4abInit with held := some (Host.key4 frag4a) }
      (.releaseHeld 10 (Host.key4 frag4a)) initState ∧
    (whole testCfg testCh).above (.releaseHeld 10 (Host.key4 frag4a)) = [.releaseHeld] := by
  have hzero4a : zeroIf4 testCfg frag4a .unicast (piece4 frag4a) =
      some (zero4of testCfg frag4a .unicast) := by
    have hs0 : (piece4 frag4a).start = 0 := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    simp [zeroIf4, hs0]
  have hfin : Finished r4ab 16 (zero4of testCfg frag4a .unicast) := by
    refine ⟨rfl, ?_, hzero4a⟩
    exact complete_two_8 (piece4 frag4a) (piece4 frag4b)
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel)
  have hwf : WellFormed4 frag4b := by
    unfold WellFormed4 ChecksumVerifies frag4b frag4bHdr udp16Payload; decide +kernel
  have hcl : Clean4 frag4b testCh.timestampOption := by
    unfold Clean4 optionsFault4 routeOpen4 testCh frag4b frag4bHdr udp16Payload; decide +kernel
  have had : Addressed4 testCfg frag4b .unicast := by
    unfold Addressed4 testCfg frag4b frag4bHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  have hnw : ¬ Whole4 frag4b := by
    unfold Whole4 frag4b frag4bHdr udp16Payload; decide +kernel
  have hal : Aligned (piece4 frag4b) := by
    unfold Aligned piece4 frag4b frag4bHdr udp16Payload; decide +kernel
  have hkeq : Host.key4 frag4b = Host.key4 frag4a := by
    unfold Host.key4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel
  have hm : (piece4 frag4b).more = false := by
    unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel
  have hf : (piece4 frag4b).finish = 16 := by
    unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel
  refine ⟨⟨rfl, hwf, hcl, had, hnw, hal, r4ab, Or.inr ⟨r4a, by simp [q4aInit, hkeq],
    by simp [r4ab, r4a, hm, hf, hzero4a]⟩, Or.inr ⟨⟨16, zero4of testCfg frag4a .unicast, hfin⟩,
    by simp [q4abInit, q4aInit, hkeq]⟩⟩,
    ⟨rfl, r4ab, 16, zero4of testCfg frag4a .unicast, initPaths, by simp [q4abInit], hfin,
      by simp [HeldReleased, Host.key4, q4abInit, initState],
      by simp [q4abInit, initState]⟩, rfl⟩

/-- Negative witness (a) (`releaseHeld` without upper release): `.releaseHeld t k`
is NOT a silent/own event — `whole.above (.releaseHeld t k) = [.releaseHeld]`, so
no log with empty upper inputs (`l.flatMap (whole cfg ch).above = []`) can
contain `.releaseHeld t k` (a completed deliverable datagram can never be dropped
silently without an upper `.released` event). -/
theorem hole_negative_releaseHeld_without_upper_release_rejected
    (t : Nat) (k : Key) (l₁ l₂ : List Ev) :
    (l₁ ++ [Ev.releaseHeld t k] ++ l₂).flatMap (whole testCfg testCh).above ≠ [] ∧
    ¬ (whole testCfg testCh).Own (Ev.releaseHeld t k) := by
  refine ⟨?_, ?_⟩
  · simp [whole, Machines.Rfc.ofSteps]
  · intro hown
    have hab := hown.2
    simp [whole, Machines.Rfc.ofSteps] at hab

/-- Negative witness (b) (`releaseHeld` key binding): when TWO finished
reassembly slots `k1 ≠ k2` are both present in `q.reasm` and `q.held = some k1`,
`.releaseHeld k2` is REFUSED because `Step` requires `q.held = some k2` (one
upper `.released` can never drop a different completed slot). Likewise, when
`q.held = none`, `.releaseHeld k1` is REFUSED. -/
theorem hole_negative_releaseHeld_wrong_key_rejected :
    let k1 := Host.key4 frag4a
    let k2 := Host.key4 icmp4Frag0
    let qTwoHeld : State := { initState with reasm := [(k1, r4ab), (k2, rIcmp4ab)], held := some k1 }
    k1 ≠ k2 ∧
    (¬ ∃ q', Step testCfg testCh qTwoHeld (.releaseHeld 0 k2) q') ∧
    (¬ ∃ q', Step testCfg testCh q4abInit (.releaseHeld 0 k1) q') := by
  have hne : Host.key4 frag4a ≠ Host.key4 icmp4Frag0 := by
    unfold Host.key4 frag4a frag4aHdr icmp4Frag0 icmp4Frag0Hdr udp16Payload icmp4EchoReqMsg
    decide +kernel
  refine ⟨hne, ?_, ?_⟩
  · rintro ⟨q', hheld, _⟩
    simp only [Option.some.injEq] at hheld
    exact hne hheld
  · rintro ⟨q', hheld, _⟩
    cases hheld

/-! ## Axiom audit on key positive & negative witnesses -/

#print axioms hole_positive_frag4_held_and_releaseHeld
#print axioms hole_negative_releaseHeld_without_upper_release_rejected
#print axioms hole_negative_releaseHeld_wrong_key_rejected

#print axioms r3_c1_positive_frag4_first
#print axioms r3_c1_positive_frag6_first
#print axioms r3_c1_negative_frag4_corrupt_state_rejected
#print axioms r3_c1_negative_frag6_corrupt_state_rejected
#print axioms r3_c2_positive_valid_frag6
#print axioms r3_c2_negative_unfrag_tcp6_rejected
#print axioms r3_c3_positive_2frag_udp4_complete
#print axioms r3_c3_negative_stale_checksum_rejected
#print axioms r3_c3_negative_oversized_rejected_and_drops
#print axioms r3_c4_positive_frag_icmp4_echo_reply
#print axioms r3_c4_positive_frag_icmp6_echo_reply
#print axioms r3_c4_positive_ecn_notect_ce_silent_drop
#print axioms r3_c4_negative_frag_icmp4_swallow_rejected
#print axioms r3_c4_negative_reasm_nd6_rfc6980_rejected
#print axioms r3_c4_negative_ecn_notect_ce_complete_rejected
#print axioms r3_c5_positive_send6_df_bad_args
#print axioms r3_c5_positive_send6_df_no_route
#print axioms r3_c5_positive_send6_df_mtu6_below_pmtu
#print axioms r3_c5_negative_send6_df_fragmented_rejected
#print axioms r3_c6_positive_reduced_pmtu_echo_reply_and_out
#print axioms r3_c6_positive_mtu68_carries4reply_frag_and_out
#print axioms r3_c6_negative_unfrag600_rejected
#print axioms r3_c8_positive_ptb500_discard
#print axioms r3_c8_negative_ptb500_deliver_rejected
#print axioms r3_m2_positive_recv4_ts_false
#print axioms r3_m2_negative_recv4_ts_false_drop_rejected
#print axioms r3_m6_positive_ipsecIn4_real_io
#print axioms r3_m6_positive_ipsecOut_real_io
#print axioms r3_m6_negative_raw_esp_recv4_rejected
#print axioms r3_m6_negative_fragmented_esp_ipsecIn4_rejected
#print axioms r3_m4_positive_outUnsent_valid
#print axioms r3_m4_negative_outUnsent_bad_hop_rejected

end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
