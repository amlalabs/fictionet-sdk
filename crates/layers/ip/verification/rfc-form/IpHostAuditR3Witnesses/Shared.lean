import RfcFormIpHost

/-! # Shared fixtures and helpers for `IpHostAuditR3Witnesses` -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Rfc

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
  masks4 := fun _ => [0xFFFFFF00#32]
  onNet4 := fun a => be32 a 0 / 256 == 0xC00002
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
  loopback := false

/-- The host of `testCfg` whatever its IPv6 addresses and router, with none
configured at the start. -/
def testHosts : Hosts := ⟨fun _ _ _ _ _ => testCfg, ⟨[], [], none, none⟩, none, false, 0, 4, False⟩

def testCh : Choices where
  timestamps := false
  recognizes6 := fun _ => false
  burst := 10
  perSecond := 10
  fragments4 := false

def testChRec135 : Choices where
  timestamps := false
  recognizes6 := fun n => n == 135
  burst := 10
  perSecond := 10

def initPaths : HostPaths := ⟨[], [], [], []⟩

def initState : State :=
  { paths := initPaths, owed := [], errors6 := [], sent4 := [], sent6 := [], sent6Frag := [],
    reasm := [], held := none, slots := 4, ring := 2 }

def dummyFrame : StackBoundary.Frame := ⟨peerIp4, [1, 2, 3, 4], 0⟩

/-- Compute the ICMPv6 message with a valid RFC 4443 §2.3 checksum over its
IPv6 pseudo-header. -/
def withIcmp6Checksum (src dst msg : List UInt8) : List UInt8 :=
  (withChecksum (pseudoHeader6 (addr6 src) (addr6 dst) msg.length nhIcmpv6 ++ msg) 42).drop 40

/-- Helper: `SpecDest` for `hostIp4` under `testCfg`. -/
theorem specDest_hostIp4 : SpecDest testCfg false hostIp4 (some hostIp4) := by
  unfold SpecDest
  have hbg : (broadcastTo4 testCfg hostIp4 || multicast4 hostIp4) = false := by
    unfold testCfg hostIp4; decide +kernel
  simp only [Bool.false_eq_true, ↓reduceIte, hbg]

/-- Helper: `InterfaceAddresses` for IPv4 under `testCfg`. -/
theorem ifaceAddrs4 : InterfaceAddresses testCfg false [hostIp4] := by
  intro a
  simp only [List.mem_singleton, Bool.false_eq_true, ↓reduceIte, testCfg, beq_iff_eq]

/-- Helper: `CacheAfterSend` holds with `st' = st` whenever `direct = true`. -/
theorem cacheAfterSend_direct (cfg : HostConfig) (st : HostPaths) (k : PathKey)
    (hop : List UInt8) (hd : direct cfg k.ipv6 k.source k.destination = true) :
    CacheAfterSend cfg st k hop st :=
  ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun h => by rw [hd] at h; cases h⟩

/-- Helper: `beNat (hdr ++ body) i n = beNat hdr i n` whenever `i + n ≤ hdr.length`. -/
theorem beNat_append_left (hdr body : List UInt8) (i n : Nat)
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
theorem reassembles_two_8 (g0 g1 : Fragment) (body : List UInt8)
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
theorem complete_two_8 (g0 g1 : Fragment)
    (h0s : g0.start = 0) (h0f : g0.finish = 8)
    (h1s : g1.start = 8) (h1f : g1.finish = 16) :
    Complete [g0, g1] (some 16) := by
  refine ⟨16, rfl, fun pos hpos => ?_⟩
  by_cases h8 : pos < 8
  · exact ⟨g0, by simp, by omega, by omega⟩
  · exact ⟨g1, by simp, by omega, by omega⟩

/-- A reassembly whose last fragment has not arrived is not finished. -/
theorem not_finished_of_last_none (r : Reassembly) (h : r.last = none) :
    ¬ ∃ n z, Finished r n z := by
  rintro ⟨n, z, h1, _⟩
  rw [h] at h1
  cases h1

/-- Helper: `Ipv6Valid` for a plain extension-free IPv6 packet with `v6NextHeader b ≠ 0`. -/
theorem ipv6Valid_plain (cfg : Ipv6Config) (b : Bytes) (nh : Nat)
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
theorem ipv6Encodes_plain (cfg : Ipv6Config) (p : Ipv6Packet) (b : Bytes) (nh : Nat)
    (hvalid : Ipv6Valid cfg.withIpsec b)
    (hlen : b.length = 40 + v6PacketPayloadLength b)
    (hmean : ipv6Meaning cfg.withIpsec b = some p)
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
theorem ipv4Valid_hdr20 (hdr body : List UInt8) (orig : Bool)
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
theorem ipv4Meaning_hdr20 (hdr body : List UInt8) (orig : Bool) (ts : Bool)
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
theorem accepted4_hdr20 (cfg : HostConfig) (hdr body : List UInt8)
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


end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
