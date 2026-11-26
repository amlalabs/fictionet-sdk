import IpTransport
import IpHostPaths

/-!
# Round-3 RFC Audit Positive & Negative Witnesses (`rfc/ip`)

For every Round-3 audit finding residing in `rfc/ip/` (`R3-C3`, `R3-C5`,
`R3-M2`, `R3-M4`, `R3-M5`, plus minor findings `R3-m1`, `R3-m2`, `R3-m3`),
this module provides:
* a **positive witness** (a concrete valid RFC scenario proved to satisfy the
  updated rule, ruling out deadlock / unsatisfiability), and
* a **negative witness** (a concrete RFC-violating scenario matching the
  auditor's counterexample proved to be rejected, ruling out vacuity).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.AuditR3Witnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host

/-! ## Shared concrete addresses and host configuration -/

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

def emptyPaths : HostPaths := ⟨[], [], [], []⟩

/-- Helper: a packet whose length matches `40 + v6PacketPayloadLength b`, version 6,
no early HBH error, empty `soft`, and `ok` walk has no `Ipv6HasError`. -/
private theorem no_ipv6HasError (cfg : Ipv6Config) (b : Bytes) (t : Ipv6Tail)
    (hlen : b.length = 40 + v6PacketPayloadLength b)
    (hv6 : v6Version b = 6)
    (hearly : v6EarlyHbhError cfg b = none)
    (hsoft : (ipv6Walk cfg b).soft = [])
    (hres : (ipv6Walk cfg b).result = .ok t) :
    ∀ e, ¬ Ipv6HasError cfg b e := by
  intro e h
  cases e with
  | truncated =>
    unfold Ipv6HasError at h
    omega
  | badVersion =>
    unfold Ipv6HasError at h
    exact h.2 hv6
  | _ =>
    unfold Ipv6HasError at h
    rcases h.2.2 with h1 | ⟨_, h2 | ⟨es, h3, _⟩⟩
    · rw [hearly] at h1; cases h1
    · rw [hsoft] at h2; cases h2
    · rw [hres] at h3; cases h3

/-! ## R3-C3: `reassembled4` / `reassembledEcn4` IPv4 header checksum recomputation -/

/-- Offset-zero fragment header of a 2-fragment IPv4 UDP datagram:
Total Length = 28 (20-byte header + 8 data bytes), MF = 1, offset = 0, valid checksum. -/
def frag0Header4 : List UInt8 :=
  withChecksum [0x45, 0x02, 0, 28, 0, 42, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

/-- 16 bytes of reassembled UDP payload (8-byte UDP header + 8 bytes of data). -/
def udp16Payload : List UInt8 :=
  [0x13, 0x88, 0x00, 0x35, 0x00, 0x10, 0x00, 0x00, 1, 2, 3, 4, 5, 6, 7, 8]

/-- Reassembled datagram produced by `reassembledEcn4` (CE = 3, Total Length = 36). -/
def reassembledDatagram4 : List UInt8 :=
  reassembledEcn4 frag0Header4 16 3 ++ udp16Payload

/-- Positive witness (R3-C3): `reassembledEcn4` recomputes the IPv4 header
checksum over the updated Total Length, MF/offset, and ECN fields so the
reassembled datagram satisfies `WellFormed4`, `Whole4`, and `Accepted4`. -/
theorem r3_c3_positive_reassembled4_checksum :
    WellFormed4 reassembledDatagram4 ∧ Whole4 reassembledDatagram4 ∧
    Accepted4 testCfg reassembledDatagram4 .unicast := by
  have hwf : WellFormed4 reassembledDatagram4 := by
    unfold WellFormed4 ChecksumVerifies reassembledDatagram4 reassembledEcn4 reassembled4
      frag0Header4 udp16Payload
    decide +kernel
  have hwh : Whole4 reassembledDatagram4 := by
    unfold Whole4 reassembledDatagram4 reassembledEcn4 reassembled4 frag0Header4 udp16Payload
    decide +kernel
  have haddr : Addressed4 testCfg reassembledDatagram4 .unicast := by
    unfold Addressed4 testCfg hostIp4 dirBcast4 reassembledDatagram4 reassembledEcn4
      reassembled4 frag0Header4 udp16Payload
    decide +kernel
  have hcl : Clean4 reassembledDatagram4 := by
    unfold Clean4 optionsFault4 routeOpen4 reassembledDatagram4 reassembledEcn4 reassembled4
      frag0Header4 udp16Payload
    decide +kernel
  exact ⟨hwf, hwh, hwf, hwh, haddr, hcl⟩

/-- Stale (pre-fix) reassembled header: updates Total Length, MF, offset, and
ECN without recomputing bytes 10–11. -/
def staleReassembledDatagram4 : List UInt8 :=
  let total := frag0Header4.length + 16
  let raw := (((frag0Header4.set 2 (UInt8.ofNat (total / 256))).set 3 (UInt8.ofNat total)).set 6
    (UInt8.ofNat (byteAt frag0Header4 6 / 64 * 64))).set 7 0
  let staleHdr := raw.set 1 (UInt8.ofNat (byteAt frag0Header4 1 / 4 * 4 + 3))
  staleHdr ++ udp16Payload

/-- Negative witness (R3-C3): omitting checksum recomputation yields a datagram
that fails `WellFormed4` (and hence `Accepted4`). -/
theorem r3_c3_negative_stale_checksum_rejected :
    ¬ WellFormed4 staleReassembledDatagram4 := by
  unfold WellFormed4 ChecksumVerifies staleReassembledDatagram4 frag0Header4 udp16Payload
  decide +kernel

/-! ## R3-C5: `Ipv6DontFragmentHonored` & `SendResultUp6` (`min cfg.mtu6 sendLimit`) -/

/-- Valid IPv6 SEND request with `dontFragment = true` and invalid destination `::`. -/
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

/-- Valid IPv6 SEND request with `dontFragment = true` to off-link destination (no route). -/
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

/-- Valid on-link IPv6 SEND request with `dontFragment = true` and 1360-byte
payload (1400-byte packet): exceeds `testCfg.mtu6 = 1280` even if cached PMTU is 1500. -/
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

/-- Path state with cached PMTU = 1500 (`> testCfg.mtu6 = 1280`) for `dfOversizeReq6`. -/
def cached1500Paths : HostPaths where
  routes := []
  failed := []
  positive := []
  paths := [{ key := sendKey dfOversizeReq6, pmtu := 1500, tooBigAt := none, increasedAt := none }]

/-- Concrete 1400-byte IPv6 frame encoding `dfOversizeReq6`. -/
def oversizeBytes6 : List UInt8 :=
  ([0x60, 0, 0, 0, 0x05, 0x50, 17, 64] ++ hostIp6 ++ peerIp6) ++ List.replicate 1360 0

def oversizeFrame6 : StackBoundary.Frame :=
  ⟨peerIp6, oversizeBytes6, 0⟩

/-- Positive witness 1 (R3-C5): `dontFragment = true` with invalid destination `::`
is cleanly refused with `.refused .arguments` (no deadlock). -/
theorem r3_c5_positive_df_bad_args :
    Ipv6DontFragmentHonored dfBadArgsReq6 [] (.refused .arguments) ∧
    SendResultUp6 testCfg emptyPaths dfBadArgsReq6 [] (.refused .arguments) := by
  refine ⟨fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  rintro ⟨f, _, _, _, _, pk, off, _, hmay, _, _, _, _, hdst, _, _, _, _⟩
  have h0 : pk.header.dst.toNat = v6Unspecified := by
    rw [hdst]; unfold dfBadArgsReq6 unspecIp6 addr6 v6Unspecified beNat; decide +kernel
  exact hmay.2.2.1 h0

/-- Positive witness 2 (R3-C5): `dontFragment = true` with no route is cleanly
refused with `.refused .noRoute` (no deadlock). -/
theorem r3_c5_positive_df_no_route :
    Ipv6DontFragmentHonored dfNoRouteReq6 [] (.refused .noRoute) ∧
    SendResultUp6 testCfg emptyPaths dfNoRouteReq6 [] (.refused .noRoute) := by
  refine ⟨fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩⟩
  rintro ⟨hop, hfh⟩
  cases hfh with
  | onLink here =>
    revert here
    unfold direct sendKey dfNoRouteReq6 testCfg offLink6 hostIp6
    decide
  | cached _ _ found _ =>
    unfold HostPaths.route emptyPaths at found; cases found
  | byDefault _ _ _ listed _ =>
    unfold defaultGateways testCfg sendKey dfNoRouteReq6 at listed; cases listed

/-- Helper: `beNat (pre ++ tail) start n` reads only from `pre` when `start + n ≤ pre.length`. -/
private theorem beNat_append_left_of_le (pre tail : List UInt8) (start n : Nat)
    (hle : start + n ≤ pre.length) :
    beNat (pre ++ tail) start n = beNat pre start n := by
  unfold beNat
  have haux : ∀ (l : List Nat) (acc : Nat), (∀ k ∈ l, start + k < pre.length) →
      l.foldl (fun a k => a * 256 + byteAt (pre ++ tail) (start + k)) acc =
      l.foldl (fun a k => a * 256 + byteAt pre (start + k)) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hx : start + x < pre.length := hlt x List.mem_cons_self
      have hb : byteAt (pre ++ tail) (start + x) = byteAt pre (start + x) := by
        unfold byteAt; rw [List.getElem?_append_left hx]
      rw [hb]
      exact ih _ (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
  exact haux (List.range n) 0 (fun k hk => by rw [List.mem_range] at hk; omega)

/-- Positive witness 3 (R3-C5): when `cfg.mtu6 = 1280 < 1400 ≤ st.sendLimit = 1500`,
`SendResultUp6` allows `.refused .tooLarge` and `Ipv6DontFragmentHonored` honors it. -/
theorem r3_c5_positive_mtu6_below_pmtu_too_large :
    cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6) = 1500 ∧
    Ipv6DontFragmentHonored dfOversizeReq6 [] (.refused .tooLarge) ∧
    SendResultUp6 testCfg cached1500Paths dfOversizeReq6 [] (.refused .tooLarge) := by
  have hlim : cached1500Paths.sendLimit testCfg (sendKey dfOversizeReq6) = 1500 := by
    unfold HostPaths.sendLimit HostPaths.estimate cached1500Paths discovers testCfg
    decide +kernel
  refine ⟨hlim, fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨?_, ?_⟩, ?_⟩))⟩⟩
  · -- Built packet witness (`oversizeFrame6`)
    let pre40 : List UInt8 := [0x60, 0, 0, 0, 0x05, 0x50, 17, 64] ++ hostIp6 ++ peerIp6
    have hpre40 : pre40.length = 40 := by decide
    have hob : oversizeBytes6 = pre40 ++ List.replicate 1360 0 := rfl
    have hlen : oversizeBytes6.length = 1400 := by
      rw [hob, List.length_append, hpre40, List.length_replicate]
    have hbyte : ∀ i, i < 40 → byteAt oversizeBytes6 i = byteAt pre40 i := by
      intro i hi; unfold byteAt; rw [hob, List.getElem?_append_left (by omega)]
    have hv6 : v6Version oversizeBytes6 = 6 := by
      unfold v6Version; rw [hbyte 0 (by omega)]; decide
    have hpl : v6PayloadLength oversizeBytes6 = 1360 := by
      unfold v6PayloadLength be16
      rw [hob, beNat_append_left_of_le pre40 _ 4 2 (by omega)]; decide
    have hppl : v6PacketPayloadLength oversizeBytes6 = 1360 := by
      unfold v6PacketPayloadLength; simp [hpl]
    have hnh : v6NextHeader oversizeBytes6 = 17 := by
      unfold v6NextHeader; rw [hbyte 6 (by omega)]; decide
    have hhl : v6HopLimit oversizeBytes6 = 64 := by
      unfold v6HopLimit; rw [hbyte 7 (by omega)]; decide
    have htc : v6TrafficClass oversizeBytes6 = 0 := by
      unfold v6TrafficClass be16
      rw [hob, beNat_append_left_of_le pre40 _ 0 2 (by omega)]; decide
    have hfl : v6FlowLabel oversizeBytes6 = 0 := by
      unfold v6FlowLabel be32
      rw [hob, beNat_append_left_of_le pre40 _ 0 4 (by omega)]; decide
    have hsrc : v6Src oversizeBytes6 = (addr6 hostIp6).toNat := by
      unfold v6Src
      rw [hob, beNat_append_left_of_le pre40 _ 8 16 (by omega)]
      unfold pre40 addr6 hostIp6 peerIp6; decide +kernel
    have hdst : v6Dst oversizeBytes6 = (addr6 peerIp6).toNat := by
      unfold v6Dst
      rw [hob, beNat_append_left_of_le pre40 _ 24 16 (by omega)]
      unfold pre40 addr6 hostIp6 peerIp6; decide +kernel
    have hpay : v6Payload oversizeBytes6 = List.replicate 1360 0 := by
      unfold v6Payload slice
      rw [hppl, hob, List.drop_left' hpre40, List.take_of_length_le (by rw [List.length_replicate])]
    have hearly : v6EarlyHbhError (protocolConfig6 testCfg) oversizeBytes6 = none := by
      unfold v6EarlyHbhError; simp [hpl]
    have hwalk : ipv6Walk (protocolConfig6 testCfg) oversizeBytes6 =
        { exts := [], soft := [], result := .ok (.upper 17 40) } := by
      unfold ipv6Walk
      simp only [hpl, hnh, hpay, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
      unfold walkChain
      simp [protocolConfig6, testCfg, nhNoNext, nhHopByHop, nhFragment, nhRouting,
        nhDestination, nhAuth, nhIcmpv6]
    let hdr : Ipv6Header :=
      { trafficClass := 0#8, flowLabel := 0#20, payloadLength := 1360#16,
        nextHeader := 17#8, hopLimit := 64#8, src := addr6 hostIp6, dst := addr6 peerIp6 }
    let pk : Ipv6Packet := ⟨hdr, [], .upper 17 40, List.replicate 1360 0⟩
    have hmean : ipv6Meaning (protocolConfig6 testCfg) oversizeBytes6 = some pk := by
      have hbody : slice oversizeBytes6 40 (40 + 1360 - 40) = List.replicate 1360 0 := by
        unfold slice
        rw [hob, List.drop_left' hpre40, Nat.add_sub_cancel_left,
          List.take_of_length_le (by rw [List.length_replicate])]
      unfold ipv6Meaning
      rw [ite_eq_left (by exact ⟨by omega, by omega, hv6⟩)]
      rw [hwalk]
      dsimp only [Ipv6Tail.offset]
      rw [htc, hfl, hpl, hnh, hhl, hsrc, hdst, hppl, hbody]
      have h1 : BitVec.ofNat 128 (addr6 hostIp6).toNat = addr6 hostIp6 := by simp
      have h2 : BitVec.ofNat 128 (addr6 peerIp6).toNat = addr6 peerIp6 := by simp
      rw [h1, h2]
    refine ⟨oversizeFrame6, rfl, rfl, rfl, (fun h => by revert h; decide),
      pk, 40, ?_, ?_, rfl,
      by change slice oversizeBytes6 40 0 = []; simp [slice],
      fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [oversizeFrame6]
      refine ⟨no_ipv6HasError _ _ (.upper 17 40) (by rw [hlen, hppl]) hv6 hearly
          (by rw [hwalk]) (by rw [hwalk]),
        by rw [hlen, hppl], hmean,
        (fun hj => by rw [v6JumboField, hnh] at hj; simp at hj),
        (fun _ ht => by cases ht),
        (fun _ hm => by cases hm),
        (fun _ ht => by cases ht),
        (fun _ ht => by cases ht),
        (fun _ hm => by cases hm)⟩
    · unfold Ipv6NodeMaySend
      dsimp only [pk, hdr]
      unfold nodeAddresses testCfg addr6 hostIp6 peerIp6; decide +kernel
  · -- Every built packet exceeds `min cfg.mtu6 (sendLimit) = 1280`
    intro f hf
    rw [hlim]
    obtain ⟨_, _, _, _, pk, off, henc, _, htail, _, hnoext, _, _, _, _, hbody, _⟩ := hf
    have hoff : off = 40 := (hnoext rfl).2
    have hmean := henc.2.2.1
    have hbl := henc.2.1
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
  · -- FirstHop witness (on-link peerIp6)
    refine ⟨peerIp6, FirstHop.onLink ?_⟩
    unfold direct sendKey dfOversizeReq6 testCfg peerIp6 hostIp6; decide

/-- Fragmented IPv6 frame (Next Header = 44). -/
def fragmentedFrame6 : StackBoundary.Frame :=
  ⟨peerIp6, [0x60, 0, 0, 0, 0, 16, 44, 64] ++ hostIp6 ++ peerIp6 ++
    [17, 0, 0, 1, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8], 0⟩

/-- Negative witness (R3-C5): `Ipv6DontFragmentHonored` rejects sending a
fragmented IPv6 packet when `dontFragment = true`. -/
theorem r3_c5_negative_df_fragmented_rejected :
    ¬ Ipv6DontFragmentHonored dfOversizeReq6 [fragmentedFrame6] .sent := by
  intro h
  have h1 := h rfl rfl
  rcases h1 with ⟨_, _, hall⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · have hcf := hall fragmentedFrame6 List.mem_cons_self
    revert hcf
    unfold fragmentedFrame6 v6NextHeader v6Payload hostIp6 peerIp6
    decide +kernel
  all_goals cases hc

/-! ## R3-M2: `Accepted4` / `Recv4` respect `timestamps = false` -/

/-- Valid IPv4 UDP datagram carrying an IP Timestamp option (type 68, len 8,
ptr 9 > len, overflow = 15, flag = 0) with valid header checksum. -/
def tsOverflowDatagram4 : List UInt8 :=
  let hdr := withChecksum
    [0x47, 0, 0, 36, 0, 7, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
     68, 8, 9, 0xF0, 0, 0, 0, 0] 10
  hdr ++ [0x13, 0x88, 0x00, 0x35, 0x00, 0x08, 0x00, 0x00]

/-- Positive witness (R3-M2): when `timestamps = false` (host does not
implement the optional IPv4 Timestamp option), `Accepted4` accepts the
datagram and `Recv4` delivers it to UDP. -/
theorem r3_m2_positive_ts_false_accepted :
    Accepted4 testCfg tsOverflowDatagram4 .unicast false ∧
    ∃ d, Recv4 testCfg tsOverflowDatagram4 .unicast (.transport 17 d) false := by
  have hwf : WellFormed4 tsOverflowDatagram4 := by
    unfold WellFormed4 ChecksumVerifies tsOverflowDatagram4; decide +kernel
  have hwh : Whole4 tsOverflowDatagram4 := by
    unfold Whole4 tsOverflowDatagram4; decide +kernel
  have haddr : Addressed4 testCfg tsOverflowDatagram4 .unicast := by
    unfold Addressed4 testCfg hostIp4 dirBcast4 tsOverflowDatagram4; decide +kernel
  have hcl : Clean4 tsOverflowDatagram4 false := by
    unfold Clean4 optionsFault4 routeOpen4 tsOverflowDatagram4; decide +kernel
  have hacc : Accepted4 testCfg tsOverflowDatagram4 .unicast false := ⟨hwf, hwh, haddr, hcl⟩
  refine ⟨hacc, received4 testCfg tsOverflowDatagram4 .unicast (some hostIp4) [hostIp4],
    hacc, by unfold tsOverflowDatagram4; decide +kernel, by decide, rfl,
    some hostIp4, [hostIp4], ?_, ?_, rfl⟩
  · unfold SpecDest
    have hbg : (broadcastTo4 testCfg (destination4 tsOverflowDatagram4) ||
        multicast4 (destination4 tsOverflowDatagram4)) = false := by
      unfold testCfg dirBcast4 tsOverflowDatagram4; decide +kernel
    simp only [Bool.false_eq_true, ↓reduceIte, hbg]
    unfold tsOverflowDatagram4 hostIp4; decide +kernel
  · intro a
    simp only [List.mem_singleton, Bool.false_eq_true, ↓reduceIte, testCfg, beq_iff_eq]

/-- Negative witness 1 (R3-M2): when `timestamps = false`, silently dropping
the valid UDP datagram (`out = .none`) is REJECTED by `Recv4`. -/
theorem r3_m2_negative_ts_false_drop_rejected :
    ¬ Recv4 testCfg tsOverflowDatagram4 .unicast .none false := by
  intro h
  exact h ⟨r3_m2_positive_ts_false_accepted.1, by unfold tsOverflowDatagram4; decide +kernel, rfl⟩

/-- Negative witness 2 (R3-M2): when `timestamps = true`, the same overflow=15
Timestamp option IS rejected by `Accepted4`. -/
theorem r3_m2_negative_ts_true_rejected :
    ¬ Accepted4 testCfg tsOverflowDatagram4 .unicast true := by
  intro h
  have hc := h.2.2.2.1
  revert hc
  unfold optionsFault4 tsOverflowDatagram4
  decide +kernel

/-! ## R3-M4: `Ipv6Built` enforces extension-header fidelity (`req.options` / `pk.exts`) -/

/-- Valid 8-byte Destination Options header (Next Header = 17, Hdr Ext Len = 0, PadN(4)). -/
def destOptExt6 : List UInt8 := [17, 0, 1, 4, 0, 0, 0, 0]

def plainReq6 : Send where
  ipv6 := true
  source := hostIp6
  destination := peerIp6
  protocol := 17
  tos := 0
  hopLimit := some 64
  dontFragment := false
  options := []
  payload := [1, 2, 3, 4, 5, 6, 7, 8]

def optReq6 : Send := { plainReq6 with options := destOptExt6 }

/-- Plain 48-byte IPv6 UDP frame (no extension headers). -/
def plainFrame6 : StackBoundary.Frame :=
  ⟨peerIp6, [0x60, 0, 0, 0, 0, 8, 17, 64] ++ hostIp6 ++ peerIp6 ++ [1, 2, 3, 4, 5, 6, 7, 8], 0⟩

/-- 56-byte IPv6 UDP frame carrying `destOptExt6` (Next Header = 60 → 17). -/
def optFrame6 : StackBoundary.Frame :=
  ⟨peerIp6, [0x60, 0, 0, 0, 0, 16, 60, 64] ++ hostIp6 ++ peerIp6 ++ destOptExt6 ++
    [1, 2, 3, 4, 5, 6, 7, 8], 0⟩

/-- Positive witness 1 (R3-M4): `plainFrame6` satisfies `Ipv6Built` for `plainReq6` (`options = []`). -/
theorem r3_m4_positive_plain_built :
    Ipv6Built testCfg plainReq6 plainFrame6 := by
  refine ⟨rfl, rfl, rfl, (fun h => by revert h; decide), ?_⟩
  cases hm : ipv6Meaning (protocolConfig6 testCfg) plainFrame6.bytes with
  | none =>
    exfalso; revert hm; unfold plainFrame6 testCfg hostIp6 peerIp6; decide +kernel
  | some pk =>
    have hpk : pk.exts = [] ∧ pk.tail = .upper 17 40 ∧
        pk.header.src = addr6 hostIp6 ∧ pk.header.dst = addr6 peerIp6 ∧
        pk.header.trafficClass.toNat = 0 ∧ pk.header.hopLimit.toNat = 64 ∧
        pk.body = [1, 2, 3, 4, 5, 6, 7, 8] := by
      have h1 : (ipv6Meaning (protocolConfig6 testCfg) plainFrame6.bytes).map
          (fun p => p.exts.isEmpty && (p.tail == .upper 17 40) && (p.header.src == addr6 hostIp6) &&
            (p.header.dst == addr6 peerIp6) && (p.header.trafficClass.toNat == 0) &&
            (p.header.hopLimit.toNat == 64) && (p.body == [1, 2, 3, 4, 5, 6, 7, 8])) =
          some true := by
        unfold plainFrame6 testCfg hostIp6 peerIp6; decide +kernel
      rw [hm] at h1
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, List.isEmpty_iff,
        beq_iff_eq] at h1
      exact ⟨h1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
    refine ⟨pk, 40, ?_, ?_, hpk.2.1,
      by change slice plainFrame6.bytes 40 0 = []; simp [slice],
      fun _ => ⟨hpk.1, rfl⟩,
      hpk.2.2.1, hpk.2.2.2.1, hpk.2.2.2.2.1, hpk.2.2.2.2.2.1, hpk.2.2.2.2.2.2, rfl⟩
    · refine ⟨no_ipv6HasError _ _ (.upper 17 40)
          (by unfold plainFrame6 hostIp6 peerIp6; decide +kernel)
          (by unfold plainFrame6 hostIp6 peerIp6; decide +kernel)
          (by unfold plainFrame6 testCfg hostIp6 peerIp6; decide +kernel)
          (by unfold plainFrame6 testCfg hostIp6 peerIp6; decide +kernel)
          (by unfold plainFrame6 testCfg hostIp6 peerIp6; decide +kernel),
        by unfold plainFrame6 hostIp6 peerIp6; decide +kernel, hm,
        (fun hj => by revert hj; unfold plainFrame6 hostIp6 peerIp6; decide +kernel),
        (fun _ ht => by rw [hpk.2.1] at ht; cases ht),
        (fun _ hmem => by rw [hpk.1] at hmem; cases hmem),
        (fun _ ht => by rw [hpk.2.1] at ht; cases ht),
        (fun _ ht => by rw [hpk.2.1] at ht; cases ht),
        (fun _ hmem => by rw [hpk.1] at hmem; cases hmem)⟩
    · unfold Ipv6NodeMaySend; rw [hpk.2.2.1, hpk.2.2.2.1]
      unfold nodeAddresses testCfg addr6 hostIp6 peerIp6; decide +kernel

/-- Positive witness 2 (R3-M4): `optFrame6` satisfies `Ipv6Built` for `optReq6` (`options = destOptExt6`). -/
theorem r3_m4_positive_ext_built :
    Ipv6Built testCfg optReq6 optFrame6 := by
  refine ⟨rfl, rfl, rfl, (fun h => by revert h; decide), ?_⟩
  cases hm : ipv6Meaning (protocolConfig6 testCfg) optFrame6.bytes with
  | none =>
    exfalso; revert hm; unfold optFrame6 destOptExt6 testCfg hostIp6 peerIp6; decide +kernel
  | some pk =>
    have hpk : pk.exts = [{ pos := 40, nextHeader := 17, ext := .destination [.padN [0, 0, 0, 0]] }] ∧
        pk.tail = .upper 17 48 ∧
        pk.header.src = addr6 hostIp6 ∧ pk.header.dst = addr6 peerIp6 ∧
        pk.header.trafficClass.toNat = 0 ∧ pk.header.hopLimit.toNat = 64 ∧
        pk.body = [1, 2, 3, 4, 5, 6, 7, 8] := by
      have h1 : (ipv6Meaning (protocolConfig6 testCfg) optFrame6.bytes).map
          (fun p => (p.exts == [{ pos := 40, nextHeader := 17, ext := .destination [.padN [0, 0, 0, 0]] }]) &&
            (p.tail == .upper 17 48) && (p.header.src == addr6 hostIp6) &&
            (p.header.dst == addr6 peerIp6) && (p.header.trafficClass.toNat == 0) &&
            (p.header.hopLimit.toNat == 64) && (p.body == [1, 2, 3, 4, 5, 6, 7, 8])) =
          some true := by
        unfold optFrame6 destOptExt6 testCfg hostIp6 peerIp6; decide +kernel
      rw [hm] at h1
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨h1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
    refine ⟨pk, 48, ?_, ?_, hpk.2.1,
      by unfold optFrame6 destOptExt6 optReq6 hostIp6 peerIp6; decide +kernel,
      (fun h => by cases h), hpk.2.2.1, hpk.2.2.2.1, hpk.2.2.2.2.1, hpk.2.2.2.2.2.1,
      hpk.2.2.2.2.2.2, rfl⟩
    · refine ⟨no_ipv6HasError _ _ (.upper 17 48)
          (by unfold optFrame6 destOptExt6 hostIp6 peerIp6; decide +kernel)
          (by unfold optFrame6 destOptExt6 hostIp6 peerIp6; decide +kernel)
          (by unfold optFrame6 destOptExt6 testCfg hostIp6 peerIp6; decide +kernel)
          (by unfold optFrame6 destOptExt6 testCfg hostIp6 peerIp6; decide +kernel)
          (by unfold optFrame6 destOptExt6 testCfg hostIp6 peerIp6; decide +kernel),
        by unfold optFrame6 destOptExt6 hostIp6 peerIp6; decide +kernel, hm,
        (fun hj => by revert hj; unfold optFrame6 destOptExt6 hostIp6 peerIp6; decide +kernel),
        (fun _ ht => by rw [hpk.2.1] at ht; cases ht),
        (fun e hmem => by
          rw [hpk.1, List.mem_singleton] at hmem; subst hmem
          intro o ho; simp only [List.mem_singleton] at ho; subst ho; trivial),
        (fun _ ht => by rw [hpk.2.1] at ht; cases ht),
        (fun _ ht => by rw [hpk.2.1] at ht; cases ht),
        (fun e hmem o m i hf => by
          rw [hpk.1, List.mem_singleton] at hmem; subst hmem; cases hf)⟩
    · unfold Ipv6NodeMaySend; rw [hpk.2.2.1, hpk.2.2.2.1]
      unfold nodeAddresses testCfg addr6 hostIp6 peerIp6; decide +kernel

/-- Negative witness 1 (R3-M4): forging an unrequested Destination Options
header when `req.options = []` is REJECTED by `Ipv6Built`. -/
theorem r3_m4_negative_forged_ext_rejected :
    ¬ Ipv6Built testCfg plainReq6 optFrame6 := by
  rintro ⟨_, _, _, _, pk, off, henc, _, htail, _, hnoext, _, _, _, _, _, _⟩
  have hoff : off = 40 := (hnoext rfl).2
  subst hoff
  have hmean := henc.2.2.1
  have h1 : (ipv6Meaning (protocolConfig6 testCfg) optFrame6.bytes).map (·.tail == .upper 17 40) =
      some false := by
    unfold optFrame6 destOptExt6 testCfg hostIp6 peerIp6; decide +kernel
  rw [hmean] at h1
  simp [htail, plainReq6] at h1

/-- Negative witness 2 (R3-M4): silently stripping a transport-supplied
extension header (`req.options = destOptExt6`) is REJECTED by `Ipv6Built`. -/
theorem r3_m4_negative_stripped_ext_rejected :
    ¬ Ipv6Built testCfg optReq6 plainFrame6 := by
  rintro ⟨_, _, _, _, pk, off, henc, _, htail, hslice, _, _, _, _, _, _, _⟩
  have hmean := henc.2.2.1
  have h1 : (ipv6Meaning (protocolConfig6 testCfg) plainFrame6.bytes).map (·.tail == .upper 17 40) =
      some true := by
    unfold plainFrame6 testCfg hostIp6 peerIp6; decide +kernel
  rw [hmean] at h1
  simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at h1
  rw [htail] at h1
  injection h1 with _ hoff
  subst hoff
  simp [optReq6, destOptExt6, slice] at hslice

/-! ## R3-M5: `Ipv4DfDiscardReport` & `Ipv4ReassemblyTimeoutReport` on directed broadcast -/

def dirBcastCtx : Icmp4ErrorContext where
  isRouter := false
  srcIsBroadcast := fun a => a = 0xC00002FF#32
  host := hostAddresses testCfg
  supportsProtocol := fun p => p = 17
  arrivalNetwork := fun a => a.toNat / 256 = 0xC00002
  requiredOptionAbsent := fun _ => False

/-- Trusted IPv4 fragment-0 datagram addressed to subnet directed broadcast `192.0.2.255`,
with `dstIsBroadcast := false` (auditor's counterexample!). -/
def dirBcastFrag0Bytes : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 99, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 255] 10 ++
    [0x13, 0x88, 0x00, 0x35, 0x00, 0x08, 0x00, 0x00]

def dirBcastArrival : Ipv4Arrival where
  octets := dirBcastFrag0Bytes
  link := .unicast
  dstIsBroadcast := false

/-- Positive witness (R3-M5): when `ctx.host.directedBroadcast (v4Dst a.octets)`
holds with `a.dstIsBroadcast = false`, BOTH `Ipv4DfDiscardReport` and
`Ipv4ReassemblyTimeoutReport` cleanly allow `report = none` (no unsatisfiability!). -/
theorem r3_m5_positive_directed_broadcast_none :
    Ipv4DfDiscardReport dirBcastCtx dirBcastArrival 68 none ∧
    Ipv4ReassemblyTimeoutReport dirBcastCtx [dirBcastArrival] none := by
  have hdb : dirBcastCtx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst dirBcastArrival.octets)) := by
    unfold dirBcastCtx hostAddresses testCfg dirBcastArrival dirBcastFrag0Bytes dirBcast4
    decide +kernel
  refine ⟨Or.inr (Or.inr hdb), ?_⟩
  intro f hf _ _ _
  simp only [List.mem_singleton] at hf; subst hf
  exact Or.inr hdb

/-- Negative witness (R3-M5): for that same directed-broadcast arrival, sending
any ICMP error (`report = some ...`) is REJECTED by both `Ipv4DfDiscardReport`
and `Ipv4ReassemblyTimeoutReport`. -/
theorem r3_m5_negative_directed_broadcast_some_rejected :
    (∀ out x, ¬ Ipv4DfDiscardReport dirBcastCtx dirBcastArrival 68 (some (out, x))) ∧
    (∀ f out x, ¬ Ipv4ReassemblyTimeoutReport dirBcastCtx [dirBcastArrival] (some (f, out, x))) := by
  have hdb : dirBcastCtx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst dirBcastArrival.octets)) := by
    unfold dirBcastCtx hostAddresses testCfg dirBcastArrival dirBcastFrag0Bytes dirBcast4
    decide +kernel
  refine ⟨fun out x h => h.2.2.2.1 hdb, fun f out x h => ?_⟩
  obtain ⟨hmem, hresp⟩ := h
  simp only [List.mem_singleton] at hmem; subst hmem
  exact hresp.2.2.2.1 hdb

/-! ## Minor fixes verification (`R3-m1`, `R3-m2`, `R3-m3`) -/

/-- R3-m1: completed LSRR recording only `[source]` (case B, 0 intermediate gateways)
produces NO source-route option (`[]`), matching `IpProtoSpec.ReturnRouteRule`. -/
theorem r3_m1_returnRouteBytes4_empty :
    returnRouteBytes4 peerIp4 131 [0xC0000201#32] = (peerIp4, []) := by
  unfold returnRouteBytes4 peerIp4; decide

/-- R3-m2: `JumboTcpUrgentSend 65535 0 65535 none` is satisfiable (zero-payload
ACK with urgent byte at offset 65535), while splitting a 0-length segment is rejected. -/
theorem r3_m2_jumbo_urgent_65535_zero :
    JumboTcpUrgentSend 65535 0 65535 none ∧
    (∀ n, ¬ JumboTcpUrgentSend 65535 0 65535 (some n)) := by
  constructor
  · simp [JumboTcpUrgentSend]
  · intro n h; simp [JumboTcpUrgentSend] at h

/-- R3-m3: `HostConfig.withLinkParameters` accepts valid MTU `≥ 1280` and non-zero
hop limit, and ignores invalid `linkMtu < 1280` and `curHopLimit = 0`. -/
theorem r3_m3_withLinkParameters_guards :
    (testCfg.withLinkParameters ⟨1500, 128⟩).mtu6 = 1500 ∧
    (testCfg.withLinkParameters ⟨1500, 128⟩).defaultHopLimit = 128 ∧
    (testCfg.withLinkParameters ⟨500, 0⟩).mtu6 = testCfg.mtu6 ∧
    (testCfg.withLinkParameters ⟨500, 0⟩).defaultHopLimit = testCfg.defaultHopLimit := by
  simp [HostConfig.withLinkParameters, testCfg]

/-- RFC 4861 6.3.4 with RFC 8200 5: the IPv6 link MTU IP uses follows a
handed-up `LinkMTU` of at least 1280 octets up to the configured limit.
A smaller advertisement leaves the current MTU in effect. -/
theorem linkMtuAfter_follows_link :
    linkMtuAfter 1500 none ⟨1500, 64⟩ = some 1500 ∧
    linkMtuAfter 1500 (some 1500) ⟨1280, 0⟩ = some 1280 ∧
    linkMtuAfter 1500 (some 1500) ⟨1279, 0⟩ = some 1500 ∧
    linkMtuAfter 1400 (some 1280) ⟨1500, 0⟩ = some 1400 ∧
    (testCfg.withLinkMtu6 (linkMtuAfter testCfg.mtu6 none ⟨1500, 64⟩)).mtu6 = 1280 ∧
    (testCfg.withLinkMtu6 none).mtu6 = testCfg.mtu6 := by
  simp [linkMtuAfter, HostConfig.withLinkMtu6, testCfg]

/-- RFC 6946 §4 / RFC 8200 §4.5 concrete atomic IPv6 fragment (`nh = 44`,
Fragment Header with `next = 17`, `offset = 0`, `M = 0`, 8-byte UDP payload). -/
def atomicFrag6Pkt : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
  [17, 0, 0, 0, 0, 0, 0, 1] ++ List.replicate 8 0

/-- Concrete non-atomic IPv6 fragment (`offset = 0`, `M = 1`, 8-byte payload). -/
def nonAtomicFrag6Pkt : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
  [17, 0, 0, 1, 0, 0, 0, 1] ++ List.replicate 8 0

/-- Positive witness (RFC 6946 §4): an atomic IPv6 fragment (`offset = 0, M = 0`)
continues past the Fragment header in `walkFrom` to `.upper 17 48` and satisfies
`Accepted6` (while `hasFragmentHeader6` remains `true` for RFC 6980 §5). -/
theorem rfc6946_pos_atomic_fragment_accepted :
    walkFrom testCfg atomicFrag6Pkt (limit6 atomicFrag6Pkt) (byteAt atomicFrag6Pkt 6) 40 6 true =
      .upper 17 48 ∧
    Accepted6 testCfg atomicFrag6Pkt 17 48 ∧
    hasFragmentHeader6 atomicFrag6Pkt = true := by
  refine ⟨by unfold atomicFrag6Pkt testCfg peerIp6 hostIp6; decide +kernel,
    ⟨by unfold atomicFrag6Pkt WellFormed6 peerIp6 hostIp6; decide +kernel,
     by unfold atomicFrag6Pkt Addressed6 testCfg peerIp6 hostIp6 allNodes1 allNodes2
          solicitedHost6 source6 destination6; decide +kernel,
     by unfold atomicFrag6Pkt testCfg peerIp6 hostIp6; decide +kernel⟩,
    by unfold atomicFrag6Pkt hasFragmentHeader6 peerIp6 hostIp6; decide +kernel⟩

/-- Negative witness (RFC 6946 §4 / RFC 8200 §4.5): a non-atomic IPv6 fragment
(`M = 1`) stops at `.fragment 40 6` and is NOT accepted directly as an upper-layer
packet. -/
theorem rfc6946_neg_non_atomic_fragment_not_upper :
    walkFrom testCfg nonAtomicFrag6Pkt (limit6 nonAtomicFrag6Pkt) (byteAt nonAtomicFrag6Pkt 6) 40 6 true =
      .fragment 40 6 ∧
    ∀ pr pos, ¬ Accepted6 testCfg nonAtomicFrag6Pkt pr pos := by
  have hwalk : walkFrom testCfg nonAtomicFrag6Pkt (limit6 nonAtomicFrag6Pkt)
      (byteAt nonAtomicFrag6Pkt 6) 40 6 true = .fragment 40 6 := by
    unfold nonAtomicFrag6Pkt testCfg peerIp6 hostIp6; decide +kernel
  exact ⟨hwalk, fun pr pos h => by have h2 := h.2.2; rw [hwalk] at h2; cases h2⟩

#print axioms r3_c3_positive_reassembled4_checksum
#print axioms r3_c3_negative_stale_checksum_rejected
#print axioms r3_c5_positive_df_bad_args
#print axioms r3_c5_positive_df_no_route
#print axioms r3_c5_positive_mtu6_below_pmtu_too_large
#print axioms r3_c5_negative_df_fragmented_rejected
#print axioms r3_m2_positive_ts_false_accepted
#print axioms r3_m2_negative_ts_false_drop_rejected
#print axioms r3_m4_positive_plain_built
#print axioms r3_m4_positive_ext_built
#print axioms r3_m4_negative_forged_ext_rejected
#print axioms r3_m4_negative_stripped_ext_rejected
#print axioms r3_m5_positive_directed_broadcast_none
#print axioms r3_m5_negative_directed_broadcast_some_rejected
#print axioms rfc6946_pos_atomic_fragment_accepted
#print axioms rfc6946_neg_non_atomic_fragment_not_upper
#print axioms linkMtuAfter_follows_link

end FictionetSpec.Ip.AuditR3Witnesses
