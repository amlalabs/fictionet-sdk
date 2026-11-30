import Ip.Facts.Paths
import Ip.Facts.Transport

section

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

end FictionetSpec.Ip.AuditR3Witnesses

end

section

/-!
# Cross-Model RFC Audit Positive & Negative Witnesses (`audit-claude-udp-ip`)

Turns every IP-layer counterexample from the independent cross-model audit
(`audit-claude-udp-ip`, 2026-11-23) into permanent machine-checked **negative**
witnesses (proving the fixed spec rejects the RFC-violating behavior) paired
with **positive** witnesses (proving the fixed spec accepts valid RFC behavior
without deadlock):

* `C-IP-1`: `Ipv4Built` passes `toNetwork := true` to `Ipv4HostMaySend`, so a
  host can never put a `127/8` loopback destination onto the wire via a gateway
  (RFC 1122 3.2.1.3 (g)), and instead cleanly refuses with `.refused .arguments`
  while continuing to route non-loopback off-link destinations via the gateway.
* `M-IP-1`: `ipv4OptionErrors` ignores IPv4 Timestamp options (type 68) on
  receive when `timestampImplemented = false` beyond generic framing
  (RFC 1122 3.2.1.8 (e)), and `Ipv4ReceiverContract` is parameterized by
  `timestampImplemented` so non-Timestamp receivers can accept Timestamp options
  while Timestamp-implementing receivers still enforce all Timestamp rules.
* `M-IP-2`: `Ipv4TtlForward` upper-bounds the TTL decrement by
  `max 1 (residenceSeconds.getD 0)`, requiring exact decrement by 1 when
  `residenceSeconds = none` (RFC 791 3.2; RFC 1812 5.3.1).
* `m-IP-3`: `walkChain` includes `pos - 40` (per-fragment headers preceding the
  Fragment header) in the `fragmentTooLong` reassembled payload length check for
  non-first fragments as well as first fragments (RFC 8200 4.5).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.AuditClaudeWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness

/-! ## C-IP-1: `Ipv4Built` / `Ipv4Send` never puts `127/8` onto the network -/

/-- Test host with default gateway `192.0.2.1`. -/
def gwCfg : HostConfig := { testCfg with gateways4 := [peerIp4] }

def loopDst : List UInt8 := [127, 0, 0, 1]

def loopWire : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 127, 0, 0, 1] 10 ++
    [0, 53, 0, 53, 0, 8, 0, 0]

def loopDatagram : Ipv4Datagram := Witness.meaningOf loopWire

def loopReq : Send :=
  { ipv6 := false, source := hostIp4, destination := loopDst, protocol := 17, tos := 0,
    hopLimit := none, dontFragment := false, options := [],
    payload := [0, 53, 0, 53, 0, 8, 0, 0] }

/-- Negative witness 1 (C-IP-1): `Ipv4Built` rejects any datagram targeting
`127.0.0.1` (`toNetwork := true` enforces `¬ v4IsLoopback d.header.dst`). -/
theorem c_ip_1_neg_loopback_built_rejected (d : Ipv4Datagram) :
    ¬ Ipv4Built gwCfg 0 loopReq d := by
  intro h
  have hdst : d.header.dst = addr4 loopDst := h.2.2.2.2.1
  have hnlb : ¬ v4IsLoopback d.header.dst := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2
  rw [hdst] at hnlb
  exact hnlb (by unfold v4IsLoopback addr4 loopDst beNat; decide +kernel)

/-- Non-loopback off-link UDP datagram `192.0.2.2 -> 198.51.100.1`. -/
def nonLoopWire : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 1] 10 ++
    [0, 53, 0, 53, 0, 8, 0, 0]

def nonLoopDatagram : Ipv4Datagram := Witness.meaningOf nonLoopWire

def nonLoopReq : Send :=
  { ipv6 := false, source := hostIp4, destination := offLink4, protocol := 17, tos := 0,
    hopLimit := none, dontFragment := false, options := [],
    payload := [0, 53, 0, 53, 0, 8, 0, 0] }

def afterNonLoopPaths : HostPaths := ⟨[⟨sendKey nonLoopReq, peerIp4⟩], [], [], []⟩

private theorem nonLoopWire_plain : plainValid nonLoopWire = true := by decide +kernel
theorem nonLoopDatagram_options : nonLoopDatagram.header.options = [] := by decide +kernel
private theorem nonLoopWire_meaning : ipv4Meaning nonLoopWire true = some nonLoopDatagram := by
  decide +kernel

theorem nonLoopWire_encodes : Ipv4Encodes nonLoopDatagram nonLoopWire := by
  refine ⟨plainValid_valid nonLoopWire_plain true, by decide +kernel, by decide +kernel, ?_,
    nonLoopWire_meaning⟩
  rw [nonLoopDatagram_options]; intro o ho; cases ho

/-! ## M-IP-1: Optional IPv4 Timestamp option ignored when `timestampImplemented = false` -/

/-- `192.0.2.1 -> 192.0.2.2`, IHL 6, Timestamp option with length 4, ptr 5, flag 2. -/
def tsFlag2Wire : Bytes :=
  withChecksum [0x46, 0, 0, 24, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    68, 4, 5, 0x02] 10

/-- `192.0.2.1 -> 192.0.2.2`, IHL 6, Timestamp option with length 4, ptr 5, flag 0, overflow 15. -/
def tsFullWire : Bytes :=
  withChecksum [0x46, 0, 0, 24, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    68, 4, 5, 0xF0] 10

def afterPaths : HostPaths := ⟨[⟨sendKey loopReq, peerIp4⟩], [], [], []⟩

/-- Wire-level validity of `loopWire` (`192.0.2.2 -> 127.0.0.1`). -/
theorem loopWire_plain : plainValid loopWire = true := by decide +kernel

/-- `loopDatagram` carries no IPv4 options. -/
theorem loopDatagram_options : loopDatagram.header.options = [] := by decide +kernel

/-- `ipv4Meaning` decodes `loopWire` to `loopDatagram`. -/
theorem loopWire_meaning : ipv4Meaning loopWire true = some loopDatagram := by decide +kernel

/-- `loopWire` encodes `loopDatagram`. -/
theorem loopWire_encodes : Ipv4Encodes loopDatagram loopWire := by
  refine ⟨plainValid_valid loopWire_plain true, by decide +kernel, by decide +kernel, ?_,
    loopWire_meaning⟩
  rw [loopDatagram_options]; intro o ho; cases ho

/-- With `toNetwork := true`, `Ipv4HostMaySend` rejects `loopDatagram` (`127.0.0.1`). -/
theorem loop_hostMaySend :
    ¬ Ipv4HostMaySend (hostAddresses gwCfg) false true false loopDatagram := by
  unfold Ipv4HostMaySend hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
    v4IsLoopback
  decide +kernel

/-- `Ipv4Built` rejects `loopReq` for every datagram, including `loopDatagram`. -/
theorem loop_built : ¬ Ipv4Built gwCfg 0 loopReq loopDatagram :=
  c_ip_1_neg_loopback_built_rejected loopDatagram

/-- Gateway lookup (`FirstHop`) still resolves `127.0.0.1` to the default gateway,
showing it is specifically `Ipv4Built`/`Ipv4HostMaySend` (`toNetwork := true`) that
blocks loopback egress. -/
theorem loop_firstHop : FirstHop gwCfg emptyPaths (sendKey loopReq) peerIp4 := by
  refine FirstHop.byDefault peerIp4 (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro e he; simp [HostPaths.route, emptyPaths] at he
  · rintro ⟨-, h, -⟩; simp [emptyPaths] at h

/-- Concrete IPv4 receiver that does NOT implement Timestamp processing
(`timestampImplemented = false`). -/
def decode4NoTs (b : Bytes) : Except Ipv4Error Ipv4Datagram :=
  if b.length < 20 then .error .truncated
  else if v4Version b ≠ 4 then .error .badVersion
  else if v4Ihl b < 5 then .error .badIhl
  else if b.length < v4HeaderLen b then .error .truncated
  else if Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 then .error .badChecksum
  else if v4TotalLength b < v4HeaderLen b then .error .badTotalLength
  else if b.length < v4TotalLength b then .error .truncated
  else
    let f := frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))
    match f.error with
    | some e => .error e
    | none =>
      match interpretAll f.items false false with
      | .error e => .error e
      | .ok _ =>
        match ipv4Meaning b false false with
        | some d => .ok d
        | none => .error .truncated

private theorem optionErrors_kind_noTs (pos : Nat) (r : RawOption) (e : Ipv4Error)
    (h : e ∈ ipv4OptionErrors pos r false false) :
    Witness.optionKind e = true ∧ e.mandatory = true := by
  have hall : (ipv4OptionErrors pos r false false).all
      (fun e => Witness.optionKind e && e.mandatory) = true := by
    unfold ipv4OptionErrors
    cases r with
    | single _ => rfl
    | tlv t len d =>
      dsimp only
      split_ifs <;> simp [Witness.optionKind, Ipv4Error.mandatory]
  have hmem := (List.all_eq_true.mp hall) e h
  exact Bool.and_eq_true_iff.mp hmem

private theorem interpretAll_noTs_ok {items : List (Nat × RawOption)} {os : List (Nat × Ipv4Option)}
    (h : interpretAll items false false = .ok os) :
    ∀ p r, (p, r) ∈ items → ipv4OptionErrors p r false false = [] := by
  induction items generalizing os with
  | nil => intro _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨p0, r0⟩
    simp only [interpretAll, interpretIpv4Option, Bind.bind, Except.bind] at h
    cases he : ipv4OptionErrors p0 r0 false false with
    | cons _ _ => rw [he] at h; cases h
    | nil =>
      rw [he] at h
      cases htl : interpretAll tl false false with
      | error _ => rw [htl] at h; cases h
      | ok rest =>
        intro p r hm
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1; exact he
        · exact ih htl p r h2

private theorem interpretAll_noTs_error {items : List (Nat × RawOption)} {e : Ipv4Error}
    (h : interpretAll items false false = .error e) :
    ∃ p r, (p, r) ∈ items ∧ e ∈ ipv4OptionErrors p r false false := by
  induction items with
  | nil => simp [interpretAll] at h
  | cons hd tl ih =>
    rcases hd with ⟨p0, r0⟩
    simp only [interpretAll, interpretIpv4Option, Bind.bind, Except.bind] at h
    cases he : ipv4OptionErrors p0 r0 false false with
    | cons e' _ =>
      rw [he] at h; cases h
      exact ⟨p0, r0, List.mem_cons_self, by rw [he]; exact List.mem_cons_self⟩
    | nil =>
      rw [he] at h
      cases htl : interpretAll tl false false with
      | error e' =>
        rw [htl] at h; cases h
        obtain ⟨p, r, hm, herr⟩ := ih htl
        exact ⟨p, r, List.mem_cons_of_mem _ hm, herr⟩
      | ok _ => rw [htl] at h; cases h

private theorem hasError_option_noTs {b : Bytes} {e : Ipv4Error} (k : Witness.optionKind e = true) :
    Ipv4HasError b e false false ↔
      V4HeaderTrusted b ∧ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e false false := by
  cases e <;> simp [Witness.optionKind] at k <;> exact Iff.rfl

theorem decode4NoTs_contract : Ipv4ReceiverContract decode4NoTs false where
  rejects_for_real_errors := by
    intro b e h
    unfold decode4NoTs at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · cases h; exact Or.inl h1
    · cases h; exact ⟨by omega, h2⟩
    · cases h; exact ⟨by omega, h3⟩
    · cases h; exact Or.inr (Or.inl ⟨by omega, h4⟩)
    · cases h; exact ⟨by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩
    · cases h
      exact ⟨⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩, h6⟩
    · cases h; exact Or.inr (Or.inr ⟨by omega, h7⟩)
    · have trusted : V4HeaderTrusted b :=
        ⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩
      dsimp only at h
      cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
      | some e' =>
        rw [hf] at h; cases h
        exact (hasError_option_noTs (Witness.frame_error_kind _ _ e hf).1).mpr
          ⟨trusted, Or.inl hf⟩
      | none =>
        rw [hf] at h
        cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
        | error e' =>
          rw [hi] at h; cases h
          obtain ⟨p, r, hm, herr⟩ := interpretAll_noTs_error hi
          exact (hasError_option_noTs (optionErrors_kind_noTs p r e herr).1).mpr
            ⟨trusted, Or.inr (Or.inl ⟨p, r, hm, herr⟩)⟩
        | ok os =>
          rw [hi] at h
          have hc : b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧
              v4TotalLength b ≤ b.length ∧
              (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error = none :=
            ⟨by omega, by omega, by omega, by omega, hf⟩
          simp [ipv4Meaning, hc, hi] at h
  rejects_when_required := by
    intro b ⟨e, he, hmand⟩
    cases hd : decode4NoTs b with
    | error e' => exact ⟨e', rfl⟩
    | ok d =>
      exfalso
      unfold decode4NoTs at hd
      split_ifs at hd with h1 h2 h3 h4 h5 h6 h7
      dsimp only at hd
      cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
      | some _ => rw [hf] at hd; cases hd
      | none =>
        rw [hf] at hd
        cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
        | error _ => rw [hi] at hd; cases hd
        | ok os =>
          have hclean := interpretAll_noTs_ok hi
          cases e with
          | truncated => rcases he with h | h | h <;> omega
          | badVersion => exact he.2 (by omega)
          | badIhl => exact absurd he.2 (by omega)
          | badChecksum => exact he.2.2.2 (by simpa [ChecksumVerifies] using h5)
          | badTotalLength => exact absurd he.2 (by omega)
          | reservedFlag | fragmentMisaligned | optionDuplicate | twoSourceRoutes | nonzeroPadding =>
            cases hmand
          | optionNoLength _ | optionBadLength _ | optionBadPointer _ | optionBadFlag _ | optionNoRoom _ =>
            obtain ⟨-, hopts⟩ := he
            rcases hopts with f | ⟨q, r, hm, herr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
                ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
            · rw [hf] at f; cases f
            · rw [hclean q r hm] at herr; cases herr
            all_goals cases eq
  accepts_with_meaning := by
    intro b d h
    unfold decode4NoTs at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    dsimp only at h
    cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
      | error _ => rw [hi] at h; cases h
      | ok _ =>
        rw [hi] at h
        cases hm : ipv4Meaning b false false with
        | none => rw [hm] at h; cases h
        | some d' => rw [hm] at h; cases h; rfl
  accepts_valid := by
    intro b hval
    have c1 : ¬ b.length < 20 := fun h => hval .truncated (Or.inl h)
    have c2 : ¬ v4Version b ≠ 4 := fun h => hval .badVersion ⟨by omega, h⟩
    have c3 : ¬ v4Ihl b < 5 := fun h => hval .badIhl ⟨by omega, h⟩
    have c4 : ¬ b.length < v4HeaderLen b := fun h => hval .truncated (Or.inr (Or.inl ⟨by omega, h⟩))
    have c5 : ¬ Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 := fun h =>
      hval .badChecksum ⟨by omega, by omega, by omega, h⟩
    have trusted : V4HeaderTrusted b := ⟨by omega, by omega, by omega, by omega, Classical.not_not.mp c5⟩
    have c6 : ¬ v4TotalLength b < v4HeaderLen b := fun h => hval .badTotalLength ⟨trusted, h⟩
    have c7 : ¬ b.length < v4TotalLength b := fun h => hval .truncated (Or.inr (Or.inr ⟨by omega, h⟩))
    unfold decode4NoTs
    simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
    cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
    | some e =>
      exact absurd ((hasError_option_noTs (Witness.frame_error_kind _ _ e hf).1).mpr
        ⟨trusted, Or.inl hf⟩) (hval e)
    | none =>
      cases hi : interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items false false with
      | error e =>
        obtain ⟨p, r, hm, herr⟩ := interpretAll_noTs_error hi
        exact absurd ((hasError_option_noTs (optionErrors_kind_noTs p r e herr).1).mpr
          ⟨trusted, Or.inr (Or.inl ⟨p, r, hm, herr⟩)⟩) (hval e)
      | ok os =>
        have hc : b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧
            v4TotalLength b ≤ b.length ∧
            (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error = none :=
          ⟨by omega, by omega, by omega, by omega, hf⟩
        simp only [ipv4Meaning, hc, and_self, ↓reduceIte, hi]
        exact ⟨_, rfl⟩

/-- `Ipv4MustReject` rejects `tsFullWire` when `timestampImplemented = true` (the
default) and does NOT mandatory-reject it when `timestampImplemented = false`. -/
theorem tsFull_mustReject_default :
    Ipv4MustReject tsFullWire ∧ ¬ Ipv4MustReject tsFullWire false := by
  refine ⟨?_, ?_⟩
  · refine ⟨.optionBadFlag 23, ⟨?_, Or.inr (Or.inl ⟨20, .tlv 68 4 [5, 0xF0], ?_, ?_⟩)⟩, rfl⟩
    · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
    · decide +kernel
    · decide +kernel
  · rintro ⟨e, he, hmand⟩
    have hferr : (frameIpv4Options 20 (slice tsFullWire 20 (v4HeaderLen tsFullWire - 20))).error = none := by
      decide +kernel
    have hfitems : (frameIpv4Options 20 (slice tsFullWire 20 (v4HeaderLen tsFullWire - 20))).items =
        [(20, .tlv 68 4 [5, 0xF0])] := by decide +kernel
    cases e with
    | truncated => revert he; unfold Ipv4HasError; decide +kernel
    | badVersion => revert he; unfold Ipv4HasError; decide +kernel
    | badIhl => revert he; unfold Ipv4HasError; decide +kernel
    | badChecksum => revert he; unfold Ipv4HasError ChecksumVerifies; decide +kernel
    | badTotalLength => revert he; unfold Ipv4HasError V4HeaderTrusted ChecksumVerifies; decide +kernel
    | reservedFlag | fragmentMisaligned | optionDuplicate | twoSourceRoutes | nonzeroPadding =>
      cases hmand
    | optionNoLength _ | optionBadLength _ | optionBadPointer _ | optionBadFlag _ | optionNoRoom _ =>
      obtain ⟨-, hopts⟩ := he
      unfold Ipv4OptionsError at hopts
      rcases hopts with hf | ⟨p, r, hmem, herr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
      · rw [hferr] at hf; cases hf
      · rw [hfitems] at hmem
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        simp [ipv4OptionErrors] at herr
      all_goals cases eq

/-! ## M-IP-2: `Ipv4TtlForward` bounds the decrement by `max 1 (residenceSeconds.getD 0)` -/

def ttlHeader (ttl : Nat) : Ipv4Header :=
  { ihl := 5, tos := 0, totalLength := 20, identification := 1, reservedFlag := false,
    df := false, mf := false, fragmentOffset := 0, ttl := BitVec.ofNat 8 ttl,
    protocol := 17, checksum := 0, src := 0xC0000201#32, dst := 0xC6336401#32,
    options := [] }

/-! ## m-IP-3: `walkChain` `fragmentTooLong` counts non-first Per-Fragment headers (`pos - 40`) -/

def fragWalkCfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- Helper: IPv6 non-first fragment with an 8-octet Hop-by-Hop header (PadN(4))
at offset 40, Fragment header at offset 48 (`pos - 40 = 8`), Fragment Offset =
`8184` (`8 * 8184 = 65472`), `M = 0`, and `dataLen` trailing fragment octets. -/
def nonFirstFrag6 (dataLen : Nat) : Bytes :=
  let pl := 16 + dataLen
  [0x60, 0, 0, 0, UInt8.ofNat (pl / 256), UInt8.ofNat (pl % 256), 0, 64] ++
  peerIp6 ++ hostIp6 ++
  [44, 0, 1, 4, 0, 0, 0, 0] ++
  [17, 0, 0xFF, 0xC0, 0, 0, 0, 1] ++
  List.replicate dataLen 0

/-! ## Address initialization: the one this-network source, and the acquiring unicast

`Ipv4HostMaySend` (strengthened): a source in 0.0.0.0/8 is sent only for an
initializing UDP datagram from 0.0.0.0 exactly to the limited broadcast
address (RFC 1122 3.2.1.3 (a), RFC 2131 4.1). `Ipv4AcquiringTakes`: the
unicast a host acquiring its address takes for the acquisition alone (RFC
2131 4.1). -/

/-- A host with no address yet. -/
def unaddressed : Ipv4HostConfig :=
  { ownAddress := fun _ => False, directedBroadcast := fun _ => False, memberOf := fun _ => False }

/-- A UDP (or `proto`) datagram from `src` to `dst`, TTL 64. -/
def initDatagram (proto : Nat) (src dst : Nat) : Ipv4Datagram :=
  { header :=
      { ihl := 5, tos := 0, totalLength := 28, identification := 0, reservedFlag := false,
        df := false, mf := false, fragmentOffset := 0, ttl := 64,
        protocol := BitVec.ofNat 8 proto, checksum := 0, src := BitVec.ofNat 32 src,
        dst := BitVec.ofNat 32 dst, options := [] },
    payload := [0, 68, 0, 67, 0, 8, 0, 0] }

/-- Positive: the initializing UDP broadcast from 0.0.0.0 may be sent. -/
theorem init_udp_broadcast_may_send :
    Ipv4HostMaySend unaddressed true true true (initDatagram 17 0 0xFFFFFFFF) := by
  unfold Ipv4HostMaySend initDatagram unaddressed
  refine ⟨by decide, Or.inr ⟨rfl, by decide, by unfold v4IsLimitedBroadcast; decide, by decide⟩,
    by unfold v4IsThisNetwork; decide, fun _ => ⟨by unfold v4IsLoopback; decide,
      by unfold v4IsLoopback; decide⟩, fun _ => Or.inl (by unfold v4IsLimitedBroadcast; decide)⟩

/-- The source clause of `Ipv4HostMaySend` fails for a this-network source of
an initializing datagram unless it is UDP from 0.0.0.0 to 255.255.255.255. -/
private theorem init_source_refused (proto src dst : Nat) (init : Bool)
    (h : ¬ (init = true ∧ (BitVec.ofNat 32 src).toNat = 0 ∧
      v4IsLimitedBroadcast (BitVec.ofNat 32 dst) ∧ (BitVec.ofNat 8 proto).toNat = 17)) :
    ¬ Ipv4HostMaySend unaddressed init true false (initDatagram proto src dst) := by
  unfold Ipv4HostMaySend initDatagram unaddressed
  rintro ⟨-, ⟨hown, -⟩ | hinit, -⟩
  · exact hown
  · exact h hinit

/-- Negative: an initializing unicast from 0.0.0.0 is refused. -/
theorem init_unicast_refused :
    ¬ Ipv4HostMaySend unaddressed true true false (initDatagram 17 0 0xC0000201) :=
  init_source_refused 17 0 0xC0000201 true (by
    rintro ⟨-, -, hb, -⟩; unfold v4IsLimitedBroadcast at hb; revert hb; decide)

/-- Negative: an initializing {0, Host-number} source is refused. -/
theorem init_host_number_source_refused :
    ¬ Ipv4HostMaySend unaddressed true true false (initDatagram 17 5 0xFFFFFFFF) :=
  init_source_refused 17 5 0xFFFFFFFF true (by rintro ⟨-, hz, -⟩; revert hz; decide)

/-- Negative: an initializing broadcast that is not UDP is refused. -/
theorem init_non_udp_refused :
    ¬ Ipv4HostMaySend unaddressed true true false (initDatagram 6 0 0xFFFFFFFF) :=
  init_source_refused 6 0 0xFFFFFFFF true (by rintro ⟨-, -, -, hp⟩; revert hp; decide)

/-- Negative: 0.0.0.0 outside initialization is refused. -/
theorem uninitialized_zero_source_refused :
    ¬ Ipv4HostMaySend unaddressed false true false (initDatagram 17 0 0xFFFFFFFF) :=
  init_source_refused 17 0 0xFFFFFFFF false (by rintro ⟨h, -⟩; cases h)

/-- An offer from 192.0.2.1 to the offered 10.0.0.5. -/
def offerDatagram : Ipv4Datagram := initDatagram 17 0xC0000201 0x0A000005

/-- Positive: an acquiring host takes the unicast offer in a frame to it. -/
theorem acquiring_takes_unicast_offer :
    Ipv4AcquiringTakes unaddressed true true offerDatagram := by
  unfold Ipv4AcquiringTakes offerDatagram initDatagram unaddressed Ipv4DestinedForHost
    Ipv4SourceInvalid
  refine ⟨rfl, rfl, by decide, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [v4IsThisNetwork, v4IsLoopback, v4IsMulticast, v4IsLimitedBroadcast,
      v4IsZeroBroadcast, v4IsClassE]

/-- Negative: a host not acquiring does not take it (RFC 1122 3.2.1.3). -/
theorem not_acquiring_discards_unicast_offer :
    ¬ Ipv4AcquiringTakes unaddressed false true offerDatagram := fun h => nomatch h.1

/-- Negative: in a link-layer broadcast it is not taken (RFC 1122 3.3.6). -/
theorem acquiring_discards_link_broadcast_unicast :
    ¬ Ipv4AcquiringTakes unaddressed true false offerDatagram := fun h => nomatch h.2.1

/-- Negative: a datagram that is not UDP is not taken. -/
theorem acquiring_discards_non_udp :
    ¬ Ipv4AcquiringTakes unaddressed true true (initDatagram 6 0xC0000201 0x0A000005) := by
  rintro ⟨-, -, hp, -⟩
  revert hp; unfold initDatagram; decide

/-- Negative: a fragment is not taken. -/
theorem acquiring_discards_fragment :
    ¬ Ipv4AcquiringTakes unaddressed true true
      { offerDatagram with header := { offerDatagram.header with mf := true } } := by
  rintro ⟨-, -, -, hmf, -⟩
  cases hmf

/-! ## IPv6 address initialization: the unspecified source `::`

`Ipv6Built` lets a send go from `::` only when the datagram is one of address
initialization (`Initialization6Send`): an initializing ICMPv6 datagram with
Hop Limit 255 to a solicited-node group (Duplicate Address Detection's
Neighbor Solicitation, RFC 4862 5.4.2) or to the all-routers group (a Router
Solicitation, RFC 4861 6.3.7, 4.1). The initialization flag alone is not
enough. -/

/-- The unspecified address `::`. -/
def unspec6 : List UInt8 := List.replicate 16 0

/-- The solicited-node group of `2001:db8::1:2:3`: `FF02::1:FF02:0003`. -/
def solNode6 : List UInt8 := [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xff, 0x02, 0x00, 0x03]

/-- A unicast address, `2001:db8::1`. -/
def uni6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- A send from `::` to `dst` of protocol `proto`, Hop Limit `hl`, the
initialization flag `init`. -/
def fromUnspec6 (dst : List UInt8) (proto : Nat) (hl : Option Nat) (init : Bool) : Send :=
  { ipv6 := true, source := unspec6, destination := dst, protocol := proto, tos := 0,
    hopLimit := hl, dontFragment := false, options := [], payload := [], initializing := init }

/-- Positive: Duplicate Address Detection's Neighbor Solicitation from `::`
to the target's solicited-node group is a send of address initialization. -/
theorem dad_ns_from_unspec_initializes :
    Initialization6Send (fromUnspec6 solNode6 58 (some 255) true) = true := by decide

/-- Positive: a Router Solicitation from `::` to all-routers is one. -/
theorem rs_from_unspec_initializes :
    Initialization6Send (fromUnspec6 allRouters6 58 (some 255) true) = true := by decide

/-- Negative: the initialization flag alone is not enough: TCP from `::` is
built by no packet. -/
theorem tcp_from_unspec_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 uni6 6 (some 255) true) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

/-- Negative: an ICMPv6 datagram from `::` to a unicast address (an Echo
Request, a Neighbor Solicitation not for Duplicate Address Detection) is
built by no packet. -/
theorem icmp_unicast_from_unspec_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 uni6 58 (some 255) true) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

/-- Negative: a Neighbor Solicitation from `::` with a Hop Limit other than
255 (one a receiver discards, RFC 4861 7.1.1) is built by no packet. -/
theorem ns_hop_limit_from_unspec_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 solNode6 58 (some 64) true) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

/-- Negative: without the initialization flag, not even the Neighbor
Solicitation goes from `::`. -/
theorem ns_without_init_not_built (cfg : HostConfig) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg (fromUnspec6 solNode6 58 (some 255) false) f := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (by decide)) (by decide)

end FictionetSpec.Ip.AuditClaudeWitnesses

end

section

/-!
# Receiving ICMP errors that carry an RFC 4884 extension structure

Routers append RFC 4884 extension structures to ICMP errors, and receivers
that know nothing about extensions must still understand those errors (RFC
4884 section 5, backwards compatibility): the original datagram field still
starts with the invoking packet's header and first octets, and a receiver
that ignores the length attribute still finds them there.

These witnesses take one ICMPv4 Time Exceeded and one ICMPv6 Time Exceeded
as a router sends them with an extension structure: the length attribute set
(ICMPv4 octet 5 = 32 words of 32 bits, ICMPv6 octet 4 = 16 words of 64 bits,
both 128 octets), the original datagram (an IPv4 or IPv6 header and the UDP
header from port 1234 to port 53) zero padded to 128 octets, then an
extension structure (version 2, a transmitted checksum, one 8-octet object),
and the message checksum over all of it. The wire spec accepts each one with
no receive error, reads it as a Time Exceeded whose quote starts with the
original datagram, finds protocol 17 in the quote, and, read the RFC 4884
way (`icmpMultipart`), separates the 128-octet original datagram from an
extension structure that parses. The negative witnesses: a length attribute
that runs past the message is an improperly specified length (RFC 4884 9),
and a changed extension octet breaks the message checksum, which covers the
whole message, the structure included.
-/

namespace FictionetSpec.Ip
namespace IcmpExtRecv

/-- The UDP header of the invoking IPv4 datagram: port 1234 to port 53,
Length 8, its checksum over the IPv4 pseudo-header. -/
def udpHeader4 : Bytes := [4, 210, 0, 53, 0, 8, 14, 160]

/-- The UDP header of the invoking IPv6 packet: port 1234 to port 53, Length 8,
its checksum over the IPv6 pseudo-header (RFC 8200 8.1: never zero). -/
def udpHeader6 : Bytes := [4, 210, 0, 53, 0, 8, 159, 98]

/-- The invoking IPv4 datagram: 192.0.2.1 to 198.51.100.2, TTL 1, UDP, with
its header checksum. -/
def original4 : Bytes :=
  [69, 0, 0, 28, 0, 1, 0, 0, 1, 17, 205, 153, 192, 0, 2, 1, 198, 51, 100, 2] ++ udpHeader4

/-- The invoking IPv6 packet: 2001:db8::1 to 2001:db8::2, Hop Limit 1, UDP. -/
def original6 : Bytes :=
  [96, 0, 0, 0, 0, 8, 17, 1,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
   32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] ++ udpHeader6

/-- An extension structure (RFC 4884 7, 8): version 2, Reserved zero, its
checksum, and one object of Length 8, Class-Num 1, C-Type 1, four octets of
payload. -/
def extensionStructure : Bytes := [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 239]

/-- ICMPv4 Time Exceeded, code 0, length attribute 32, the original datagram
padded to 128 octets, then the extension structure. -/
def timeExceeded4 : Bytes :=
  [11, 0, 225, 48, 0, 32, 0, 0] ++ original4 ++ List.replicate 100 0 ++ extensionStructure

/-- The error router 2001:db8::ff and the error's destination 2001:db8::1. -/
def router6 : BitVec 128 := 0x20010db80000000000000000000000ff
def host6 : BitVec 128 := 0x20010db8000000000000000000000001

/-- ICMPv6 Time Exceeded, code 0, length attribute 16, the original packet
padded to 128 octets, then the extension structure; checksum over the
pseudo-header from `router6` to `host6`. -/
def timeExceeded6 : Bytes :=
  [3, 0, 30, 207, 16, 0, 0, 0] ++ original6 ++ List.replicate 80 0 ++ extensionStructure

/-- The structure the extension octets carry. -/
def extension : IcmpExtension := ⟨[⟨1, 1, [222, 173, 190, 239]⟩]⟩

end IcmpExtRecv
end FictionetSpec.Ip

end

section

/-!
# Witnesses: the local representation of an IPv6 path (RFC 8201 4, 5.2)

RFC 8201 5.2 leaves the local representation of a path to the node
(`HostConfig.pmtuPath6`, `pmtuKey`). These witnesses check the Packet Too Big
rule (`TooBigReceived6`) under a representation that keeps one estimate per
destination, and its RFC 8201 4 checks:

* a Packet Too Big lowers the estimate of the path it names, and of every path
  sharing its representation, and of no other (`perDestination_lowers`);
* the estimate kept under the path's own key instead of its representation is
  not what the rule allows (`perDestination_wrongKey_rejected`);
* a report below 1280 octets changes nothing (`perDestination_below1280_kept`,
  `perDestination_below1280_lowered_rejected`);
* a report above the estimate never raises it
  (`perDestination_raise_rejected`);
* a message whose quote matches no packet this node sent may be discarded, and
  one that does may not (`perDestination_forged_kept`,
  `perDestination_sent_kept_rejected`).
-/

namespace FictionetSpec.Ip.Host
namespace Witness

/-- `cfg0` keeping one PMTU estimate per IPv6 destination (RFC 8201 5.2: "An
implementation could use the destination address as the local representation
of a path"). -/
def cfgDest : HostConfig := { cfg0 with pmtuPath6 := fun k => ⟨true, [], k.destination, 0⟩ }

/-- Another source and Traffic Class to the destination of `k6`. -/
def k6b : PathKey := ⟨true, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], k6.destination, 40⟩

/-- A path to another destination. -/
def k6c : PathKey := ⟨true, me6, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10], 0⟩

/-- The state after a Packet Too Big reporting 1400 about `k6` at time 7. -/
def stDest : HostPaths := tooBig6Step cfgDest st0 7 k6 1400

/-- The estimate recorded under the path's own key, not its representation. -/
def stOwnKey : HostPaths := putPath st0 ⟨k6, 1400, some 7, none⟩

/-- A state with the estimate raised back to 1450. -/
def stRaised : HostPaths := putPath stDest ⟨pmtuKey cfgDest k6, 1450, some 9, none⟩

end Witness
end FictionetSpec.Ip.Host

end

section

/-!
# RFC 791 §3.2 IPv4 TX Fragmentation Positive & Negative Witnesses

Concrete machine-checked **positive** and **negative** witnesses for
`Ipv4Fragmentation` and `Ipv4MustNotFragment` (RFC 791 section 3.2):

* Positive 1: 2-fragment split of a 60-byte payload over MTU 68 (`chunk = 48`,
  frag 0 = 48 bytes at offset 0 with `MF = true`, frag 1 = 12 bytes at offset
  6 with `MF = false`, both sharing `identification = 42`, `DF = false`).
* Positive 2: 3-fragment split of a 100-byte payload over MTU 68 (`48 + 48 + 4`,
  offsets `0, 6, 12`, `MF = true, true, false`).
* Positive 3: `Ipv4MustNotFragment` holds when `DF = true` and `totalLength > mtu`.
* Negative 1: `DF = true` is rejected by `Ipv4Fragmentation`.
* Negative 2: Non-final fragment with `MF = false` is rejected.
* Negative 3: Non-final fragment whose payload is not 8-byte aligned (50 bytes)
  is rejected.
* Negative 4: Fragment with mismatched `identification` is rejected.
* Negative 5: Fragment exceeding `mtu` is rejected.
* Negative 6: `mtu < 68` (below RFC 791 section 3.2 minimum) is rejected.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.TxFragWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Witness

/-- Build a 20-octet no-options IPv4 datagram wire representation with valid
checksum from `(id, df, mf, fragOffUnits, payload)`. -/
def mkV4Wire (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes) : Bytes :=
  let total := 20 + payload.length
  let flags : Nat :=
    (if df then 0x4000 else 0) + (if mf then 0x2000 else 0) + (offUnits % 8192)
  let hdr := withChecksum
    [0x45, 0, UInt8.ofNat (total / 256), UInt8.ofNat (total % 256),
     UInt8.ofNat (id / 256), UInt8.ofNat (id % 256),
     UInt8.ofNat (flags / 256), UInt8.ofNat (flags % 256),
     64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10
  hdr ++ payload

def mkV4Dg (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes) : Ipv4Datagram :=
  Witness.meaningOf (mkV4Wire id df mf offUnits payload)

theorem mkV4Wire_encodes (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes)
    (hp : plainValid (mkV4Wire id df mf offUnits payload) = true)
    (hlen : (mkV4Wire id df mf offUnits payload).length =
      v4TotalLength (mkV4Wire id df mf offUnits payload))
    (hsum : (mkV4Wire id df mf offUnits payload).take
        (v4HeaderLen (mkV4Wire id df mf offUnits payload)) =
      withChecksum ((mkV4Wire id df mf offUnits payload).take
        (v4HeaderLen (mkV4Wire id df mf offUnits payload))) 10)
    (hm : ipv4Meaning (mkV4Wire id df mf offUnits payload) true =
      some (mkV4Dg id df mf offUnits payload))
    (hopts : (mkV4Dg id df mf offUnits payload).header.options = []) :
    Ipv4Encodes (mkV4Dg id df mf offUnits payload) (mkV4Wire id df mf offUnits payload) := by
  refine ⟨plainValid_valid hp true, hlen, hsum, ?_, hm⟩
  rw [hopts]; intro o ho; cases ho

def pay60 : Bytes := List.replicate 60 0x41
def pay48 : Bytes := List.replicate 48 0x41
def pay12 : Bytes := List.replicate 12 0x41
def pay50 : Bytes := List.replicate 50 0x41
def pay10 : Bytes := List.replicate 10 0x41
def pay100 : Bytes := List.replicate 100 0x42
def pay48b : Bytes := List.replicate 48 0x42
def pay4b : Bytes := List.replicate 4 0x42

def orig60 : Ipv4Datagram := mkV4Dg 42 false false 0 pay60
def orig60Df : Ipv4Datagram := mkV4Dg 42 true false 0 pay60
def frag0_48 : Ipv4Datagram := mkV4Dg 42 false true 0 pay48
def frag1_12 : Ipv4Datagram := mkV4Dg 42 false false 6 pay12

def orig100 : Ipv4Datagram := mkV4Dg 99 false false 0 pay100
def f3_0 : Ipv4Datagram := mkV4Dg 99 false true 0 pay48b
def f3_1 : Ipv4Datagram := mkV4Dg 99 false true 6 pay48b
def f3_2 : Ipv4Datagram := mkV4Dg 99 false false 12 pay4b

theorem orig60_enc : Ipv4Encodes orig60 (mkV4Wire 42 false false 0 pay60) :=
  mkV4Wire_encodes 42 false false 0 pay60
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem frag0_48_enc : Ipv4Encodes frag0_48 (mkV4Wire 42 false true 0 pay48) :=
  mkV4Wire_encodes 42 false true 0 pay48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem frag1_12_enc : Ipv4Encodes frag1_12 (mkV4Wire 42 false false 6 pay12) :=
  mkV4Wire_encodes 42 false false 6 pay12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## RFC 6864 §4.1–4.3 IPv4 Atomic (`DF=1, ID=0`) vs Non-Atomic (`DF=0`) Witnesses -/

/-- Atomic IPv4 datagram (`DF = true, MF = false, FO = 0, ID = 0`). -/
def atomicZeroId : Ipv4Datagram := mkV4Dg 0 true false 0 pay12

/-- Non-atomic IPv4 datagram (`DF = false, MF = false, FO = 0, ID = 7`). -/
def nonAtomicId7 : Ipv4Datagram := mkV4Dg 7 false false 0 pay12

/-- Positive witness (RFC 6864 §4.1): `DF = true, MF = false, FO = 0` is atomic. -/
theorem rfc6864_pos_atomic_df1_id0 : Ipv4Atomic atomicZeroId := by
  unfold Ipv4Atomic atomicZeroId; decide +kernel

/-- Negative witness (RFC 6864 §4.1): `DF = false` is NOT atomic. -/
theorem rfc6864_neg_df0_not_atomic : ¬ Ipv4Atomic nonAtomicId7 := by
  unfold Ipv4Atomic nonAtomicId7; decide +kernel

/-- Minimal host configuration for `Ipv4Built` RFC 6864 witnesses. -/
def rfc6864Cfg : Host.HostConfig where
  local4 := fun a => a == [192, 0, 2, 1]
  broadcast4 := fun a => a == [192, 0, 2, 255]
  groups4 := fun _ => false
  own6 := fun _ => false
  anycast6 := fun _ => false
  groups6 := fun _ => false
  upper4 := fun n => n != 1
  upper6 := fun _ => false
  upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
  knownOption6 := fun _ => false
  mask4 := fun _ => 0xFFFFFF00#32
  onLink6 := fun _ => false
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
  discover4 := false
  discover6 := false

end FictionetSpec.Ip.TxFragWitnesses

end
