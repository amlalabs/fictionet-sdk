import IpLayerPmtu
import RfcFormIpReading

/-! # The IP layer's host configuration and routing, in `rfc/ip`'s terms

Reads `HostConfig` (`hostOf`) off the layer's `Config`, configured address
lists `e4 : List Cidr4`, `e6 : List Cidr6`, and dynamic multicast group lists
`g4 : List U32`, `g6 : List U128`, matching `RfcFormIpReading.ipHostOf`
definitionally. Proves:
* `hostOf_valid` under universal-MTU `ConfigOk` (dual-stack, IPv4-only,
  IPv6-only, MTU ≥ 576 or ≥ 1280 up to 65,535);
* exact functional specs for `mask4`, `mask6`, `payload_limits`, `Host.tick`,
  `Host.holds4`, `Host.holds6`, `v6.Host.own6`, `Host.has_group4`,
  `Host.has_group6`, `Host.is_direct4`, `Host.next_hop4_for_at`,
  `Host.next_hop4_for`, `Host.next_hop6`, `Host.next_hop6_v6`;
* unconditional `FirstHop` + `CacheAfterSend` specs (`firstHop4_of_hop4For`
  and `firstHop6_of_hop6`) including the 1-entry RFC 1122 3.2.2.2 IPv4
  Redirect cache;
* `Ip.addrs_valid_spec` and `Host.add4`/`Host.add6` specs for `Ip.build`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

/-! ## Masks, broadcasts, solicited-node groups, and `hostOf` -/

/-- The 32-bit mask of a prefix of `k` bits, as `mask4` computes it. -/
abbrev maskOf (k : Nat) : BitVec 32 := RfcFormIpReading.ipMask4 k

/-- The 128-bit mask of a prefix of `k` bits, as `mask6` computes it. -/
abbrev mask6Of (k : Nat) : BitVec 128 := RfcFormIpReading.ipMask6 k

/-- The directed broadcast of an IPv4 CIDR (prefixes shorter than 31 bits). -/
def directed (e : Cidr4) : BitVec 32 :=
  RfcFormIpReading.ipDirected e.address e.«prefix»

/-- `ff01::1`, the interface-local all-nodes group (RFC 4291 2.7.1). -/
def allNodes1 : List UInt8 := [255, 1] ++ List.replicate 13 0 ++ [1]

/-- `ff02::1`, the link-local all-nodes group (RFC 4291 2.7.1). -/
def allNodes2 : List UInt8 := [255, 2] ++ List.replicate 13 0 ++ [1]

/-- The solicited-node multicast group of an IPv6 address (RFC 4291 2.7.1). -/
def solicitedOf (a : U128) : List UInt8 :=
  [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ (natBytes 16 a.val).drop 13

/-- The `rfc/ip` `HostConfig` of a layer with configuration `c`, configured
addresses `e4` / `e6`, and dynamic multicast groups `g4` / `g6`. Definitionally
equal to `RfcFormIpReading.ipHostOf`. -/
def hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) : HostConfig :=
  RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms
    (e4.map fun e => (e.address, e.«prefix»))
    (e6.map fun e => (e.address, e.«prefix»))
    g4 g6

/-- The host choices fixed by `layers/ip`. Definitionally equal to
`RfcFormIpReading.ipHostChoices`. -/
abbrev ipChoices : Whole.Choices := RfcFormIpReading.ipHostChoices

/-- Configuration facts established by `Ip::build`:
* universal MTU: `≥ 1280` when IPv6 addresses are configured, `≥ 576` otherwise,
  and `≤ 65535`;
* positive default TTL/hop limit and positive IPv4 reassembly timeout;
* `any_ip = false`;
* valid IPv4 unicast addresses (not `0/8`, `127/8`, `≥ 224/4`, not any
  configured directed broadcast, directed broadcast ≠ `255.255.255.255`,
  prefix ≤ 32);
* valid IPv6 unicast addresses (prefix ≤ 128, non-multicast, non-unspecified,
  non-loopback);
* reportable IPv4/IPv6 multicast groups (`g4`, `g6`). -/
def ConfigOk (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) : Prop :=
  (if e6 = [] then 576 else 1280) ≤ c.mtu.val ∧ c.mtu.val ≤ 65535 ∧
  0 < c.hop_limit.val ∧
  0 < c.reassembly_timeout_ms.val ∧
  c.any_ip = false ∧
  (∀ e ∈ e4, e.«prefix».val ≤ 32 ∧
    e.address.val / 16777216 ≠ 0 ∧ e.address.val / 16777216 ≠ 127 ∧
    e.address.val / 16777216 < 224 ∧
    (e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295) ∧
    ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat) ∧
  (∀ e ∈ e6, e.«prefix».val ≤ 128 ∧
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) ∧
  (∀ g ∈ g4, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32) ∧
  (∀ g ∈ g6, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧ g ≠ mld.ALL_NODES)

theorem hostOf_local4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).local4 a = e4.any (fun e => a == natBytes 4 e.address.val) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, List.any_map, Function.comp_def]

theorem hostOf_broadcast4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).broadcast4 a =
      e4.any (fun e => decide (e.«prefix».val < 31) && a == natBytes 4 (directed e).toNat) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, directed, List.any_map, Function.comp_def]

theorem hostOf_groups4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).groups4 a =
      (a == ([224, 0, 0, 1] : List UInt8) || g4.any (fun g => a == natBytes 4 g.val)) := rfl

theorem hostOf_own6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).own6 a = e6.any (fun e => a == natBytes 16 e.address.val) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, List.any_map, Function.comp_def]

theorem hostOf_groups6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).groups6 a =
      (a == allNodes1 || a == allNodes2 ||
        e6.any (fun e => a == solicitedOf e.address) ||
        g6.any (fun g => a == natBytes 16 g.val)) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, allNodes1, allNodes2, solicitedOf,
    List.any_map, Function.comp_def]

theorem hostOf_onLink6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).onLink6 a =
      e6.any (fun e => (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.«prefix».val) ==
        (e.address.bv &&& mask6Of e.«prefix».val)) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, mask6Of, List.any_map, Function.comp_def]

theorem hostOf_mask4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).mask4 a =
      match e4.find? (fun e => a == natBytes 4 e.address.val) with
      | some e => maskOf e.«prefix».val
      | none => BitVec.allOnes 32 := by
  unfold hostOf RfcFormIpReading.ipHostOf
  dsimp only
  induction e4 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases a == natBytes 4 x.address.val with
    | true => rfl
    | false => exact ih

theorem hostOf_mtu4_ge_576 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) :
    576 ≤ c.mtu.val ∧ c.mtu.val ≤ 65535 := by
  have h1 := hok.1; have h2 := hok.2.1
  split at h1 <;> omega

/-- The first-hop MTU of an IPv6 path is the link's (RFC 8201 5.2). -/
theorem hostOf_mtu6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) : (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := rfl

/-- A node with an IPv6 address is on a link of MTU 1280 or more. -/
theorem hostOf_mtu6_ge_1280 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) (hne : e6 ≠ []) :
    1280 ≤ c.mtu.val ∧ (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := by
  have h1 := hok.1
  simp only [hne, ↓reduceIte] at h1
  exact ⟨h1, rfl⟩

theorem hostOf_pmtuPath6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) :
    (hostOf c e4 e6 g4 g6).pmtuPath6 = RfcFormIpReading.ipPmtuPath6 := rfl

theorem hostOf_discover6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) : (hostOf c e4 e6 g4 g6).discover6 = true := rfl

/-! ## `mask4`, `mask6`, `payload_limits`, and `Host.tick` -/

theorem mask4_spec (p : U8) :
    mask4 p ⦃ r => r.bv = maskOf p.val ⦄ := by
  unfold mask4 maskOf RfcFormIpReading.ipMask4
  by_cases h0 : p = 0#u8
  · simp [h0, WP.spec_ok]
  · have hv0 : p.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [h0, hv0, ↓reduceIte]
    by_cases h32 : p >= 32#u8
    · have hv32 : 32 ≤ p.val := by scalar_tac
      simp only [h32, hv32, ↓reduceIte, WP.spec_ok]
      rfl
    · have hv32 : ¬ 32 ≤ p.val := by scalar_tac
      simp only [h32, hv32, ↓reduceIte]
      step as ⟨i, hi, _⟩
      step as ⟨r, _, hrbv⟩
      exact Eq.trans hrbv (by rw [hi]; rfl)

theorem mask6_spec (p : U8) :
    mask6 p ⦃ r => r.bv = mask6Of p.val ⦄ := by
  unfold mask6 mask6Of RfcFormIpReading.ipMask6
  by_cases h0 : p = 0#u8
  · simp [h0, WP.spec_ok]
  · have hv0 : p.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [h0, hv0, ↓reduceIte]
    by_cases h128 : p >= 128#u8
    · have hv128 : 128 ≤ p.val := by scalar_tac
      simp only [h128, hv128, ↓reduceIte, WP.spec_ok]
      rfl
    · have hv128 : ¬ 128 ≤ p.val := by scalar_tac
      simp only [h128, hv128, ↓reduceIte]
      step as ⟨i, hi, _⟩
      step as ⟨r, _, hrbv⟩
      exact Eq.trans hrbv (by rw [hi]; rfl)

/-- Universal `payload_limits` specification for any valid MTU (`576 ≤ mtu ≤ 65535`):
the link MTU less the IPv4 and the IPv6 header (RFC 8201 5.2: a path starts at
the first-hop link's MTU). -/
theorem payload_limits_spec (mtu : Usize) (hlo : 576 ≤ mtu.val) (hhi : mtu.val ≤ 65535) :
    payload_limits mtu ⦃ p => p.1.val = mtu.val - 20 ∧ p.2.val = mtu.val - 40 ⦄ := by
  unfold payload_limits v4.HEADER v6.HEADER LENGTH_MAX
    fictionet_proto_ip.ipv4.HEADER_MIN fictionet_proto_ip.ipv6.HEADER
    fictionet_interface_datagrams.length
  simp only [lift, bind_ok]
  generalize hfour : core.num.Usize.saturating_sub mtu 20#usize = four
  have hs4 : four.val = mtu.val - 20 := by
    rw [← hfour, CodecMeaning.usize_sat_sub_val]; rfl
  generalize hsix : core.num.Usize.saturating_sub mtu 40#usize = six
  have hs6 : six.val = mtu.val - 40 := by
    rw [← hsix, CodecMeaning.usize_sat_sub_val]; rfl
  step as ⟨i, hi⟩
  have hmax32 : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_eq]
    have h1 : core.num.U32.MAX.val = 4294967295 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  set c4 : Usize := if four < i then four else i
  have hc4_eq : (if four < i then ok four else ok i) = ok c4 := by
    dsimp only [c4]; split_ifs <;> rfl
  have hc4_val : c4.val = mtu.val - 20 := by
    dsimp only [c4]; split_ifs with hlt
    · exact hs4
    · have : i.val ≤ four.val := by scalar_tac
      omega
  rw [hc4_eq, bind_ok]
  have hle4 : ¬ c4 > UScalar.cast UScalarTy.Usize core.num.U32.MAX := by
    show ¬ c4.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val; omega
  have hlt6 : six < 65535#usize := by scalar_tac
  have hle6 : ¬ six > UScalar.cast UScalarTy.Usize core.num.U32.MAX := by
    show ¬ six.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val; omega
  simp only [hle4, hlt6, hle6, ↓reduceIte, bind_ok, WP.spec_ok]
  refine ⟨?_, ?_⟩
  · rw [UScalar.cast_val_eq, hc4_val]
    exact Nat.mod_eq_of_lt (by have : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)
  · rw [UScalar.cast_val_eq, hs6]
    exact Nat.mod_eq_of_lt (by have : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)
/-- A valid advertisement changes only the effective IPv6 MTU and its payload
limit. The configured MTU caps both, keeping the size within the arena. -/
theorem host_link_parameters_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (p : fictionet_interface_packets.LinkParameters)
    (minimum : 576 ≤ h.config.mtu.val) (maximum : h.config.mtu.val ≤ 65535) :
    ∃ next, Host.link_parameters mem h p = ok next ∧
      if 1280 ≤ p.link_mtu.val then
        next.link_mtu6.val = min h.config.mtu.val p.link_mtu.val ∧
        next.payload_max.2.val = next.link_mtu6.val - 40 ∧
        next = { h with payload_max := (h.payload_max.1, next.payload_max.2),
                        link_mtu6 := next.link_mtu6 }
      else next = h := by
  have receivedCast := U32.cast_Usize_val_eq p.link_mtu
  have minMtu : v6.MTU_MIN.val = 1280 := by simp [v6.MTU_MIN]
  unfold Host.link_parameters
  simp only [lift, bind_ok]
  by_cases valid : 1280 ≤ p.link_mtu.val
  · have accepted : (UScalar.cast .Usize p.link_mtu : Usize) ≥ v6.MTU_MIN := by
      change v6.MTU_MIN.val ≤ (UScalar.cast .Usize p.link_mtu : Usize).val
      simpa only [minMtu, receivedCast] using valid
    rw [ite_eq_left accepted]
    let ceiling : U32 := UScalar.cast .U32 h.config.mtu
    let link : U32 := if p.link_mtu > ceiling then ceiling else p.link_mtu
    have ceilingValue : ceiling.val = h.config.mtu.val := by
      dsimp only [ceiling]
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    have linkValue : link.val = min h.config.mtu.val p.link_mtu.val := by
      dsimp only [link]
      split
      · rename_i more
        simp only [ceilingValue]
        exact (Nat.min_eq_left (by scalar_tac)).symm
      · rename_i within
        exact (Nat.min_eq_right (by scalar_tac)).symm
    have linkMin : 576 ≤ link.val := by rw [linkValue]; omega
    have linkMax : link.val ≤ 65535 := by rw [linkValue]; omega
    have nonzero : link ≠ 0#u32 := by
      intro zero
      rw [zero] at linkMin
      scalar_tac
    change (∃ next, (do
      let cap1 ← (if p.link_mtu > ceiling then ok ceiling else ok p.link_mtu)
      let current ← Host.mtu6 mem { h with link_mtu6 := cap1 }
      let (_, payload) ← payload_limits current
      let (previous, _) := h.payload_max
      ok { h with payload_max := (previous, payload), link_mtu6 := cap1 }) = ok next ∧ _)
    have capRun : (if p.link_mtu > ceiling then ok ceiling else ok p.link_mtu) = ok link := by
      dsimp only [link]; split <;> rfl
    rw [capRun, bind_ok]
    have current : Host.mtu6 mem { h with link_mtu6 := link } = ok (UScalar.cast .Usize link) := by
      unfold Host.mtu6
      simp [nonzero]
    rw [current, bind_ok]
    obtain ⟨⟨four, six⟩, payload, _, sixValue⟩ :=
      ok_of_spec (payload_limits_spec (UScalar.cast .Usize link)
        (by rwa [U32.cast_Usize_val_eq]) (by rwa [U32.cast_Usize_val_eq]))
    rw [payload, bind_ok]
    refine ⟨{ h with payload_max := (h.payload_max.1, six), link_mtu6 := link }, ?_, ?_⟩
    · cases h.payload_max; rfl
    · exact ite_eq_left valid ▸ ⟨linkValue, by rwa [U32.cast_Usize_val_eq] at sixValue, rfl⟩
  · have ignored : ¬ (UScalar.cast .Usize p.link_mtu : Usize) ≥ v6.MTU_MIN := by
      change ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize p.link_mtu : Usize).val
      simpa only [minMtu, receivedCast] using valid
    exact ⟨h, ite_eq_right ignored, by simp only [valid, ↓reduceIte]⟩

/-- The time a call at `now` runs at (`fictionet_core::layer::call_time`):
`now`, or `u64::MAX - 1` for `u64::MAX`. -/
def ipCallNow (now : U64) : U64 :=
  if now.val < U64.max then now else 18446744073709551614#u64

theorem ip_call_time_eq (now : U64) :
    fictionet_core.layer.call_time now = ok (ipCallNow now) := by
  have hmax : core.num.U64.MAX.val = U64.max := by simp [U64.max, U64.numBits]; rfl
  unfold fictionet_core.layer.call_time ipCallNow
  by_cases hlt : now.val < U64.max
  · have h' : now < core.num.U64.MAX := by
      show now.val < core.num.U64.MAX.val
      rw [hmax]; exact hlt
    simp only [h', hlt, ↓reduceIte]
  · have h' : ¬ now < core.num.U64.MAX := by
      show ¬ now.val < core.num.U64.MAX.val
      rw [hmax]; exact hlt
    simp only [h', hlt, ↓reduceIte]
    obtain ⟨t, et, tv⟩ := ok_of_spec
      (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; simp [U64.max, U64.numBits]))
    rw [et, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [tv.1, hmax]
    simp [U64.max, U64.numBits]

theorem ipCallNow_val (now : U64) : (ipCallNow now).val = min now.val (U64.max - 1) := by
  unfold ipCallNow
  split <;> rename_i hlt
  · have : now.val ≤ U64.max - 1 := by omega
    simp [Nat.min_eq_left this]
  · have hb : now.val ≤ U64.max := by scalar_tac
    have : now.val = U64.max := by omega
    rw [this]
    simp [U64.max, U64.numBits]

theorem host_tick_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) :
    Host.tick mem h now = ok (if ipCallNow now > h.now then ipCallNow now else h.now,
      { h with now := if ipCallNow now > h.now then ipCallNow now else h.now }) := by
  unfold Host.tick
  rw [ip_call_time_eq, bind_ok]
  by_cases hgt : ipCallNow now > h.now
  · simp [hgt]
  · simp [hgt]

theorem host_tick_val {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) :
    ∃ eff h', Host.tick mem h now = ok (eff, h') ∧
      eff.val = max h.now.val (min now.val (U64.max - 1)) ∧
      h' = { h with now := eff } := by
  refine ⟨if ipCallNow now > h.now then ipCallNow now else h.now,
    { h with now := if ipCallNow now > h.now then ipCallNow now else h.now },
    host_tick_spec mem h now, ?_, rfl⟩
  rw [← ipCallNow_val]
  split_ifs with hgt
  · have : h.now.val < (ipCallNow now).val := by scalar_tac
    omega
  · have : (ipCallNow now).val ≤ h.now.val := by scalar_tac
    omega

/-! ## `Host` membership loops (`holds4`, `holds6`, `own6`, `has_group4`, `has_group6`) -/

theorem holds4_loop_spec (len : Usize) (addr : U32) (s : Slice Cidr4) (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.holds4_loop len addr s k ⦃ b =>
        b = ((s.val.take len.val).drop k.val).any (fun c => decide (c.address = addr)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.holds4_loop]
    have hge : ¬ k < len := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    have : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
  | succ n ih =>
    intro k hk
    rw [Host.holds4_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        rw [hdrop, List.any_cons, ← hc, heq]; simp
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hc, hat1]
        simp [heq]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      rw [this]; rfl

theorem holds4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (addr : U32) :
    Host.holds4 mem h addr ⦃ b =>
      b = (s4.val.take h.v4_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold Host.holds4
  rw [href]; simp only [bind_ok]
  have := holds4_loop_spec h.v4_len addr s4 hle h.v4_len.val 0#usize (by simp)
  simpa using this

theorem holds6_loop_spec (len : Usize) (addr : U128) (s : Slice Cidr6) (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.holds6_loop len addr s k ⦃ b =>
        b = ((s.val.take len.val).drop k.val).any (fun c => decide (c.address = addr)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.holds6_loop]
    have hge : ¬ k < len := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    have : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
  | succ n ih =>
    intro k hk
    rw [Host.holds6_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        rw [hdrop, List.any_cons, ← hc, heq]; simp
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hc, hat1]
        simp [heq]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      rw [this]; rfl

theorem holds6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (addr : U128) :
    Host.holds6 mem h addr ⦃ b =>
      b = (s6.val.take h.v6_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold Host.holds6
  rw [href]; simp only [bind_ok]
  have := holds6_loop_spec h.v6_len addr s6 hle h.v6_len.val 0#usize (by simp)
  simpa using this

theorem own6_loop_spec (len : Usize) (addr : U128) (s : Slice Cidr6) (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      v6.Host.own6_loop len addr s k ⦃ b =>
        b = ((s.val.take len.val).drop k.val).any (fun c => decide (c.address = addr)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v6.Host.own6_loop]
    have hge : ¬ k < len := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    have : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
  | succ n ih =>
    intro k hk
    rw [v6.Host.own6_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        rw [hdrop, List.any_cons, ← hc, heq]; simp
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hc, hat1]
        simp [heq]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      rw [this]; rfl

theorem own6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (addr : U128) :
    v6.Host.own6 mem h addr ⦃ b =>
      b = (s6.val.take h.v6_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold v6.Host.own6
  rw [href]; simp only [bind_ok]
  have := own6_loop_spec h.v6_len addr s6 hle h.v6_len.val 0#usize (by simp)
  simpa using this

theorem has_group4_loop_spec (groups : Slice U32) (len : Usize) (group : U32)
    (hle : len.val ≤ groups.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool), len.val - k.val ≤ n →
      multicast.has_group4_loop groups len group k found ⦃ b =>
        b = (found || ((groups.val.take len.val).drop k.val).any (fun g => decide (g = group))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found hk
    rw [multicast.has_group4_loop]
    have hge : ¬ k < len := by scalar_tac
    have hnil : (groups.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro k found hk
    rw [multicast.has_group4_loop]
    by_cases hcond : k < len ∧ ¬ found
    · obtain ⟨hlt, hnf⟩ := hcond
      have hff : found = false := Bool.eq_false_iff.mpr hnf
      simp only [hlt, hff, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
      have hklt : k.val < groups.length := by scalar_tac
      have hkl : k.val < (groups.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (groups.val.take len.val).drop k.val =
          groups.val[k.val] :: (groups.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec groups k hklt as ⟨g, hg⟩
      set found1 : Bool := if g = group then true else false
      have hf1_eq : (if g = group then ok true else ok false) = ok found1 := by
        dsimp only [found1]; split_ifs <;> rfl
      rw [hf1_eq, bind_ok]
      step as ⟨at1, hat1⟩
      apply WP.spec_mono (ih at1 found1 (by omega))
      intro b hb
      rw [hb, hdrop, List.any_cons, ← hg, hat1]
      dsimp only [found1]
      by_cases heq : g = group <;> simp [heq]
    · by_cases hft : found = true
      · subst hft
        simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or, WP.spec_ok]
      · have hff : found = false := Bool.eq_false_iff.mpr hft
        have hge : ¬ k < len := fun h => hcond ⟨h, hft⟩
        have hnil : (groups.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hge, hff, hnil, WP.spec_ok]

theorem host_has_group4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (group : U32) {s : Slice U32}
    (hs : mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref h.groups4 = ok s)
    (hle : h.groups4_len.val ≤ s.length) :
    Host.has_group4 mem h group ⦃ b =>
      b = (s.val.take h.groups4_len.val).any (fun g => decide (g = group)) ⦄ := by
  unfold Host.has_group4 multicast.has_group4
  rw [hs, bind_ok]
  have := has_group4_loop_spec s h.groups4_len group hle
    h.groups4_len.val 0#usize false (by simp)
  simpa using this

theorem has_group6_loop_spec (groups : Slice U128) (len : Usize) (group : U128)
    (hle : len.val ≤ groups.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool), len.val - k.val ≤ n →
      multicast.has_group6_loop groups len group k found ⦃ b =>
        b = (found || ((groups.val.take len.val).drop k.val).any (fun g => decide (g = group))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k found hk
    rw [multicast.has_group6_loop]
    have hge : ¬ k < len := by scalar_tac
    have hnil : (groups.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro k found hk
    rw [multicast.has_group6_loop]
    by_cases hcond : k < len ∧ ¬ found
    · obtain ⟨hlt, hnf⟩ := hcond
      have hff : found = false := Bool.eq_false_iff.mpr hnf
      simp only [hlt, hff, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
      have hklt : k.val < groups.length := by scalar_tac
      have hkl : k.val < (groups.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (groups.val.take len.val).drop k.val =
          groups.val[k.val] :: (groups.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec groups k hklt as ⟨g, hg⟩
      set found1 : Bool := if g = group then true else false
      have hf1_eq : (if g = group then ok true else ok false) = ok found1 := by
        dsimp only [found1]; split_ifs <;> rfl
      rw [hf1_eq, bind_ok]
      step as ⟨at1, hat1⟩
      apply WP.spec_mono (ih at1 found1 (by omega))
      intro b hb
      rw [hb, hdrop, List.any_cons, ← hg, hat1]
      dsimp only [found1]
      by_cases heq : g = group <;> simp [heq]
    · by_cases hft : found = true
      · subst hft
        simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or, WP.spec_ok]
      · have hff : found = false := Bool.eq_false_iff.mpr hft
        have hge : ¬ k < len := fun h => hcond ⟨h, hft⟩
        have hnil : (groups.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hge, hff, hnil, WP.spec_ok]

theorem host_has_group6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (group : U128) {s : Slice U128}
    (hs : mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref h.groups6 = ok s)
    (hle : h.groups6_len.val ≤ s.length) :
    Host.has_group6 mem h group ⦃ b =>
      b = (s.val.take h.groups6_len.val).any (fun g => decide (g = group)) ⦄ := by
  unfold Host.has_group6 multicast.has_group6
  rw [hs, bind_ok]
  have := has_group6_loop_spec s h.groups6_len group hle
    h.groups6_len.val 0#usize false (by simp)
  simpa using this

/-! ## Exact `Host.is_direct4` and `Host.next_hop4_for_at` against `rfc/ip`'s `direct4` & `FirstHop` -/

/-- Pure specification of `is_direct4_loop` on remaining prefix entries `l`. -/
def isDirect4Loop (src dst : U32) (matchedSrc : Bool) : List Cidr4 → Bool
  | [] => false
  | e :: rest =>
    let bcastHit := decide (e.«prefix».val < 31) && decide (directed e = dst.bv)
    if bcastHit then true
    else if matchedSrc then isDirect4Loop src dst true rest
    else if e.address = src then
      if (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val)
      then true
      else isDirect4Loop src dst true rest
    else isDirect4Loop src dst false rest

theorem isDirect4Loop_eq (src dst : U32) :
    ∀ (l : List Cidr4) (matched : Bool),
      isDirect4Loop src dst matched l =
        (l.any (fun e => decide (e.«prefix».val < 31) && decide (directed e = dst.bv)) ||
          (!matched &&
            match l.find? (fun e => decide (e.address = src)) with
            | some e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val))
            | none => false)) := by
  intro l
  induction l with
  | nil => intro m; simp [isDirect4Loop]
  | cons e rest ih =>
    intro matched
    unfold isDirect4Loop
    simp only [List.any_cons, List.find?_cons]
    by_cases hbc : decide (e.«prefix».val < 31) && decide (directed e = dst.bv)
    · simp [hbc]
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases matched with
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.or_false]
        simpa using ih true
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        by_cases hsrc : e.address = src
        · simp only [hsrc, ↓reduceIte, decide_true]
          by_cases hsame : (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val)
          · rw [hsrc] at hsame; simp [hsame]
          · rw [hsrc] at hsame
            simp only [hsame, ↓reduceIte, decide_false, Bool.or_false]
            simpa using ih true
        · simp only [hsrc, ↓reduceIte, decide_false]
          simpa using ih false

theorem is_direct4_loop_spec (len : Usize) (src dst : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (matched direct : Bool), len.val - k.val ≤ n →
      Host.is_direct4_loop len src dst s k matched direct ⦃ b =>
        b = (direct || isDirect4Loop src dst matched ((s.val.take len.val).drop k.val)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k matched direct hk
    rw [Host.is_direct4_loop]
    have hge : ¬ k < len := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, isDirect4Loop, WP.spec_ok]
  | succ n ih =>
    intro k matched direct hk
    rw [Host.is_direct4_loop]
    by_cases hcond : k < len ∧ ¬ direct
    · obtain ⟨hlt, hnd⟩ := hcond
      have hdf : direct = false := Bool.eq_false_iff.mpr hnd
      simp only [hlt, hdf, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨cidr, hcidr⟩
      step with mask4_spec cidr.«prefix» as ⟨mask, hmask⟩
      have hbc_iff : cidr.«prefix» < 31#u8 ↔ cidr.«prefix».val < 31 := by
        constructor <;> intro h <;> scalar_tac
      have hdir_bv : ((cidr.address &&& mask) ||| ~~~mask).bv = directed cidr := by
        unfold directed RfcFormIpReading.ipDirected
        unfold maskOf at hmask
        rw [← hmask]; rfl
      have hdir_eq : (((cidr.address &&& mask) ||| ~~~mask) = dst) ↔ directed cidr = dst.bv := by
        rw [← hdir_bv]
        exact ⟨fun h => congrArg UScalar.bv h,
          fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      set direct1 : Bool := decide (cidr.«prefix».val < 31) && decide (directed cidr = dst.bv)
      have hd1_step :
          (if cidr.«prefix» < 31#u8 then do
             let i1 ← lift (cidr.address &&& mask)
             let i2 ← lift (~~~ mask)
             let bcast ← lift (i1 ||| i2)
             if bcast = dst then ok true else ok false
           else ok false) = ok direct1 := by
        dsimp only [direct1]
        by_cases hp : cidr.«prefix» < 31#u8
        · have hpv : cidr.«prefix».val < 31 := hbc_iff.mp hp
          simp only [hp, hpv, decide_true, Bool.true_and, ↓reduceIte, lift, bind_ok]
          by_cases he : ((cidr.address &&& mask) ||| ~~~mask) = dst
          · simp [he, hdir_eq.mp he]
          · have hne : directed cidr ≠ dst.bv := fun h => he (hdir_eq.mpr h)
            simp [he, hne]
        · have hpv : ¬ cidr.«prefix».val < 31 := fun h => hp (hbc_iff.mpr h)
          simp [hp, hpv]
      rw [hd1_step, bind_ok]
      have hsame_iff : ((cidr.address &&& mask) = (dst &&& mask)) ↔
          (cidr.address.bv &&& maskOf cidr.«prefix».val) = (dst.bv &&& maskOf cidr.«prefix».val) := by
        have h1 : (cidr.address &&& mask).bv = cidr.address.bv &&& maskOf cidr.«prefix».val := by
          rw [← hmask]; rfl
        have h2 : (dst &&& mask).bv = dst.bv &&& maskOf cidr.«prefix».val := by
          rw [← hmask]; rfl
        rw [← h1, ← h2]
        exact ⟨fun h => congrArg UScalar.bv h,
          fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      set pair : Bool × Bool :=
        if direct1 then (matched, true)
        else if matched then (true, false)
        else if cidr.address = src then
          (true, decide ((cidr.address.bv &&& maskOf cidr.«prefix».val) = (dst.bv &&& maskOf cidr.«prefix».val)))
        else (false, false)
      have hpair_step :
          (if direct1 = true then ok (matched, direct1)
           else if matched = true then ok (matched, direct1)
           else if cidr.address = src then do
             let i1 ← lift (cidr.address &&& mask)
             let i2 ← lift (dst &&& mask)
             let b ← if i1 = i2 then ok true else ok direct1
             ok (true, b)
           else ok (matched, direct1)) = ok pair := by
        dsimp only [pair]
        cases hd1 : direct1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hm : matched
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hs : cidr.address = src
            · simp only [hs, ↓reduceIte, lift, bind_ok]
              by_cases hsm : (cidr.address &&& mask) = (dst &&& mask)
              · have hsm' := hsame_iff.mp hsm
                rw [hs] at hsm hsm'
                simp only [hsm, hsm', ↓reduceIte, decide_true, bind_ok]
              · have hnsm : ¬ (cidr.address.bv &&& maskOf cidr.«prefix».val) =
                    (dst.bv &&& maskOf cidr.«prefix».val) := fun h => hsm (hsame_iff.mpr h)
                rw [hs] at hsm hnsm
                simp only [hsm, hnsm, ↓reduceIte, decide_false, bind_ok]
            · simp [hs]
          · simp
        · simp
      rw [hpair_step, bind_ok]
      change (do let at1 ← k + 1#usize; Host.is_direct4_loop len src dst s at1 pair.1 pair.2) ⦃ _ ⦄
      step as ⟨at1, hat1⟩
      apply WP.spec_mono (ih at1 pair.1 pair.2 (by omega))
      intro b hb
      rw [hb, hdrop, isDirect4Loop, ← hcidr, hat1]
      dsimp only [pair, direct1]
      cases matched <;>
        by_cases hp : cidr.«prefix».val < 31 <;>
        by_cases hdd : directed cidr = dst.bv <;>
        by_cases hs : cidr.address = src <;>
        first
          | (subst hs; simp [hp, hdd])
          | simp [hp, hdd, hs]
    · by_cases hdt : direct = true
      · subst hdt
        simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or, WP.spec_ok]
      · have hdf : direct = false := Bool.eq_false_iff.mpr hdt
        have hge : ¬ k < len := fun h => hcond ⟨h, hdt⟩
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hge, hdf, hnil, isDirect4Loop, WP.spec_ok]

theorem linkLocal4_natBytes (x : U32) :
    linkLocal4 (natBytes 4 x.val) = decide (x.val / 2 ^ 16 = 0xa9fe) := by
  have hlt := u32_lt x
  have hb0 : byteAt (natBytes 4 x.val) 0 = x.val / 2 ^ 24 := byte0_natBytes4 x.val hlt
  have hb1 : byteAt (natBytes 4 x.val) 1 = (x.val / 2 ^ 16) % 256 := by
    unfold byteAt natBytes
    simp only [List.getElem?_map, List.getElem?_range (show 1 < 4 by omega), Option.map_some,
      Option.getD_some]
    have : 4 - 1 - 1 = 2 := rfl
    rw [this]; norm_num
  unfold linkLocal4
  rw [hb0, hb1, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem is_direct4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (src dst : U32) :
    Host.is_direct4 mem h src dst ⦃ b =>
      b = direct4 (hostOf h.config (s4.val.take h.v4_len.val) e6 g4 g6)
            (natBytes 4 src.val) (natBytes 4 dst.val) ⦄ := by
  set e4 := s4.val.take h.v4_len.val
  set cfg := hostOf h.config e4 e6 g4 g6
  have hls : linkLocal4 (natBytes 4 src.val) = decide (src.val / 2 ^ 16 = 0xa9fe) :=
    linkLocal4_natBytes src
  have hld : linkLocal4 (natBytes 4 dst.val) = decide (dst.val / 2 ^ 16 = 0xa9fe) :=
    linkLocal4_natBytes dst
  have hlim : limited4 (natBytes 4 dst.val) = decide (dst = core.num.U32.MAX) := by
    have e : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
    rw [limited4, e, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h1; exact UScalar.eq_of_val_eq (by rw [natBytes4_inj _ _ (u32_lt _) (by norm_num) h1]; rfl)
    · intro h1; rw [h1]; rfl
  have hz4 : zero4 (natBytes 4 dst.val) = decide (dst = 0#u32) := by
    have e : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
    rw [zero4, e, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h1; exact UScalar.eq_of_val_eq (by rw [natBytes4_inj _ _ (u32_lt _) (by norm_num) h1]; rfl)
    · intro h1; rw [h1]; rfl
  have hmc4 : multicast4 (natBytes 4 dst.val) = decide (dst.val / 2 ^ 28 = 14) := by
    rw [multicast4, byte0_natBytes4 _ (u32_lt _), Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]; omega
  have hbc4 : cfg.broadcast4 (natBytes 4 dst.val) =
      e4.any (fun e => decide (e.«prefix».val < 31) && decide (directed e = dst.bv)) := by
    rw [hostOf_broadcast4]
    apply List.any_congr rfl
    intro e
    congr 1
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h1
      have hv := natBytes4_inj _ _ (u32_lt dst) (BitVec.isLt (directed e)) h1
      exact BitVec.eq_of_toNat_eq hv.symm
    · intro h1; rw [h1]; rfl
  have hbe32 : ∀ x : U32, be32 (natBytes 4 x.val) 0 = x.val := by
    intro x
    unfold be32
    rw [beNat_natBytes]
    have := u32_lt x
    exact Nat.mod_eq_of_lt (by omega)
  have hland : ∀ (x : U32) (m : BitVec 32), x.val.land m.toNat = (x.bv &&& m).toNat := by
    intro x m; rw [BitVec.toNat_and]; rfl
  have hsameNet : (cfg.local4 (natBytes 4 src.val) && sameNet4 cfg (natBytes 4 src.val) (natBytes 4 dst.val)) =
      match e4.find? (fun e => decide (e.address = src)) with
      | some e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val))
      | none => false := by
    have hfind : e4.find? (fun e => natBytes 4 src.val == natBytes 4 e.address.val) =
        e4.find? (fun e => decide (e.address = src)) := by
      congr 1; funext e
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h1; exact (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1)).symm
      · intro h1; rw [h1]
    unfold sameNet4
    rw [hostOf_local4, hostOf_mask4, hfind, hbe32, hbe32]
    cases hf : e4.find? (fun e => decide (e.address = src)) with
    | none =>
      have hna : e4.any (fun e => natBytes 4 src.val == natBytes 4 e.address.val) = false := by
        rw [List.any_eq_false]
        intro e he
        rw [List.find?_eq_none] at hf
        have hne := hf e he
        simp only [decide_eq_true_eq] at hne
        simp only [beq_iff_eq]
        intro h1; exact hne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1)).symm
      simp [hna]
    | some e =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [decide_eq_true_eq] at hpred
      have ha : e4.any (fun x => natBytes 4 src.val == natBytes 4 x.address.val) = true := by
        rw [List.any_eq_true]; exact ⟨e, hmem, by rw [hpred]; exact beq_self_eq_true _⟩
      rw [ha, Bool.true_and, hland, hland, ← hpred, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h1 => BitVec.eq_of_toNat_eq h1.symm, fun h1 => congrArg BitVec.toNat h1.symm⟩
  have hdirect_eq : direct4 cfg (natBytes 4 src.val) (natBytes 4 dst.val) =
      (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
       decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14) ||
       isDirect4Loop src dst false e4) := by
    unfold direct4 connected4 broadcastTo4
    rw [hls, hld, hlim, hz4, hmc4, hbc4, hsameNet, isDirect4Loop_eq]
    simp only [Bool.not_false, Bool.true_and]
    cases decide (src.val / 2 ^ 16 = 0xa9fe) <;>
    cases decide (dst.val / 2 ^ 16 = 0xa9fe) <;>
    cases decide (dst = core.num.U32.MAX) <;>
    cases decide (dst = 0#u32) <;>
    cases decide (dst.val / 2 ^ 28 = 14) <;>
    cases e4.any (fun e => decide (e.«prefix».val < 31) && decide (directed e = dst.bv)) <;>
    simp only [Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true]
  rw [hdirect_eq]
  unfold Host.is_direct4
  step as ⟨shs, hshs⟩
  step as ⟨shd, hshd⟩
  step as ⟨shm, hshm⟩
  have hshs_eq : (shs = 43518#u32) ↔ src.val / 2 ^ 16 = 0xa9fe := by
    have : shs.val = src.val / 2 ^ 16 := by rw [hshs, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h1; rw [← this, h1]; rfl
    · intro h1; exact UScalar.eq_of_val_eq (by rw [this, h1]; rfl)
  have hshd_eq : (shd = 43518#u32) ↔ dst.val / 2 ^ 16 = 0xa9fe := by
    have : shd.val = dst.val / 2 ^ 16 := by rw [hshd, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h1; rw [← this, h1]; rfl
    · intro h1; exact UScalar.eq_of_val_eq (by rw [this, h1]; rfl)
  have hshm_eq : (shm = 14#u32) ↔ dst.val / 2 ^ 28 = 14 := by
    have : shm.val = dst.val / 2 ^ 28 := by rw [hshm, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h1; rw [← this, h1]; rfl
    · intro h1; exact UScalar.eq_of_val_eq (by rw [this, h1]; rfl)
  have hcond_eq :
      ((((decide (shs = 43518#u32) || decide (shd = 43518#u32)) ||
         decide (dst = core.num.U32.MAX)) || decide (dst = 0#u32)) || decide (shm = 14#u32)) =
      (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
       decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14)) := by
    simp [hshs_eq, hshd_eq, hshm_eq]
  by_cases hfast : ((((decide (shs = 43518#u32) || decide (shd = 43518#u32)) ||
      decide (dst = core.num.U32.MAX)) || decide (dst = 0#u32)) || decide (shm = 14#u32)) = true
  · have hfast_rhs : (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
        decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14)) = true :=
      hcond_eq ▸ hfast
    simp only [hfast, ↓reduceIte, hfast_rhs, Bool.true_or, WP.spec_ok]
  · have hfast_f : ((((decide (shs = 43518#u32) || decide (shd = 43518#u32)) ||
        decide (dst = core.num.U32.MAX)) || decide (dst = 0#u32)) || decide (shm = 14#u32)) = false :=
      Bool.eq_false_iff.mpr hfast
    have hfast_rhs : (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
        decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14)) = false :=
      hcond_eq ▸ hfast_f
    simp only [hfast, hfast_rhs, Bool.false_or, href, bind_ok]
    have hloop := is_direct4_loop_spec h.v4_len src dst s4 hle h.v4_len.val 0#usize false false (by simp)
    simpa [e4] using hloop

/-! ## 1-entry Redirect cache, `PathsInv`, and unconditional `FirstHop` -/

/-- The 1-entry IPv4 Redirect cache extracted from `Host`. -/
def redirOf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Option (U32 × U32 × U8 × U32) :=
  if h.redirect4_set then some (h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_gw)
  else none

/-- Routing state invariant: no failed gateways, PMTU records only for IPv6 paths within the link MTU (`PmtuShape`), every cached
route entry names either the active 1-entry IPv4 Redirect cache or the host's
configured nonzero default gateway, and when a Redirect entry is active it is
present as the first matching route in `st.routes`. -/
def PathsInv (c : Config) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) : Prop :=
  st.failed = [] ∧ IpLayerPmtu.PmtuShape c.mtu.val st.paths ∧
  (∀ e ∈ st.routes,
    (e.key.ipv6 = true → c.gateway6 ≠ 0#u128 ∧ e.gateway = natBytes 16 c.gateway6.val) ∧
    (e.key.ipv6 = false →
      (∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
        e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
        e.gateway = natBytes 4 rg.val) ∨
      (c.gateway4 ≠ 0#u32 ∧ e.gateway = natBytes 4 c.gateway4.val))) ∧
  (∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
    c.gateway4 ≠ 0#u32 ∧
    st.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩)

theorem pathsInv_initial (c : Config) (st : HostPaths) (h : st.Initial) :
    PathsInv c none st := by
  obtain ⟨hr, hf, _, hp⟩ := h
  exact ⟨hf, by rw [hp]; exact IpLayerPmtu.shape_nil _, fun e he => by simp [hr] at he, fun _ _ _ _ hc => by cases hc⟩


/-- Reset the IPv6 route entries after changing its default gateway.
IPv4 lookups, including the current Redirect, and learned PMTU are retained. -/
theorem pathsInv_reconfigure6 (c : Config) (gateway : U128)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (valid : PathsInv c redir st) :
    PathsInv { c with gateway6 := gateway } redir
      { st with routes := st.routes.filter (fun e => !e.key.ipv6) } := by
  obtain ⟨failed, pmtu, routes, redirect⟩ := valid
  refine ⟨failed, pmtu, ?_, ?_⟩
  · intro entry member
    obtain ⟨original, kept⟩ := List.mem_filter.mp member
    have ipv4 : entry.key.ipv6 = false := by simpa using kept
    refine ⟨fun family => ?_, fun family => (routes entry original).2 family⟩
    rw [ipv4] at family
    cases family
  · intro source destination tos hop option
    obtain ⟨gateway4, lookup⟩ := redirect source destination tos hop option
    refine ⟨gateway4, ?_⟩
    let key : PathKey := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
    have retained (rows : List RouteEntry) :
        (rows.filter (fun e => !e.key.ipv6)).find? (fun e => decide (e.key = key)) =
          rows.find? (fun e => decide (e.key = key)) := by
      induction rows with
      | nil => rfl
      | cons row rest ih =>
        by_cases same : row.key = key
        · simp [same, key]
        · cases family : row.key.ipv6 <;> simp [same, family, ih]
    change (st.routes.filter fun e => !e.key.ipv6).find? (fun e => decide (e.key = key)) = _
    rw [retained]
    exact lookup

#print axioms pathsInv_reconfigure6

/-- Pure model of `Host.next_hop4_for_at` (with `routes4_len = 0`). -/
def hop4For (c : Config) (e4 : List Cidr4) (redir : Option (U32 × U32 × U8 × U32))
    (src dst : U32) (tos : U8) : Option U32 :=
  if direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
  else
    match redir with
    | some (rs, rd, rt, rg) =>
      if rs = src ∧ rd = dst ∧ rt = tos then some rg
      else if c.gateway4 = 0#u32 then none else some c.gateway4
    | none => if c.gateway4 = 0#u32 then none else some c.gateway4

theorem direct4_indep (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (src dst : List UInt8) :
    direct4 (hostOf c e4 e6 g4 g6) src dst = direct4 (hostOf c e4 [] [] []) src dst := by
  unfold direct4 connected4 sameNet4 broadcastTo4
  simp only [hostOf_local4, hostOf_broadcast4, hostOf_mask4]

theorem next_hop4_for_at_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (src dst : U32) (tos : U8) (now : U64) :
    Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
      r = hop4For h.config (s4.val.take h.v4_len.val) (redirOf h) src dst tos ⦄ := by
  unfold Host.next_hop4_for_at hop4For redirOf
  step with is_direct4_spec mem h [] [] [] s4 href hle src dst as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | true => simp [WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : ¬ (h.routes4_len > 0#usize) := by rw [hr4]; scalar_tac
    cases hset : h.redirect4_set with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hr0]
      by_cases hg : h.config.gateway4 = 0#u32 <;> simp [hg, WP.spec_ok]
    | true =>
      simp only [Bool.true_and, ↓reduceIte, hr0]
      by_cases hmatch : h.redirect4_src = src ∧ h.redirect4_dst = dst ∧ h.redirect4_tos = tos
      · obtain ⟨h1, h2, h3⟩ := hmatch
        simp [h1, h2, h3, WP.spec_ok]
      · by_cases hg : h.config.gateway4 = 0#u32 <;> simp [hmatch, hg, WP.spec_ok]

theorem next_hop4_for_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (src dst : U32) (tos : U8) :
    Host.next_hop4_for mem h src dst tos ⦃ r =>
      r = (hop4For h.config (s4.val.take h.v4_len.val) (redirOf h) src dst tos).map
        (fun y => .V4 (core.num.U32.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop4_for
  step with next_hop4_for_at_spec mem h s4 href hle hr4 src dst tos h.now as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [WP.spec_ok]
  | some hop => simp only [(addrOf_v4 hop).1, bind_ok, WP.spec_ok, Option.map_some]

/-- **Unconditional IPv4 `FirstHop` + `CacheAfterSend`** for ALL `src`, `dst`, `tos`
and any `PathsInv` state (including active 1-entry Redirect cache)! -/
theorem firstHop4_of_hop4For (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src dst : U32) (tos : U8) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    match hop4For c e4 redir src dst tos with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
          PathsInv c redir st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  intro k
  unfold hop4For
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false g := by
    intro g hr; unfold Replaceable at hr; rw [hf] at hr; exact List.not_mem_nil hr.2.1
  by_cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true
  · have hdt : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = true :=
      hd_eq.trans hdir
    simp only [hdir, ↓reduceIte]
    exact ⟨FirstHop.onLink hdt, st,
      ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun h => by rw [hdt] at h; exact Bool.noConfusion h⟩,
      ⟨hf, hpa, hrt, hred⟩⟩
  · have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      hd_eq.trans hdf_b
    simp only [hdf_b, Bool.false_eq_true, ↓reduceIte]
    -- Helper for the non-redirect (default gateway) case
    have hdefault :
        (∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) →
        match (if c.gateway4 = 0#u32 then none else some c.gateway4) with
        | some y =>
          FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
            ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
              PathsInv c redir st'
        | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
      intro hno_red
      have hkey_ne_red : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
          k ≠ ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := by
        intro rs rd rt rg hr heq
        apply hno_red rs rd rt rg hr
        have h1 := congrArg PathKey.source heq
        have h2 := congrArg PathKey.destination heq
        have h3 := congrArg PathKey.tos heq
        dsimp only [k] at h1 h2 h3
        refine ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1.symm),
          UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2.symm),
          UScalar.eq_of_val_eq h3.symm⟩
      by_cases hg : c.gateway4 = 0#u32
      · simp only [hg, ↓reduceIte]
        rintro ⟨hop, hfh⟩
        cases hfh with
        | onLink h => rw [hdf] at h; exact Bool.noConfusion h
        | cached e _ found _ =>
          have hmem := List.mem_of_find?_eq_some found
          have hpred := List.find?_some found
          simp only [decide_eq_true_eq] at hpred
          rcases (hrt e hmem).2 (by rw [hpred]) with ⟨rs, rd, rt, rg, hr, hek, _⟩ | ⟨hne, _⟩
          · exact hkey_ne_red rs rd rt rg hr (hpred.symm.trans hek)
          · exact hne hg
        | byDefault g _ _ listed _ =>
          simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
      · simp only [hg, ↓reduceIte]
        have hfh : FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 c.gateway4.val) := by
          cases hlook : st.route k with
          | some e =>
            have hmem := List.mem_of_find?_eq_some hlook
            have hpred := List.find?_some hlook
            simp only [decide_eq_true_eq] at hpred
            rcases (hrt e hmem).2 (by rw [hpred]) with ⟨rs, rd, rt, rg, hr, hek, _⟩ | ⟨_, hegw⟩
            · exact absurd (hpred.symm.trans hek) (hkey_ne_red rs rd rt rg hr)
            · rw [← hegw]; exact FirstHop.cached e hdf hlook (hrep _)
          | none =>
            refine FirstHop.byDefault (natBytes 4 c.gateway4.val) hdf
              (fun e he => by simp [hlook] at he) ?_ (hrep _)
            simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg, k]
        let st' : HostPaths := { st with routes := ⟨k, natBytes 4 c.gateway4.val⟩ :: st.routes }
        refine ⟨hfh, st', ⟨rfl, rfl, rfl, fun e he => ?_, fun _ => ?_⟩, ⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩⟩
        · simp only [st', List.mem_cons] at he
          rcases he with rfl | hm
          · exact Or.inr rfl
          · exact Or.inl hm
        · simp [st', HostPaths.route, k]
        · simp only [st', List.mem_cons] at he
          rcases he with rfl | hm
          · exact ⟨fun h => by simp [k] at h, fun _ => Or.inr ⟨hg, rfl⟩⟩
          · exact hrt e hm
        · obtain ⟨hgw4, hst_r⟩ := hred rs rd rt rg hr
          have hne := hkey_ne_red rs rd rt rg hr
          refine ⟨hgw4, ?_⟩
          unfold HostPaths.route at hst_r ⊢
          simp only [st', List.find?_cons]
          simp [hne, hst_r]
    cases redir with
    | none => exact hdefault (fun _ _ _ _ h => by cases h)
    | some q =>
      rcases q with ⟨rs, rd, rt, rg⟩
      by_cases hmatch : rs = src ∧ rd = dst ∧ rt = tos
      · obtain ⟨rfl, rfl, rfl⟩ := hmatch
        simp only [and_self, ↓reduceIte]
        obtain ⟨_, hst_r⟩ := hred rs rd rt rg rfl
        have hfh : FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 rg.val) :=
          FirstHop.cached ⟨k, natBytes 4 rg.val⟩ hdf hst_r (hrep _)
        exact ⟨hfh, st, ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun _ => hst_r⟩,
          ⟨hf, hpa, hrt, hred⟩⟩
      · simp only [hmatch, ↓reduceIte]
        exact hdefault (fun rs' rd' rt' rg' h => by cases h; exact hmatch)

/-- If `hop4For` returns `none` for any TOS under `PathsInv`, then `c.gateway4 = 0` and
`redir = none`, so NO `FirstHop` exists for `(src, dst)` at ANY `tos : Nat`! -/
theorem no_firstHop4_any_tos (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (st : HostPaths) (hp : PathsInv c redir st) (src dst : U32) (tos0 : U8)
    (hnone : hop4For c e4 redir src dst tos0 = none) (tos : Nat) :
    ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩ hop := by
  obtain ⟨hf, _, hrt, hred⟩ := hp
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
    cases h : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | false => rfl
    | true => unfold hop4For at hnone; simp [h] at hnone
  have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
    hd_eq.trans hdf_b
  have hgw0 : c.gateway4 = 0#u32 := by
    unfold hop4For at hnone; rw [hdf_b] at hnone
    cases redir with
    | none => by_contra hg; simp [hg] at hnone
    | some q =>
      rcases q with ⟨rs, rd, rt, rg⟩
      exact absurd (hred rs rd rt rg rfl).1 (by
        by_contra hne; simp only [Bool.false_eq_true, ↓reduceIte] at hnone
        split at hnone
        · cases hnone
        · cases hnone)
  have hred_none : redir = none := by
    cases h : redir with
    | none => rfl
    | some q => rcases q with ⟨rs, rd, rt, rg⟩; exact absurd hgw0 (hred rs rd rt rg h).1
  rintro ⟨hop, hfh⟩
  cases hfh with
  | onLink h => rw [hdf] at h; exact Bool.noConfusion h
  | cached e _ found _ =>
    have hmem := List.mem_of_find?_eq_some found
    have hpred := List.find?_some found
    simp only [decide_eq_true_eq] at hpred
    rcases (hrt e hmem).2 (by rw [hpred]) with ⟨rs, rd, rt, rg, hr, _, _⟩ | ⟨hne, _⟩
    · rw [hred_none] at hr; cases hr
    · exact hne hgw0
  | byDefault g _ _ listed _ =>
    simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw0] at listed

/-! ## `next_hop6`, `direct6`, and `firstHop6_of_hop6` -/

/-- Pure model of `Host.next_hop6`. -/
def hop6Of (gw : U128) (e6 : List Cidr6) (dst : U128) : Option U128 :=
  if dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun c => (c.address.bv &&& mask6Of c.«prefix».val) == (dst.bv &&& mask6Of c.«prefix».val))
  then some dst
  else if gw = 0#u128 then none else some gw

theorem next_hop6_at_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (len : Usize) (r6 : R6) (dst : U128) (now : U64) (s : Slice Cidr6)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.next_hop6_at_loop mem c len 0#usize r6 dst now s k ⦃ r =>
        r = (if ((s.val.take len.val).drop k.val).any
            (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
              (dst.bv &&& mask6Of cidr.«prefix».val))
          then some dst
          else if c.gateway6 = 0#u128 then none else some c.gateway6).map
            (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.next_hop6_at_loop]
    have hge : ¬ k < len := by scalar_tac
    have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp only [hge, hr0, ↓reduceIte, hnil, List.any_nil, Bool.false_eq_true]
    by_cases hg : c.gateway6 = 0#u128
    · simp [hg, WP.spec_ok]
    · simp only [hg, ↓reduceIte, (addrOf_v6 c.gateway6).1, bind_ok, WP.spec_ok, Option.map_some]
  | succ n ih =>
    intro k hk
    rw [Host.next_hop6_at_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨cidr, hcidr⟩
      step with mask6_spec cidr.«prefix» as ⟨mask, hmask⟩
      simp only [lift, bind_ok]
      have hbv1 : (cidr.address &&& mask).bv = cidr.address.bv &&& mask6Of cidr.«prefix».val := by
        rw [← hmask]; rfl
      have hbv2 : (dst &&& mask).bv = dst.bv &&& mask6Of cidr.«prefix».val := by
        rw [← hmask]; rfl
      have heq_iff : (cidr.address &&& mask) = (dst &&& mask) ↔
          (cidr.address.bv &&& mask6Of cidr.«prefix».val) = (dst.bv &&& mask6Of cidr.«prefix».val) := by
        rw [← hbv1, ← hbv2]
        exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      rw [hdrop, List.any_cons, ← hcidr]
      by_cases hm : (cidr.address &&& mask) = (dst &&& mask)
      · have hm' := heq_iff.mp hm
        simp only [hm, hm', beq_self_eq_true, Bool.true_or, ↓reduceIte,
          (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
      · have hm' : ((cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
            (dst.bv &&& mask6Of cidr.«prefix».val)) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => hm (heq_iff.mpr e)
        simp only [hm, hm', Bool.false_or, ↓reduceIte]
        step as ⟨at1, hat1⟩
        simpa [hat1] using ih at1 (by omega)
    · have hnil : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
      simp only [hlt, hr0, ↓reduceIte, hnil, List.any_nil, Bool.false_eq_true]
      by_cases hg : c.gateway6 = 0#u128
      · simp [hg, WP.spec_ok]
      · simp only [hg, ↓reduceIte, (addrOf_v6 c.gateway6).1, bind_ok, WP.spec_ok, Option.map_some]

theorem next_hop6_at_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) (now : U64) :
    Host.next_hop6_at mem h dst now ⦃ r =>
      r = (hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop6_at hop6Of
  step as ⟨sh1, hsh1⟩
  have h1v : sh1.val = dst.val / 2 ^ 120 := by rw [hsh1, Nat.shiftRight_eq_div_pow]
  by_cases hm : sh1 = 255#u128
  · have hm' : dst.val / 2 ^ 120 = 255 := by rw [← h1v, hm]; rfl
    simp only [hm, hm', true_or, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
  · have hm' : dst.val / 2 ^ 120 ≠ 255 := fun e =>
      hm (UScalar.eq_of_val_eq (by rw [h1v, e]; rfl))
    simp only [hm, hm', false_or, ↓reduceIte]
    step as ⟨sh2, hsh2⟩
    have h2v : sh2.val = dst.val / 2 ^ 118 := by rw [hsh2, Nat.shiftRight_eq_div_pow]
    by_cases hll : sh2 = 1018#u128
    · have hll' : dst.val / 2 ^ 118 = 1018 := by rw [← h2v, hll]; rfl
      simp only [hll, hll', true_or, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok,
        Option.map_some]
    · have hll' : dst.val / 2 ^ 118 ≠ 1018 := fun e =>
        hll (UScalar.eq_of_val_eq (by rw [h2v, e]; rfl))
      simp only [hll, hll', false_or, ↓reduceIte, href, bind_ok, hr6]
      have := next_hop6_at_loop_spec mem h.config h.v6_len h.routes6 dst now s6 hle h.v6_len.val 0#usize (by simp)
      simpa using this

theorem next_hop6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) :
    Host.next_hop6 mem h dst ⦃ r =>
      r = (hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ :=
  next_hop6_at_spec mem h s6 href hle hr6 dst h.now

theorem next_hop6_v6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (src dst : U128) :
    Host.next_hop6_v6 mem h src dst ⦃ r =>
      r = if (s6.val.take h.v6_len.val).any (fun c => decide (c.address = src))
          then hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst
          else none ⦄ := by
  unfold Host.next_hop6_v6
  step with holds6_spec mem h s6 href hle src as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  | true =>
    simp only [↓reduceIte]
    step with next_hop6_spec mem h s6 href hle hr6 dst as ⟨o, ho⟩
    cases h6 : hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst with
    | none =>
      rw [h6, Option.map_none] at ho
      subst ho; simp only [WP.spec_ok]
    | some y =>
      rw [h6, Option.map_some] at ho
      subst ho
      simp only [lift, bind_ok, WP.spec_ok, Option.some.injEq]
      apply UScalar.eq_of_val_eq
      rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
      have hlt : y.val < 256 ^ 16 := by have := u128_lt y; norm_num at *; omega
      exact Nat.mod_eq_of_lt hlt

theorem direct6_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (dst : U128) :
    direct6 (hostOf c e4 e6 g4 g6) (natBytes 16 dst.val) = true ↔
      (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
        e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
          (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := by
  have hlt := u128_lt dst
  have hb0 : byteAt (natBytes 16 dst.val) 0 = dst.val / 2 ^ 120 := byte0_natBytes16 _ hlt
  have hb1 : byteAt (natBytes 16 dst.val) 1 = dst.val / 2 ^ 112 % 256 := byte1_natBytes16 _ hlt
  have hmc : multicast6 (natBytes 16 dst.val) = true ↔ dst.val / 2 ^ 120 = 255 := by
    simp [multicast6, hb0]
  have hll : ((byteAt (natBytes 16 dst.val) 0 == 254) = true ∧
      (byteAt (natBytes 16 dst.val) 1 / 64 == 2) = true) ↔ dst.val / 2 ^ 118 = 1018 := by
    rw [hb0, hb1]; simp only [beq_iff_eq]
    have e1 : dst.val / 2 ^ 120 = (dst.val / 2 ^ 118) / 4 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    have e2 : (dst.val / 2 ^ 112 % 256) / 64 = (dst.val / 2 ^ 118) % 4 := by
      have h1 : dst.val / 2 ^ 112 = (dst.val / 2 ^ 118) * 64 + (dst.val / 2 ^ 112) % 64 := by
        have : dst.val / 2 ^ 118 = (dst.val / 2 ^ 112) / 64 := by
          rw [Nat.div_div_eq_div_mul]; rfl
        omega
      omega
    omega
  have hon : (hostOf c e4 e6 g4 g6).onLink6 (natBytes 16 dst.val) = true ↔
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true := by
    rw [hostOf_onLink6]
    simp only [List.any_eq_true, beq_iff_eq]
    have hbv : BitVec.ofNat 128 (beNat (natBytes 16 dst.val) 0 16) = dst.bv := by
      rw [beNat_natBytes]
      have hpow : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
      rw [hpow, Nat.mod_eq_of_lt hlt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    simp only [hbv]
    constructor
    · rintro ⟨x, hx, heq⟩; exact ⟨x, hx, heq.symm⟩
    · rintro ⟨x, hx, heq⟩; exact ⟨x, hx, heq.symm⟩
  unfold direct6 onLinkTo6
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rw [hmc, hll, hon]
  tauto

theorem firstHop6_of_hop6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src : List UInt8) (dst : U128) (tos : Nat) :
    match hop6Of c.gateway6 e6 dst with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩
          (natBytes 16 y.val) st' ∧ PathsInv c redir st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  have hd := direct6_iff c e4 e6 g4 g6 dst
  unfold hop6Of
  by_cases hdir : dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true
  · have hdt : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = true := by
      simpa [direct] using hd.mpr hdir
    simp only [hdir, ↓reduceIte]
    refine ⟨FirstHop.onLink hdt, st, ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun h => by simp [hdt] at h⟩,
      ⟨hf, hpa, hrt, hred⟩⟩
  · have hdf : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false := by
      cases h : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val)
      · rfl
      · exact absurd (hd.mp (by simpa [direct] using h)) hdir
    simp only [hdir, ↓reduceIte]
    by_cases hg : c.gateway6 = 0#u128
    · simp only [hg, ↓reduceIte]
      rintro ⟨hop, hfh⟩
      cases hfh with
      | onLink h => simp [hdf] at h
      | cached e _ found _ =>
        have hmem := List.mem_of_find?_eq_some found
        have hpred := List.find?_some found
        simp only [decide_eq_true_eq] at hpred
        exact ((hrt e hmem).1 (by rw [hpred])).1 hg
      | byDefault g _ _ listed _ =>
        simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
    · simp only [hg, ↓reduceIte]
      let k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
      have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) st true g := by
        intro g hr; exact Bool.noConfusion hr.1
      have hfh : FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 16 c.gateway6.val) := by
        cases hlook : st.route k with
        | some e =>
          have hmem := List.mem_of_find?_eq_some hlook
          have hpred := List.find?_some hlook
          simp only [decide_eq_true_eq] at hpred
          have hegw : e.gateway = natBytes 16 c.gateway6.val :=
            ((hrt e hmem).1 (by rw [hpred])).2
          rw [← hegw]
          exact FirstHop.cached e hdf hlook (hrep _)
        | none =>
          refine FirstHop.byDefault (natBytes 16 c.gateway6.val) hdf
            (fun e he => by simp [hlook] at he) ?_ (hrep _)
          simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg, k]
      let st' : HostPaths := { st with routes := ⟨k, natBytes 16 c.gateway6.val⟩ :: st.routes }
      refine ⟨hfh, st', ⟨rfl, rfl, rfl, fun e he => ?_, fun _ => ?_⟩,
        ⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩⟩
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact Or.inr rfl
        · exact Or.inl hm
      · simp [st', HostPaths.route, k]
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact ⟨fun _ => ⟨hg, rfl⟩, fun h => by simp [k] at h⟩
        · exact hrt e hm
      · obtain ⟨hgw4, hst_r⟩ := hred rs rd rt rg hr
        refine ⟨hgw4, ?_⟩
        unfold HostPaths.route at hst_r ⊢
        simp only [st', List.find?_cons]
        have hne : k ≠ ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := by
          intro h; have := congrArg PathKey.ipv6 h; simp [k] at this
        simp [hne, hst_r]

/-! ## `Ip.addrs_valid` specification (for `Ip.build`) -/

private theorem addrs_valid_loop0_loop0_spec (addrs4 : Slice Cidr4) (addr : U32) :
    ∀ (n : Nat) (ok1 : Bool) (j : Usize), addrs4.length - j.val ≤ n →
      Ip.addrs_valid_loop0_loop0 addrs4 ok1 addr j ⦃ b =>
        b = true → ok1 = true ∧
          ∀ f ∈ addrs4.val.drop j.val, f.«prefix».val < 31 → addr.val ≠ (directed f).toNat ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ok1 j hj
    rw [Ip.addrs_valid_loop0_loop0]
    have hge : ¬ j < Slice.len addrs4 := by scalar_tac
    have hnil : addrs4.val.drop j.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hj; omega)
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro ok1 j hj
    rw [Ip.addrs_valid_loop0_loop0]
    by_cases hcond : j < Slice.len addrs4 ∧ ok1 = true
    · obtain ⟨hlt, rfl⟩ := hcond
      simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hjlt : j.val < addrs4.length := by scalar_tac
      have hdrop : addrs4.val.drop j.val = addrs4.val[j.val] :: addrs4.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hjlt)
      step with Slice.index_usize_spec addrs4 j hjlt as ⟨f, hf⟩
      set ok2 : Bool := if f.«prefix».val < 31 ∧ addr.val = (directed f).toNat then false else true
      have hok2_step :
          (if f.«prefix» < 31#u8 then do
             let fm ← mask4 f.«prefix»
             let i2 ← lift (f.address &&& fm)
             let i3 ← lift (~~~ fm)
             let i4 ← lift (i2 ||| i3)
             if addr = i4 then ok false else ok true
           else ok true) ⦃ r => r = ok2 ⦄ := by
        dsimp only [ok2]
        by_cases hp : f.«prefix» < 31#u8
        · have hpv : f.«prefix».val < 31 := by scalar_tac
          simp only [hp, ↓reduceIte]
          step with mask4_spec f.«prefix» as ⟨fm, hfm⟩
          simp only [lift, bind_ok]
          have hbv : ((f.address &&& fm) ||| ~~~fm).bv = directed f := by
            unfold directed RfcFormIpReading.ipDirected; unfold maskOf at hfm; rw [← hfm]; rfl
          have heq_iff : (addr = ((f.address &&& fm) ||| ~~~fm)) ↔ addr.val = (directed f).toNat := by
            constructor
            · intro h1; rw [h1, ← hbv]; rfl
            · intro h1; apply UScalar.eq_of_val_eq; rw [h1, ← hbv]; rfl
          by_cases he : addr = ((f.address &&& fm) ||| ~~~fm)
          · have hbad : ((f.address &&& fm) ||| ~~~fm).val = (directed f).toNat := by
              rw [← he]; exact heq_iff.mp he
            simp only [he, hpv, hbad, and_self, ↓reduceIte, WP.spec_ok]
          · have hne : addr.val ≠ (directed f).toNat := fun h => he (heq_iff.mpr h)
            simp [he, hpv, hne, WP.spec_ok]
        · have hpv : ¬ f.«prefix».val < 31 := by scalar_tac
          simp [hp, hpv, WP.spec_ok]
      step with hok2_step as ⟨r2, hr2⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (ih r2 j1 (by omega))
      intro b hb hbt
      obtain ⟨hr2t, hrest⟩ := hb hbt
      rw [hdrop]
      intro x hx hxp
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxm
      · rw [← hf] at hxp ⊢
        intro hbad
        rw [hr2] at hr2t
        simp [hxp, hbad] at hr2t
      · rw [← hj1] at hxm
        exact hrest x hxm hxp
    · by_cases hokf : ok1 = false
      · subst hokf; simp [WP.spec_ok]
      · have hokt : ok1 = true := by cases ok1 <;> simp_all
        have hge : ¬ j < Slice.len addrs4 := fun h => hcond ⟨h, hokt⟩
        have hnil : addrs4.val.drop j.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp [hge, hokt, hnil, WP.spec_ok]

private theorem addrs_valid_loop0_spec (addrs4 : Slice Cidr4) :
    ∀ (n : Nat) (ok1 : Bool) (i : Usize), addrs4.length - i.val ≤ n →
      Ip.addrs_valid_loop0 addrs4 ok1 i ⦃ b =>
        b = true → ok1 = true ∧
          ∀ e ∈ addrs4.val.drop i.val, e.«prefix».val ≤ 32 ∧
            e.address.val / 16777216 ≠ 0 ∧ e.address.val / 16777216 ≠ 127 ∧
            e.address.val / 16777216 < 224 ∧
            (e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295) ∧
            ∀ f ∈ addrs4.val, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ok1 i hi
    rw [Ip.addrs_valid_loop0]
    have hge : ¬ i < Slice.len addrs4 := by scalar_tac
    have hnil : addrs4.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hi; omega)
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro ok1 i hi
    rw [Ip.addrs_valid_loop0]
    by_cases hcond : i < Slice.len addrs4 ∧ ok1 = true
    · obtain ⟨hlt, rfl⟩ := hcond
      simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hilt : i.val < addrs4.length := by scalar_tac
      have hdrop : addrs4.val.drop i.val = addrs4.val[i.val] :: addrs4.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hilt)
      step with Slice.index_usize_spec addrs4 i hilt as ⟨e, he⟩
      step as ⟨first, hfirst⟩
      have hfv : first.val = e.address.val / 16777216 := by
        rw [hfirst, Nat.shiftRight_eq_div_pow]
      set ok2 : Bool :=
        if (decide (e.«prefix» > 32#u8) || decide (first = 0#u32) || decide (first = 127#u32) ||
            decide (first >= 224#u32)) = true
        then false else true
      have hok2_eq :
          (if (decide (e.«prefix» > 32#u8) || decide (first = 0#u32) || decide (first = 127#u32) ||
              decide (first >= 224#u32)) = true
           then ok false else ok true) = ok ok2 := by
        dsimp only [ok2]; split_ifs <;> rfl
      rw [hok2_eq, bind_ok]
      have hok3_step :
          (if ok2 = true then
             if e.«prefix» < 31#u8 then do
               let m ← mask4 e.«prefix»
               let i2 ← lift (e.address &&& m)
               let i3 ← lift (~~~ m)
               let bcast ← lift (i2 ||| i3)
               if bcast = core.num.U32.MAX then ok false else ok ok2
             else ok ok2
           else ok ok2) ⦃ ok3 =>
            ok3 = true → ok2 = true ∧ (e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295) ⦄ := by
        by_cases h2 : ok2 = true
        · simp only [h2, ↓reduceIte]
          by_cases hp : e.«prefix» < 31#u8
          · simp only [hp, ↓reduceIte]
            step with mask4_spec e.«prefix» as ⟨m, hm⟩
            simp only [lift, bind_ok]
            have hbv : ((e.address &&& m) ||| ~~~m).bv = directed e := by
              unfold directed RfcFormIpReading.ipDirected; unfold maskOf at hm; rw [← hm]; rfl
            by_cases hmax : ((e.address &&& m) ||| ~~~m) = core.num.U32.MAX
            · simp [hmax, WP.spec_ok]
            · simp only [hmax, ↓reduceIte, WP.spec_ok]
              intro _ _ hbad
              apply hmax
              apply UScalar.eq_of_val_eq
              show ((e.address &&& m) ||| ~~~m).bv.toNat = 4294967295
              rw [hbv]; exact hbad
          · simp only [hp, ↓reduceIte, WP.spec_ok]
            intro _; exact ⟨trivial, fun h => by scalar_tac⟩
        · simp [h2, WP.spec_ok]
      step with hok3_step as ⟨ok3, hok3⟩
      step with addrs_valid_loop0_loop0_spec addrs4 e.address addrs4.length ok3 0#usize (by simp) as ⟨ok4, hok4⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ih ok4 i2 (by omega))
      intro b hb hbt
      obtain ⟨hok4t, hrest⟩ := hb hbt
      obtain ⟨hok3t, hndir⟩ := hok4 hok4t
      obtain ⟨hok2t, hnbcast⟩ := hok3 hok3t
      rw [hdrop]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxm
      · rw [← he]
        simp only [Bool.or_eq_true, decide_eq_true_eq, ite_eq_right_iff, Bool.false_eq_true,
          imp_false, not_or] at hok2t
        obtain ⟨⟨⟨hp32, hne0⟩, hne127⟩, hlt224⟩ := hok2t
        refine ⟨by scalar_tac,
          fun h0 => hne0 (UScalar.eq_of_val_eq (by rw [hfv, h0]; rfl)),
          fun h127 => hne127 (UScalar.eq_of_val_eq (by rw [hfv, h127]; rfl)),
          by have : ¬ (224 ≤ first.val) := fun h => hlt224 (by scalar_tac); omega,
          hnbcast, by simpa using hndir⟩
      · rw [← hi2] at hxm
        exact hrest x hxm
    · by_cases hokf : ok1 = false
      · subst hokf; simp [WP.spec_ok]
      · have hokt : ok1 = true := by cases ok1 <;> simp_all
        have hge : ¬ i < Slice.len addrs4 := fun h => hcond ⟨h, hokt⟩
        have hnil : addrs4.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp [hge, hokt, hnil, WP.spec_ok]

private theorem addrs_valid_loop1_spec (addrs6 : Slice Cidr6) :
    ∀ (n : Nat) (ok1 : Bool) (k : Usize), addrs6.length - k.val ≤ n →
      Ip.addrs_valid_loop1 addrs6 ok1 k ⦃ b =>
        b = true → ok1 = true ∧
          ∀ e ∈ addrs6.val.drop k.val, e.«prefix».val ≤ 128 ∧
            e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ok1 k hk
    rw [Ip.addrs_valid_loop1]
    have hge : ¬ k < Slice.len addrs6 := by scalar_tac
    have hnil : addrs6.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hk; omega)
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro ok1 k hk
    rw [Ip.addrs_valid_loop1]
    by_cases hcond : k < Slice.len addrs6 ∧ ok1 = true
    · obtain ⟨hlt, rfl⟩ := hcond
      simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hklt : k.val < addrs6.length := by scalar_tac
      have hdrop : addrs6.val.drop k.val = addrs6.val[k.val] :: addrs6.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hklt)
      step with Slice.index_usize_spec addrs6 k hklt as ⟨e, he⟩
      step as ⟨top, htop⟩
      have htv : top.val = e.address.val / 2 ^ 120 := by rw [htop, Nat.shiftRight_eq_div_pow]
      set ok2 : Bool :=
        if (decide (e.«prefix» > 128#u8) || decide (top = 255#u128) || decide (e.address = 0#u128) ||
            decide (e.address = 1#u128)) = true
        then false else true
      have hok2_eq :
          (if (decide (e.«prefix» > 128#u8) || decide (top = 255#u128) || decide (e.address = 0#u128) ||
              decide (e.address = 1#u128)) = true
           then ok false else ok true) = ok ok2 := by
        dsimp only [ok2]; split_ifs <;> rfl
      rw [hok2_eq, bind_ok]
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (ih ok2 k1 (by omega))
      intro b hb hbt
      obtain ⟨hok2t, hrest⟩ := hb hbt
      rw [hdrop]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxm
      · rw [← he]
        simp only [ok2, Bool.or_eq_true, decide_eq_true_eq, ite_eq_right_iff, Bool.false_eq_true,
          imp_false, not_or] at hok2t
        obtain ⟨⟨⟨hp128, hne255⟩, hne0⟩, hne1⟩ := hok2t
        exact ⟨by scalar_tac,
          fun h255 => hne255 (UScalar.eq_of_val_eq (by rw [htv, h255]; rfl)),
          fun h0 => hne0 (UScalar.eq_of_val_eq (by rw [h0]; rfl)),
          fun h1 => hne1 (UScalar.eq_of_val_eq (by rw [h1]; rfl))⟩
      · rw [← hk1] at hxm
        exact hrest x hxm
    · by_cases hokf : ok1 = false
      · subst hokf; simp [WP.spec_ok]
      · have hokt : ok1 = true := by cases ok1 <;> simp_all
        have hge : ¬ k < Slice.len addrs6 := fun h => hcond ⟨h, hokt⟩
        have hnil : addrs6.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp [hge, hokt, hnil, WP.spec_ok]

theorem addrs_valid_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) :
    Ip.addrs_valid mem addrs4 addrs6 ⦃ b =>
      b = true →
        (∀ e ∈ addrs4.val, e.«prefix».val ≤ 32 ∧
          e.address.val / 16777216 ≠ 0 ∧ e.address.val / 16777216 ≠ 127 ∧
          e.address.val / 16777216 < 224 ∧
          (e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295) ∧
          ∀ f ∈ addrs4.val, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat) ∧
        (∀ e ∈ addrs6.val, e.«prefix».val ≤ 128 ∧
          e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) ⦄ := by
  unfold Ip.addrs_valid
  step with addrs_valid_loop0_spec addrs4 addrs4.length true 0#usize (by simp) as ⟨ok1, hok1⟩
  step with addrs_valid_loop1_spec addrs6 addrs6.length ok1 0#usize (by simp) as ⟨b, hb⟩
  obtain ⟨hok1t, hv6⟩ := hb ‹b = true›
  have hv4 := hok1 hok1t
  exact ⟨by simpa using hv4, by simpa using hv6⟩

/-! ## `Host.add4`, `Host.add6`, `Host.join_group4`, `Host.join_group6` -/

theorem host_add4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e4 : List Cidr4) (cidr : Cidr4)
    (haddr : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4 ∧
      h.v4_len.val ≤ s4.length ∧ s4.val.take h.v4_len.val = e4) :
    ∃ b h', Host.add4 mem h cidr = ok (b, h') ∧
      (h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6) ∧ h'.v6 = h.v6 ∧ h'.v6_len = h.v6_len ∧
      h'.last4 = h.last4 ∧ h'.last6 = h.last6 ∧
      h'.limit = h.limit ∧ h'.limit4 = h.limit4 ∧ h'.icmp = h.icmp ∧
      h'.payload_max = h.payload_max ∧ h'.routes4_len = h.routes4_len ∧
      h'.routes6_len = h.routes6_len ∧ h'.now = h.now ∧ h'.want_wake = h.want_wake ∧ h'.pmtu6 = h.pmtu6 ∧
      h'.redirect4_set = h.redirect4_set ∧ h'.redirect4_gw = h.redirect4_gw ∧ h'.groups4_len = h.groups4_len ∧
      h'.groups6_len = h.groups6_len ∧ h'.groups4 = h.groups4 ∧ h'.groups6 = h.groups6 ∧
      h'.acquiring4 = h.acquiring4 ∧
      (b = true → ∃ s4', mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h'.v4 = ok s4' ∧
        h'.v4_len.val ≤ s4'.length ∧ s4'.val.take h'.v4_len.val = e4 ++ [cidr]) := by
  obtain ⟨s4, hs4, hle, heq⟩ := haddr
  obtain ⟨back, hmut, hback⟩ := hlaws.mut4 h.v4 s4 hs4
  have hmv : (core.cmp.impls.OrdUsize.min (Slice.len s4) h.address_limits.1).val =
      min s4.length h.address_limits.1.val := by
    simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  by_cases hge : h.v4_len >= core.cmp.impls.OrdUsize.min (Slice.len s4) h.address_limits.1
  · refine ⟨false, { h with v4 := back s4 }, ?_, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hc => Bool.noConfusion hc⟩
    unfold Host.add4
    rw [hmut, bind_ok]
    rcases hal : h.address_limits with ⟨l4, l6⟩
    simp only [lift, bind_ok]
    show (if h.v4_len >= core.cmp.impls.OrdUsize.min (Slice.len s4) l4 then _ else _) = _
    have hge' : h.v4_len >= core.cmp.impls.OrdUsize.min (Slice.len s4) l4 := by rw [hal] at hge; exact hge
    simp only [hge', ↓reduceIte]
  · have hlt : h.v4_len.val < s4.length := by have := hmv; scalar_tac
    obtain ⟨s4', hupd, hs4'_eq⟩ := ok_of_spec (Slice.update_spec s4 h.v4_len cidr hlt)
    have hlen' : s4'.length = s4.length := by rw [hs4'_eq]; simp [Slice.set, Slice.length]
    have hval' : s4'.val = s4.val.set h.v4_len.val cidr := by
      simp only [hs4'_eq, Slice.set, Slice.setAtNat, Slice.from_val]
    have hadd_spec : h.v4_len + 1#usize ⦃ i1 => i1.val = h.v4_len.val + 1 ⦄ := by
      step as ⟨i1, hi1⟩; omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
    refine ⟨true, { h with v4 := back s4', v4_len := i1 }, ?_, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, fun _ => ⟨s4', hback s4' hlen', by show i1.val ≤ s4'.length; omega, ?_⟩⟩
    · unfold Host.add4
      rw [hmut, bind_ok]
      rcases hal : h.address_limits with ⟨l4, l6⟩
      simp only [lift, bind_ok]
      show (if h.v4_len >= core.cmp.impls.OrdUsize.min (Slice.len s4) l4 then _ else _) = _
      have hge' : ¬ h.v4_len >= core.cmp.impls.OrdUsize.min (Slice.len s4) l4 := by rw [hal] at hge; exact hge
      simp only [hge', ↓reduceIte]
      simp only [hupd, hi1, bind_ok]
    rw [hi1v, hval']
    have htake : (s4.val.set h.v4_len.val cidr).take (h.v4_len.val + 1) =
        s4.val.take h.v4_len.val ++ [cidr] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
        have : s4.val.length = s4.length := rfl
        omega
      · intro k hk1 hk2
        simp only [List.length_take, List.length_set] at hk1
        have hklt : k < h.v4_len.val + 1 := by omega
        rw [List.getElem_take, List.getElem_set]
        by_cases hkeq : k = h.v4_len.val
        · subst hkeq
          simp only [↓reduceIte]
          rw [List.getElem_append_right (by simp only [List.length_take]; have : s4.val.length = s4.length := rfl; omega)]
          simp [show h.v4_len.val - min h.v4_len.val s4.val.length = 0 by
            have : s4.val.length = s4.length := rfl; omega]
        · have hklt' : k < h.v4_len.val := by omega
          have hne : h.v4_len.val ≠ k := Ne.symm hkeq
          simp only [hne, ↓reduceIte]
          rw [List.getElem_append_left (by simp only [List.length_take]; have : s4.val.length = s4.length := rfl; omega),
              List.getElem_take]
    rw [htake, heq]

abbrev HostAdd6Frame {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e6 : List Cidr6) (cidr : Cidr6)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Prop :=
      (h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6) ∧ h'.v4 = h.v4 ∧ h'.v4_len = h.v4_len ∧
      h'.last4 = h.last4 ∧ h'.last6 = h.last6 ∧
      h'.limit = h.limit ∧ h'.limit4 = h.limit4 ∧ h'.icmp = h.icmp ∧
      h'.payload_max = h.payload_max ∧ h'.routes4_len = h.routes4_len ∧
      h'.routes6_len = h.routes6_len ∧ h'.now = h.now ∧ h'.want_wake = h.want_wake ∧ h'.pmtu6 = h.pmtu6 ∧
      h'.redirect4_set = h.redirect4_set ∧ h'.redirect4_gw = h.redirect4_gw ∧ h'.groups4_len = h.groups4_len ∧
      h'.groups6_len = h.groups6_len ∧ h'.groups4 = h.groups4 ∧ h'.groups6 = h.groups6 ∧
      redirOf h' = redirOf h ∧
      (b = false → h'.v6_len = h.v6_len) ∧
      (b = true → ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h'.v6 = ok s6' ∧
        h'.v6_len.val ≤ s6'.length ∧ s6'.val.take h'.v6_len.val = e6 ++ [cidr])

/-- The existing address update changes no host field outside its IPv6
address arena and count, including when the arena is full. -/
theorem host_add6_readback_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', Host.add6 mem h cidr = ok (b, h') ∧ HostAdd6Frame mem h e6 cidr b h' ∧
      h' = { h with v6 := h'.v6, v6_len := h'.v6_len } ∧
      (b = false → ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h'.v6 = ok s6' ∧
        s6'.val.take h'.v6_len.val = e6) := by
  obtain ⟨s6, hs6, hle, heq⟩ := haddr
  obtain ⟨back, hmut, hback⟩ := hlaws.mut6 h.v6 s6 hs6
  have hmv : (core.cmp.impls.OrdUsize.min (Slice.len s6) h.address_limits.2).val =
      min s6.length h.address_limits.2.val := by
    simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  by_cases hge : h.v6_len >= core.cmp.impls.OrdUsize.min (Slice.len s6) h.address_limits.2
  · refine ⟨false, { h with v6 := back s6 }, ?_, ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), fun hc => Bool.noConfusion hc⟩,
      rfl, fun _ => ⟨s6, hback s6 rfl, heq⟩⟩
    unfold Host.add6
    rw [hmut, bind_ok]
    rcases hal : h.address_limits with ⟨l4, l6⟩
    simp only [lift, bind_ok]
    show (if h.v6_len >= core.cmp.impls.OrdUsize.min (Slice.len s6) l6 then _ else _) = _
    have hge' : h.v6_len >= core.cmp.impls.OrdUsize.min (Slice.len s6) l6 := by rw [hal] at hge; exact hge
    simp only [hge', ↓reduceIte]
  · have hlt : h.v6_len.val < s6.length := by have := hmv; scalar_tac
    obtain ⟨s6', hupd, hs6'_eq⟩ := ok_of_spec (Slice.update_spec s6 h.v6_len cidr hlt)
    have hlen' : s6'.length = s6.length := by rw [hs6'_eq]; simp [Slice.set, Slice.length]
    have hval' : s6'.val = s6.val.set h.v6_len.val cidr := by
      simp only [hs6'_eq, Slice.set, Slice.setAtNat, Slice.from_val]
    have hadd_spec : h.v6_len + 1#usize ⦃ i1 => i1.val = h.v6_len.val + 1 ⦄ := by
      step as ⟨i1, hi1⟩; omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
    refine ⟨true, { h with v6 := back s6', v6_len := i1 }, ?_, ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, (fun hb => Bool.noConfusion hb), fun _ => ⟨s6', hback s6' hlen', by show i1.val ≤ s6'.length; omega, ?_⟩⟩,
      rfl, fun hb => Bool.noConfusion hb⟩
    · unfold Host.add6
      rw [hmut, bind_ok]
      rcases hal : h.address_limits with ⟨l4, l6⟩
      simp only [lift, bind_ok]
      show (if h.v6_len >= core.cmp.impls.OrdUsize.min (Slice.len s6) l6 then _ else _) = _
      have hge' : ¬ h.v6_len >= core.cmp.impls.OrdUsize.min (Slice.len s6) l6 := by rw [hal] at hge; exact hge
      simp only [hge', ↓reduceIte]
      simp only [hupd, hi1, bind_ok]
    rw [hi1v, hval']
    have htake : (s6.val.set h.v6_len.val cidr).take (h.v6_len.val + 1) =
        s6.val.take h.v6_len.val ++ [cidr] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
        have : s6.val.length = s6.length := rfl
        omega
      · intro k hk1 hk2
        simp only [List.length_take, List.length_set] at hk1
        have hklt : k < h.v6_len.val + 1 := by omega
        rw [List.getElem_take, List.getElem_set]
        by_cases hkeq : k = h.v6_len.val
        · subst hkeq
          simp only [↓reduceIte]
          rw [List.getElem_append_right (by simp only [List.length_take]; have : s6.val.length = s6.length := rfl; omega)]
          simp [show h.v6_len.val - min h.v6_len.val s6.val.length = 0 by
            have : s6.val.length = s6.length := rfl; omega]
        · have hklt' : k < h.v6_len.val := by omega
          have hne : h.v6_len.val ≠ k := Ne.symm hkeq
          simp only [hne, ↓reduceIte]
          rw [List.getElem_append_left (by simp only [List.length_take]; have : s6.val.length = s6.length := rfl; omega),
              List.getElem_take]
    rw [htake, heq]

theorem host_add6_state_frame_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', Host.add6 mem h cidr = ok (b, h') ∧ HostAdd6Frame mem h e6 cidr b h' ∧
      h' = { h with v6 := h'.v6, v6_len := h'.v6_len } := by
  obtain ⟨b, h', run, frame, shape, _⟩ := host_add6_readback_spec mem hlaws h e6 cidr haddr
  exact ⟨b, h', run, frame, shape⟩

theorem host_add6_with_false_frame_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', Host.add6 mem h cidr = ok (b, h') ∧ HostAdd6Frame mem h e6 cidr b h' := by
  obtain ⟨b, h', run, frame, _⟩ := host_add6_state_frame_spec mem hlaws h e6 cidr haddr
  exact ⟨b, h', run, frame⟩

#print axioms host_add6_readback_spec
#print axioms host_add6_state_frame_spec

theorem host_add6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', Host.add6 mem h cidr = ok (b, h') ∧
      (h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6) ∧ h'.v4 = h.v4 ∧ h'.v4_len = h.v4_len ∧
      h'.last4 = h.last4 ∧ h'.last6 = h.last6 ∧
      h'.limit = h.limit ∧ h'.limit4 = h.limit4 ∧ h'.icmp = h.icmp ∧
      h'.payload_max = h.payload_max ∧ h'.routes4_len = h.routes4_len ∧
      h'.routes6_len = h.routes6_len ∧ h'.now = h.now ∧ h'.want_wake = h.want_wake ∧ h'.pmtu6 = h.pmtu6 ∧
      h'.redirect4_set = h.redirect4_set ∧ h'.redirect4_gw = h.redirect4_gw ∧ h'.groups4_len = h.groups4_len ∧
      h'.groups6_len = h.groups6_len ∧ h'.groups4 = h.groups4 ∧ h'.groups6 = h.groups6 ∧
      h'.acquiring4 = h.acquiring4 ∧
      (b = true → ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h'.v6 = ok s6' ∧
        h'.v6_len.val ≤ s6'.length ∧ s6'.val.take h'.v6_len.val = e6 ++ [cidr]) := by
  obtain ⟨b, h', h0run, hframe, hshape⟩ := host_add6_state_frame_spec mem hlaws h e6 cidr haddr
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, -, -, hpost⟩ := hframe
  refine ⟨b, h', h0run, h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, ?_, hpost⟩
  simpa only using congrArg Host.acquiring4 hshape

#print axioms host_add6_with_false_frame_spec
#print axioms host_add6_spec

/-- `s[..b]` borrowed mutably (`SliceIndexRangeToUsizeSlice`): the first `b`
entries, written back over the front of `s`. -/
theorem index_to_mut_spec {T : Type} (s : Slice T) (b : Usize) (hb : b.val ≤ s.length) :
    ∃ (sub : Slice T) (back : Slice T → Slice T),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s
        { «end» := b } = ok (sub, back) ∧ sub.val = s.val.take b.val ∧
      ∀ s2 : Slice T, (back s2).val = s.val.setSlice! 0 s2.val := by
  unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  dsimp only
  simp only [hb, ↓reduceIte]
  exact ⟨_, _, rfl, by simp [List.slice], fun s2 => by simp⟩

theorem setSlice_front {α : Type} (l s : List α) (h : s.length ≤ l.length) :
    l.setSlice! 0 s = s ++ l.drop s.length := by
  unfold List.setSlice!
  simp [Nat.min_eq_left h]

/-- `multicast::join_group4` on any arena slice whose first `len` entries
hold the groups `g4`. -/
theorem join_group4_slice_spec (sub : Slice U32) (len : Usize) (group : U32) (g4 : List U32)
    (hle : len.val ≤ sub.length)
    (hmem : ∀ x, (sub.val.take len.val).any (fun g => decide (g = x)) =
      g4.any (fun g => decide (g = x))) :
    ∃ b s1 i1, multicast.join_group4 sub len group = ok (b, s1, i1) ∧
      s1.length = sub.length ∧ i1.val ≤ sub.length ∧
      (b = true → group.val / 2 ^ 28 = 14 ∧ group ≠ 0xe0000001#u32 ∧
        ∀ x, (s1.val.take i1.val).any (fun g => decide (g = x)) =
          (g4 ++ [group]).any (fun g => decide (g = x))) := by
  have hrep : multicast.is_reportable_group4 group ⦃ r =>
      r = true ↔ group.val / 2 ^ 28 = 14 ∧ group ≠ 0xe0000001#u32 ⦄ := by
    unfold multicast.is_reportable_group4
    step as ⟨sh, hsh, _⟩
    have hshv : sh.val = group.val / 2 ^ 28 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    have hall : igmp.ALL_HOSTS = 0xe0000001#u32 := by unfold igmp.ALL_HOSTS; rfl
    simp only [hall, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← hshv, h1]; rfl, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨UScalar.eq_of_val_eq (by rw [hshv, h1]; rfl), h2⟩
  obtain ⟨brep, hbrep, hbrep_iff⟩ := ok_of_spec hrep
  have hhas_spec : multicast.has_group4 sub len group ⦃ b1 =>
      b1 = (sub.val.take len.val).any (fun g => decide (g = group)) ⦄ := by
    unfold multicast.has_group4
    have hspec := has_group4_loop_spec sub len group hle len.val 0#usize false (by simp)
    simpa using hspec
  obtain ⟨bhas, hbhas, hbhas_eq⟩ := ok_of_spec hhas_spec
  unfold multicast.join_group4
  rw [hbrep, bind_ok]
  cases brep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, _, _, rfl, rfl, hle, fun hc => Bool.noConfusion hc⟩
  | true =>
    obtain ⟨hd, hne_all⟩ := hbrep_iff.mp rfl
    simp only [↓reduceIte]
    rw [hbhas, bind_ok]
    cases bhas with
    | true =>
      simp only [↓reduceIte]
      refine ⟨true, _, _, rfl, rfl, hle, fun _ => ⟨hd, hne_all, fun x => ?_⟩⟩
      rw [hmem x, List.any_append]
      by_cases hxg : group = x
      · subst hxg
        have h1 : g4.any (fun g => decide (g = group)) = true := by rw [← hmem, ← hbhas_eq]
        simp [h1]
      · simp [hxg]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hge : len >= Slice.len sub
      · simp only [hge, ↓reduceIte]
        exact ⟨false, _, _, rfl, rfl, hle, fun hc => Bool.noConfusion hc⟩
      · have hlt : len.val < sub.length := by scalar_tac
        obtain ⟨s1, hupd, hs1_eq⟩ := ok_of_spec (Slice.update_spec sub len group hlt)
        have hlen1 : s1.length = sub.length := by rw [hs1_eq]; simp [Slice.set, Slice.length]
        have hval1 : s1.val = sub.val.set len.val group := by
          simp only [hs1_eq, Slice.set, Slice.setAtNat, Slice.from_val]
        have hadd_s : len + 1#usize ⦃ i1 => i1.val = len.val + 1 ⦄ := by
          step as ⟨i1, hi1⟩; omega
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_s
        simp only [hge, ↓reduceIte]
        rw [hupd, bind_ok, hi1, bind_ok]
        refine ⟨true, s1, i1, rfl, hlen1, by omega, fun _ => ⟨hd, hne_all, fun x => ?_⟩⟩
        rw [hi1v, hval1]
        have hsl : sub.val.length = sub.length := rfl
        have htake : (sub.val.set len.val group).take (len.val + 1) =
            sub.val.take len.val ++ [group] := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
            omega
          · intro k hk1 hk2
            simp only [List.length_take, List.length_set] at hk1
            rw [List.getElem_take, List.getElem_set]
            by_cases hkeq : k = len.val
            · subst hkeq
              simp only [↓reduceIte]
              rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
              simp [show len.val - min len.val sub.val.length = 0 by omega]
            · have hne : len.val ≠ k := Ne.symm hkeq
              simp only [hne, ↓reduceIte]
              rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
        rw [htake, List.any_append, List.any_append, hmem x]

/-- `Host::join_group4`: joins in the first `multicast_groups.1` places
of the group arena; nothing else changes. -/
theorem host_join_group4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (g4 : List U32) (group : U32)
    {s : Slice U32}
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Groups4SliceU32Inst mem.coreconvertAsMutSelf_Groups4SliceU32Inst)
    (hs : mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref h.groups4 = ok s)
    (hcap : h.multicast_groups.1.val ≤ s.length)
    (hle : h.groups4_len.val ≤ h.multicast_groups.1.val)
    (hmem : ∀ x, (s.val.take h.groups4_len.val).any (fun g => decide (g = x)) =
      g4.any (fun g => decide (g = x))) :
    ∃ b h', Host.join_group4 mem h group = ok (b, h') ∧
      (h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6) ∧ h'.v4 = h.v4 ∧ h'.v4_len = h.v4_len ∧
      h'.v6 = h.v6 ∧ h'.v6_len = h.v6_len ∧
      h'.last4 = h.last4 ∧ h'.last6 = h.last6 ∧
      h'.limit = h.limit ∧ h'.limit4 = h.limit4 ∧ h'.icmp = h.icmp ∧
      h'.payload_max = h.payload_max ∧ h'.routes4_len = h.routes4_len ∧
      h'.routes6_len = h.routes6_len ∧ h'.now = h.now ∧ h'.want_wake = h.want_wake ∧ h'.pmtu6 = h.pmtu6 ∧
      h'.redirect4_set = h.redirect4_set ∧ h'.redirect4_gw = h.redirect4_gw ∧ h'.groups6_len = h.groups6_len ∧
      h'.groups6 = h.groups6 ∧
      h'.groups4_len.val ≤ h.multicast_groups.1.val ∧
      h'.acquiring4 = h.acquiring4 ∧
      h' = { h with groups4_len := h'.groups4_len, groups4 := h'.groups4 } ∧
      ∃ s', mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref h'.groups4 = ok s' ∧ s'.length = s.length ∧
        (b = true → group.val / 2 ^ 28 = 14 ∧ group ≠ 0xe0000001#u32 ∧
          ∀ x, (s'.val.take h'.groups4_len.val).any (fun g => decide (g = x)) =
            (g4 ++ [group]).any (fun g => decide (g = x))) := by
  obtain ⟨back, hmut, hwb⟩ := IpLayerPmtu.lawful_mut law hs
  obtain ⟨sub, back2, hidx, hsub, hback2⟩ := index_to_mut_spec s h.multicast_groups.1 hcap
  have hsubl : sub.length = h.multicast_groups.1.val := by
    show sub.val.length = _
    rw [hsub, List.length_take]
    exact Nat.min_eq_left hcap
  have hsubt : sub.val.take h.groups4_len.val = s.val.take h.groups4_len.val := by
    rw [hsub, List.take_take, Nat.min_eq_left hle]
  obtain ⟨b, s1, i1, hj, hs1l, hi1, hpost⟩ := join_group4_slice_spec sub h.groups4_len group g4
    (by omega) (fun x => by rw [hsubt]; exact hmem x)
  have hs1len : s1.val.length ≤ s.val.length := by
    show s1.length ≤ s.length
    omega
  have hval2 : (back2 s1).val = s1.val ++ s.val.drop s1.val.length := by
    rw [hback2, setSlice_front _ _ hs1len]
  have hlen2 : (back2 s1).length = s.length := by
    show (back2 s1).val.length = s.val.length
    rw [hval2, List.length_append, List.length_drop]
    omega
  refine ⟨b, { h with groups4_len := i1, groups4 := back (back2 s1) }, ?_,
    ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, by show i1.val ≤ _; omega, rfl, rfl, back2 s1, hwb _ hlen2, hlen2, fun hb => ?_⟩
  · unfold Host.join_group4
    rw [hmut, bind_ok]
    rcases hmg : h.multicast_groups with ⟨n4, n6⟩
    rw [hmg] at hidx
    show (Std.bind (core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U32) s { «end» := n4 }) _) = _
    rw [hidx, bind_ok]
    show (Std.bind (multicast.join_group4 sub h.groups4_len group) _) = _
    rw [hj, bind_ok]
    rfl
  obtain ⟨hd, hne_all, hall⟩ := hpost hb
  refine ⟨hd, hne_all, fun x => ?_⟩
  show ((back2 s1).val.take i1.val).any _ = _
  rw [hval2, List.take_append_of_le_length (by show i1.val ≤ s1.length; omega), hall x]

/-- `multicast::join_group6` on any arena slice whose first `len` entries
hold the groups `g6`. -/
theorem join_group6_slice_spec (sub : Slice U128) (len : Usize) (group : U128) (g6 : List U128)
    (hle : len.val ≤ sub.length)
    (hmem : ∀ x, (sub.val.take len.val).any (fun g => decide (g = x)) =
      g6.any (fun g => decide (g = x))) :
    ∃ b s1 i1, multicast.join_group6 sub len group = ok (b, s1, i1) ∧
      s1.length = sub.length ∧ i1.val ≤ sub.length ∧
      (b = true → group.val / 2 ^ 120 = 255 ∧ 2 ≤ (group.val / 2 ^ 112) % 16 ∧ group ≠ mld.ALL_NODES ∧
        ∀ x, (s1.val.take i1.val).any (fun g => decide (g = x)) =
          (g6 ++ [group]).any (fun g => decide (g = x))) := by
  have hrep : multicast.is_reportable_group6 group ⦃ r =>
      r = true ↔ group.val / 2 ^ 120 = 255 ∧ 2 ≤ (group.val / 2 ^ 112) % 16 ∧ group ≠ mld.ALL_NODES ⦄ := by
    unfold multicast.is_reportable_group6
    step as ⟨sh120, hsh120, _⟩
    step as ⟨sh112, hsh112, _⟩
    have h120 : sh120.val = group.val / 2 ^ 120 := by rw [hsh120, Nat.shiftRight_eq_div_pow]
    have h112 : sh112.val = group.val / 2 ^ 112 := by rw [hsh112, Nat.shiftRight_eq_div_pow]
    have hsc : (UScalar.cast .U8 sh112 &&& 15#u8).val = (group.val / 2 ^ 112) % 16 := by
      rw [UScalar.val_and, UScalar.cast_val_eq, h112]
      have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      change (group.val / 2 ^ 112 % 256) % 16 = _; omega
    simp only [lift, bind_ok, WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by rw [← h120, h1]; rfl, by rw [← hsc]; scalar_tac, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨UScalar.eq_of_val_eq (by rw [h120, h1]; rfl), by scalar_tac⟩, h3⟩
  obtain ⟨brep, hbrep, hbrep_iff⟩ := ok_of_spec hrep
  have hhas_spec : multicast.has_group6 sub len group ⦃ b1 =>
      b1 = (sub.val.take len.val).any (fun g => decide (g = group)) ⦄ := by
    unfold multicast.has_group6
    have hspec := has_group6_loop_spec sub len group hle len.val 0#usize false (by simp)
    simpa using hspec
  obtain ⟨bhas, hbhas, hbhas_eq⟩ := ok_of_spec hhas_spec
  unfold multicast.join_group6
  rw [hbrep, bind_ok]
  cases brep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, _, _, rfl, rfl, hle, fun hc => Bool.noConfusion hc⟩
  | true =>
    obtain ⟨hff, hsc2, hne_all⟩ := hbrep_iff.mp rfl
    simp only [↓reduceIte]
    rw [hbhas, bind_ok]
    cases bhas with
    | true =>
      simp only [↓reduceIte]
      refine ⟨true, _, _, rfl, rfl, hle, fun _ => ⟨hff, hsc2, hne_all, fun x => ?_⟩⟩
      rw [hmem x, List.any_append]
      by_cases hxg : group = x
      · subst hxg
        have h1 : g6.any (fun g => decide (g = group)) = true := by rw [← hmem, ← hbhas_eq]
        simp [h1]
      · simp [hxg]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hge : len >= Slice.len sub
      · simp only [hge, ↓reduceIte]
        exact ⟨false, _, _, rfl, rfl, hle, fun hc => Bool.noConfusion hc⟩
      · have hlt : len.val < sub.length := by scalar_tac
        obtain ⟨s1, hupd, hs1_eq⟩ := ok_of_spec (Slice.update_spec sub len group hlt)
        have hlen1 : s1.length = sub.length := by rw [hs1_eq]; simp [Slice.set, Slice.length]
        have hval1 : s1.val = sub.val.set len.val group := by
          simp only [hs1_eq, Slice.set, Slice.setAtNat, Slice.from_val]
        have hadd_s : len + 1#usize ⦃ i1 => i1.val = len.val + 1 ⦄ := by
          step as ⟨i1, hi1⟩; omega
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_s
        simp only [hge, ↓reduceIte]
        rw [hupd, bind_ok, hi1, bind_ok]
        refine ⟨true, s1, i1, rfl, hlen1, by omega, fun _ => ⟨hff, hsc2, hne_all, fun x => ?_⟩⟩
        rw [hi1v, hval1]
        have hsl : sub.val.length = sub.length := rfl
        have htake : (sub.val.set len.val group).take (len.val + 1) =
            sub.val.take len.val ++ [group] := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
            omega
          · intro k hk1 hk2
            simp only [List.length_take, List.length_set] at hk1
            rw [List.getElem_take, List.getElem_set]
            by_cases hkeq : k = len.val
            · subst hkeq
              simp only [↓reduceIte]
              rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
              simp [show len.val - min len.val sub.val.length = 0 by omega]
            · have hne : len.val ≠ k := Ne.symm hkeq
              simp only [hne, ↓reduceIte]
              rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
        rw [htake, List.any_append, List.any_append, hmem x]

/-- `Host::join_group6`: joins in the first `multicast_groups.2` places
of the group arena; nothing else changes. -/
theorem host_join_group6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (g6 : List U128) (group : U128)
    {s : Slice U128}
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Groups6SliceU128Inst mem.coreconvertAsMutSelf_Groups6SliceU128Inst)
    (hs : mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref h.groups6 = ok s)
    (hcap : h.multicast_groups.2.val ≤ s.length)
    (hle : h.groups6_len.val ≤ h.multicast_groups.2.val)
    (hmem : ∀ x, (s.val.take h.groups6_len.val).any (fun g => decide (g = x)) =
      g6.any (fun g => decide (g = x))) :
    ∃ b h', Host.join_group6 mem h group = ok (b, h') ∧
      (h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6) ∧ h'.v4 = h.v4 ∧ h'.v4_len = h.v4_len ∧
      h'.v6 = h.v6 ∧ h'.v6_len = h.v6_len ∧
      h'.last4 = h.last4 ∧ h'.last6 = h.last6 ∧
      h'.limit = h.limit ∧ h'.limit4 = h.limit4 ∧ h'.icmp = h.icmp ∧
      h'.payload_max = h.payload_max ∧ h'.routes4_len = h.routes4_len ∧
      h'.routes6_len = h.routes6_len ∧ h'.now = h.now ∧ h'.want_wake = h.want_wake ∧ h'.pmtu6 = h.pmtu6 ∧
      h'.redirect4_set = h.redirect4_set ∧ h'.redirect4_gw = h.redirect4_gw ∧ h'.groups4_len = h.groups4_len ∧
      h'.groups4 = h.groups4 ∧
      h'.groups6_len.val ≤ h.multicast_groups.2.val ∧
      h'.acquiring4 = h.acquiring4 ∧
      h' = { h with groups6_len := h'.groups6_len, groups6 := h'.groups6 } ∧
      ∃ s', mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref h'.groups6 = ok s' ∧ s'.length = s.length ∧
        (b = true → group.val / 2 ^ 120 = 255 ∧ 2 ≤ (group.val / 2 ^ 112) % 16 ∧ group ≠ mld.ALL_NODES ∧
          ∀ x, (s'.val.take h'.groups6_len.val).any (fun g => decide (g = x)) =
            (g6 ++ [group]).any (fun g => decide (g = x))) := by
  obtain ⟨back, hmut, hwb⟩ := IpLayerPmtu.lawful_mut law hs
  obtain ⟨sub, back2, hidx, hsub, hback2⟩ := index_to_mut_spec s h.multicast_groups.2 hcap
  have hsubl : sub.length = h.multicast_groups.2.val := by
    show sub.val.length = _
    rw [hsub, List.length_take]
    exact Nat.min_eq_left hcap
  have hsubt : sub.val.take h.groups6_len.val = s.val.take h.groups6_len.val := by
    rw [hsub, List.take_take, Nat.min_eq_left hle]
  obtain ⟨b, s1, i1, hj, hs1l, hi1, hpost⟩ := join_group6_slice_spec sub h.groups6_len group g6
    (by omega) (fun x => by rw [hsubt]; exact hmem x)
  have hs1len : s1.val.length ≤ s.val.length := by
    show s1.length ≤ s.length
    omega
  have hval2 : (back2 s1).val = s1.val ++ s.val.drop s1.val.length := by
    rw [hback2, setSlice_front _ _ hs1len]
  have hlen2 : (back2 s1).length = s.length := by
    show (back2 s1).val.length = s.val.length
    rw [hval2, List.length_append, List.length_drop]
    omega
  refine ⟨b, { h with groups6_len := i1, groups6 := back (back2 s1) }, ?_,
    ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, by show i1.val ≤ _; omega, rfl, rfl, back2 s1, hwb _ hlen2, hlen2, fun hb => ?_⟩
  · unfold Host.join_group6
    rw [hmut, bind_ok]
    rcases hmg : h.multicast_groups with ⟨n4, n6⟩
    rw [hmg] at hidx
    show (Std.bind (core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U128) s { «end» := n6 }) _) = _
    rw [hidx, bind_ok]
    show (Std.bind (multicast.join_group6 sub h.groups6_len group) _) = _
    rw [hj, bind_ok]
    rfl
  obtain ⟨hff, hsc2, hne_all, hall⟩ := hpost hb
  refine ⟨hff, hsc2, hne_all, fun x => ?_⟩
  show ((back2 s1).val.take i1.val).any _ = _
  rw [hval2, List.take_append_of_le_length (by show i1.val ≤ s1.length; omega), hall x]

end IpLayerHost
