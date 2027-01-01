import IpLayer.Effect.Host.SameRouting
import RfcFormIpReading
import CallTime
import IpLayer.Lemmas.Wire
import IpLayer.Effect.Constants
import IpLayer.Top.HostReading
import IpLayer.Lemmas.Arrive.HostMoves

/-! # The IP layer's host configuration and routing, in `rfc/ip`'s terms

This file: `maskOf`, `mask6Of`, `directed`, `allNodes1`, `allNodes2`, `solicitedOf`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
export Machines (callNow call_time_eq callNow_val callNow_of_lt)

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

/-- The IPv6 addresses of the host: those IP holds, those configured, whatever
the link reported of them, and those the link last reported to be duplicates. -/
structure Addresses6 where
  held : List Cidr6
  configured : List Cidr6
  duplicates : List U128 := []

/-- The addresses whose networks are on the link (RFC 5942 1). -/
def Addresses6.networks (e6 : Addresses6) : List Cidr6 := e6.held ++ e6.configured

/-- The `rfc/ip` `HostConfig` of a layer with configuration `c`, addresses
`e4` / `e6`, and dynamic multicast groups `g4` / `g6`: `RfcFormIpReading.ipHostOf` of
the addresses it holds, with the networks of the configured ones on the link too. -/
def hostOf (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) : HostConfig :=
  { RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
      (e4.map fun e => (e.address, e.«prefix»))
      (e6.held.map fun e => (e.address, e.«prefix»))
      g4 g6 with
    onLink6 := fun a => e6.networks.any fun e =>
      (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.«prefix».val) == (e.address.bv &&& mask6Of e.«prefix».val) }

/-- A configured IPv4 address `e` is a valid unicast address of its subnet among
the addresses `e4`, by name. -/
structure Addr4Ok (e4 : List Cidr4) (e : Cidr4) : Prop where
  prefix_le : e.«prefix».val ≤ 32
  net_ne_zero : e.address.val / 16777216 ≠ 0
  net_ne_loopback : e.address.val / 16777216 ≠ 127
  net_below_multicast : e.address.val / 16777216 < 224
  not_link_local_broadcast : e.address.val ≠ 2852061183
  directed_ne_max : (e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295)
  not_directed : ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat

/-- Configuration facts established by `Ip::build`:
* universal MTU: `≥ 1280` when IPv6 addresses are configured, `≥ 576` otherwise,
  and `≤ 65535`;
* positive default TTL/hop limit and positive IPv4 reassembly timeout;
* `any_ip = false`;
* valid IPv4 unicast addresses (not `0/8`, `127/8`, `≥ 224/4`, 169.254.255.255, not any
  configured directed broadcast, directed broadcast ≠ `255.255.255.255`,
  prefix ≤ 32);
* valid IPv6 unicast addresses (prefix ≤ 128, non-multicast, non-unspecified,
  non-loopback);
* reportable IPv4/IPv6 multicast groups (`g4`, `g6`), IPv6 ones only with an MTU `≥ 1280`. -/
structure ConfigOk
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) : Prop where
  /-- The MTU is at least 1280 with IPv6 addresses, 576 without. -/
  mtu_ge : (if e6.held = [] then 576 else 1280) ≤ c.mtu.val
  mtu_le : c.mtu.val ≤ 65535
  hop_limit_pos : 0 < c.hop_limit.val
  reassembly_timeout_pos : 0 < c.reassembly_timeout_ms.val
  /-- Every IPv4 address is a valid unicast address of its subnet. -/
  addrs4_ok : ∀ e ∈ e4, Addr4Ok e4 e
  /-- Every IPv6 address is a valid unicast address. -/
  addrs6_ok : ∀ e ∈ e6.held, e.«prefix».val ≤ 128 ∧
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  /-- Every IPv4 group is reportable. -/
  groups4_ok : ∀ g ∈ g4, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32
  /-- Every IPv6 group is reportable, and IPv6 runs on the link. -/
  groups6_ok : ∀ g ∈ g6, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧
    g ≠ mld.ALL_NODES ∧ 1280 ≤ c.mtu.val

theorem hostOf_local4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).local4 a = e4.any (fun e => a == natBytes 4 e.address.val) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, List.any_map, Function.comp_def]

theorem hostOf_broadcast4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).broadcast4 a =
      e4.any (fun e => decide (e.«prefix».val < 31) && a == natBytes 4 (directed e).toNat) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, directed, List.any_map, Function.comp_def]

theorem hostOf_groups4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).groups4 a =
      (a == ([224, 0, 0, 1] : List UInt8) || g4.any (fun g => a == natBytes 4 g.val)) := rfl

theorem hostOf_own6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).own6 a = e6.held.any (fun e => a == natBytes 16 e.address.val) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, List.any_map, Function.comp_def]

theorem hostOf_groups6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).groups6 a =
      (a == allNodes1 || a == allNodes2 ||
        e6.held.any (fun e => a == solicitedOf e.address) ||
        g6.any (fun g => a == natBytes 16 g.val)) := by
  simp [hostOf, RfcFormIpReading.ipHostOf, allNodes1, allNodes2, solicitedOf,
    List.any_map, Function.comp_def]

theorem hostOf_onLink6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).onLink6 a =
      e6.networks.any (fun e => (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.«prefix».val) ==
        (e.address.bv &&& mask6Of e.«prefix».val)) := rfl

theorem hostOf_mtu4_ge_576 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) :
    576 ≤ c.mtu.val ∧ c.mtu.val ≤ 65535 := by
  have h1 := hok.mtu_ge; have h2 := hok.mtu_le
  split at h1 <;> omega

/-- The first-hop MTU of an IPv6 path is the link's (RFC 8201 5.2). -/
theorem hostOf_mtu6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) : (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := rfl

/-- A node with an IPv6 address is on a link of MTU 1280 or more. -/
theorem hostOf_mtu6_ge_1280 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (hok : ConfigOk c e4 e6 g4 g6) (hne : e6.held ≠ []) :
    1280 ≤ c.mtu.val ∧ (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := by
  have h1 := hok.mtu_ge
  simp only [hne, ↓reduceIte] at h1
  exact ⟨h1, rfl⟩

theorem hostOf_pmtuPath6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) :
    (hostOf c e4 e6 g4 g6).pmtuPath6 = RfcFormIpReading.ipPmtuPath6 := rfl

theorem hostOf_discover6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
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
  unfold payload_limits
  rw [IpEffect.v4_HEADER_eq, IpLayerTop.v6_header_eq, IpEffect.LENGTH_MAX_eq]
  unfold fictionet_interface_datagrams.length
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
theorem host_link_parameters_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p : fictionet_interface_packets.LinkParameters)
    (minimum : 576 ≤ h.config.mtu.val) (maximum : h.config.mtu.val ≤ 65535) :
    ∃ next, Host.link_parameters mem h p = ok next ∧
      if 1280 ≤ p.link_mtu.val then
        next.link_mtu6.val = min h.config.mtu.val p.link_mtu.val ∧
        next.payload_max.2.val = next.link_mtu6.val - 40 ∧
        next = { h with payload_max := (h.payload_max.1, next.payload_max.2),
                        link_mtu6 := next.link_mtu6 }
      else next = h := by
  have receivedCast := U32.cast_Usize_val_eq p.link_mtu
  have minMtu : v6.MTU_MIN.val = 1280 := by simp [IpEffect.v6_MTU_MIN_eq]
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

/-- The clock a host at `h` steps to for a call at `now`. -/
theorem ipEff_val (now h : U64) :
    (if callNow now > h then callNow now else h).val = max (min now.val (U64.max - 1)) h.val := by
  rw [← callNow_val]
  by_cases hc : callNow now > h
  · have : h.val < (callNow now).val := hc
    simp only [hc, ↓reduceIte]; omega
  · have : ¬ h.val < (callNow now).val := hc
    simp only [hc, ↓reduceIte]; omega

theorem host_tick_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.tick mem h now = ok (if callNow now > h.now then callNow now else h.now,
      { h with now := if callNow now > h.now then callNow now else h.now }) := by
  unfold Host.tick
  rw [call_time_eq, bind_ok]
  by_cases hgt : callNow now > h.now
  · simp [hgt]
  · simp [hgt]

/-- What `Host.tick` answers: the clock `eff` after and the host `h'` after. -/
structure HostTickPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (eff : U64)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.tick mem h now = ok (eff, h')
  /-- The clock moves to the later of its time and `now`, short of the maximum. -/
  eff_val : eff.val = max h.now.val (min now.val (U64.max - 1))
  /-- Only the clock changes. -/
  host_eq : h' = { h with now := eff }

theorem host_tick_val
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    ∃ eff h', HostTickPost mem h now eff h' := by
  refine ⟨if callNow now > h.now then callNow now else h.now,
    { h with now := if callNow now > h.now then callNow now else h.now },
    { run := host_tick_spec mem h now, eff_val := ?_, host_eq := rfl }⟩
  rw [← callNow_val]
  split_ifs with hgt
  · have : h.now.val < (callNow now).val := by scalar_tac
    omega
  · have : (callNow now).val ≤ h.now.val := by scalar_tac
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

theorem holds4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (addr : U32) :
    Host.holds4 mem h addr ⦃ b =>
      b = (s4.val.take h.v4_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold Host.holds4
  rw [href]; simp only [bind_ok]
  have := holds4_loop_spec h.v4_len addr s4 hle h.v4_len.val 0#usize (by simp)
  simpa using this

theorem holds4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    Host.holds4 mem a x = Host.holds4 mem b x := by
  unfold Host.holds4; rw [same.v4, same.v4_len]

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

theorem holds6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (addr : U128) :
    Host.holds6 mem h addr ⦃ b =>
      b = (s6.val.take h.v6_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold Host.holds6
  rw [href]; simp only [bind_ok]
  have := holds6_loop_spec h.v6_len addr s6 hle h.v6_len.val 0#usize (by simp)
  simpa using this

theorem holds6_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U128) :
    Host.holds6 mem a x = Host.holds6 mem b x := by
  unfold Host.holds6; rw [same.v6, same.v6_len]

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

theorem own6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (addr : U128) :
    v6.Host.own6 mem h addr ⦃ b =>
      b = (s6.val.take h.v6_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold v6.Host.own6
  rw [href]; simp only [bind_ok]
  have := own6_loop_spec h.v6_len addr s6 hle h.v6_len.val 0#usize (by simp)
  simpa using this

theorem own6_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U128) :
    v6.Host.own6 mem a x = v6.Host.own6 mem b x := by
  unfold v6.Host.own6; rw [same.v6, same.v6_len]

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

theorem host_has_group4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U32)
    (hle : h.groups4_len.val ≤ 8) :
    Host.has_group4 mem h group ⦃ b =>
      b = (h.groups4.val.take h.groups4_len.val).any (fun g => decide (g = group)) ⦄ := by
  unfold Host.has_group4 multicast.has_group4
  simp only [lift, bind_ok]
  have hsl : (Array.to_slice h.groups4).length = 8 := by simp [Slice.length]
  have := has_group4_loop_spec (Array.to_slice h.groups4) h.groups4_len group (by omega)
    h.groups4_len.val 0#usize false (by simp)
  simpa using this

theorem has_group4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (groups : a.groups4 = b.groups4)
    (len : a.groups4_len = b.groups4_len) (x : U32) : Host.has_group4 mem a x = Host.has_group4 mem b x := by
  unfold Host.has_group4; rw [groups, len]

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

theorem host_has_group6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128)
    (hle : h.groups6_len.val ≤ 8) :
    Host.has_group6 mem h group ⦃ b =>
      b = (h.groups6.val.take h.groups6_len.val).any (fun g => decide (g = group)) ⦄ := by
  unfold Host.has_group6 multicast.has_group6
  simp only [lift, bind_ok]
  have hsl : (Array.to_slice h.groups6).length = 8 := by simp [Slice.length]
  have := has_group6_loop_spec (Array.to_slice h.groups6) h.groups6_len group (by omega)
    h.groups6_len.val 0#usize false (by simp)
  simpa using this

/-! ## Exact `Host.is_direct4` and `Host.next_hop4_for_at` against `rfc/ip`'s `direct4` & `FirstHop` -/

/-- What `is_direct4_at_loop` asks of one address entry `e`: the destination is its
directed broadcast or its address, or `e` is an entry of the source and the
destination is on its network by its mask. -/
def isDirect4Hit (src dst : U32) (e : Cidr4) : Bool :=
  (decide (e.«prefix».val < 31) && decide (directed e = dst.bv)) ||
    (decide (e.address = src) &&
      decide ((e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val))) ||
    decide (e.address = dst)

theorem is_direct4_at_loop_spec (len : Usize) (src dst : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (direct : Bool), len.val - k.val ≤ n →
      Host.is_direct4_at_loop len src dst s k direct ⦃ b =>
        b = (direct || ((s.val.take len.val).drop k.val).any (isDirect4Hit src dst)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k direct hk
    rw [Host.is_direct4_at_loop]
    have hge : ¬ k < len := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro k direct hk
    rw [Host.is_direct4_at_loop]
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
      have hsame_iff : ((cidr.address &&& mask) = (dst &&& mask)) ↔
          (cidr.address.bv &&& maskOf cidr.«prefix».val) = (dst.bv &&& maskOf cidr.«prefix».val) := by
        have h1 : (cidr.address &&& mask).bv = cidr.address.bv &&& maskOf cidr.«prefix».val := by
          rw [← hmask]; rfl
        have h2 : (dst &&& mask).bv = dst.bv &&& maskOf cidr.«prefix».val := by
          rw [← hmask]; rfl
        rw [← h1, ← h2]
        exact ⟨fun h => congrArg UScalar.bv h,
          fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      have hhit : (((cidr.«prefix» < 31#u8 ∧ ((cidr.address &&& mask) ||| ~~~mask) = dst) ∨
          (cidr.address = src ∧ (cidr.address &&& mask) = (dst &&& mask))) ∨ cidr.address = dst) ↔
          isDirect4Hit src dst cidr = true := by
        unfold isDirect4Hit
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rw [hbc_iff, hdir_eq, hsame_iff]
      simp only [lift, bind_ok]
      split
      · rename_i hc
        have hit : isDirect4Hit src dst cidr = true := hhit.mp (by simpa using hc)
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 true (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hcidr, hit]
        simp
      · rename_i hc
        have miss : isDirect4Hit src dst cidr = false :=
          Bool.eq_false_iff.mpr (fun h => hc (by simpa using hhit.mpr h))
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 false (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hcidr, miss, hat1]
        simp
    · by_cases hdt : direct = true
      · subst hdt
        simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or, WP.spec_ok]
      · have hdf : direct = false := Bool.eq_false_iff.mpr hdt
        have hge : ¬ k < len := fun h => hcond ⟨h, hdt⟩
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hge, hdf, hnil, WP.spec_ok]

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

theorem is_unicast6_spec (a : U128) :
    routes.is_unicast6 a ⦃ b => b = true ↔ validUnicast6 a.bv ⦄ := by
  unfold routes.is_unicast6 validUnicast6
  step as ⟨i, hi, _⟩
  have h1 : i.val = a.val / 2 ^ 120 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hbv : a.bv.toNat = a.val := rfl
  simp only [Bool.and_eq_true, bne_iff_ne, hbv]
  constructor
  · rintro ⟨⟨hne0, hne1⟩, hne255⟩
    refine ⟨fun e => hne0 (UScalar.eq_of_val_eq (by show a.bv.toNat = (0#128).toNat; rw [e])),
            fun e => hne1 (UScalar.eq_of_val_eq (by show a.bv.toNat = (1#128).toNat; rw [e])),
            fun e => hne255 (UScalar.eq_of_val_eq (by rw [h1, e]; rfl))⟩
  · rintro ⟨h0, h1', h255⟩
    refine ⟨⟨fun e => h0 (by rw [e]; rfl),
             fun e => h1' (by rw [e]; rfl)⟩,
            fun e => h255 (by rw [← h1, e]; rfl)⟩

end IpLayerHost

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem host_tick_moves {t : U64} (ran : Host.tick mem h now = ok (t, h')) :
    HostMoves now h h' ∧ t = h'.now := by
  unfold Host.tick at ran
  obtain ⟨read, time, ran⟩ := Library.bind_ok_inv ran
  have le := call_time_le time
  split at ran
  · rename_i later
    have later : h.now.val < read.val := later
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨.to_clock (by omega) (by omega), rfl⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨.refl _, rfl⟩

theorem host_tick_then {a b c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : U64}
    (tick : Host.tick mem a now = ok (t, b)) (next : HostMoves t b c) : HostMoves now a c := by
  obtain ⟨first, rfl⟩ := host_tick_moves tick
  exact first.trans (next.at_time (by omega))

/-- A report of the link may change the most a payload may have. -/
theorem host_link_parameters_moves {l : fictionet_interface_packets.LinkParameters}
    (ran : Host.link_parameters mem h l = ok h') : HostMoves now { h with payload_max := h'.payload_max } h' := by
  walk ran h'
  unfold Host.link_parameters
  answer_steps <;> exact .same rfl rfl ⟨rfl, rfl⟩

end IpLayerMoves
