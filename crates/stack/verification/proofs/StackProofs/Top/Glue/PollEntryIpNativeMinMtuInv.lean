import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import IpLayer.Top.SameWay

/-! # Native IP minimum MTU (`68..65535`) separation from reassembly capacity (`EMTU_R ≥ 576`)

Separates the IPv4 link MTU floor (`68` without IPv6 addresses, RFC 791 section
3.2; `1280` with configured IPv6 addresses, RFC 8200 section 5) from IPv4
reassembly capacity (`EMTU_R = max 576 mtu ≤ data_max + 20`, RFC 1122 section
3.3.2) inside `RoutedConfigOk` and `IpNativeEvolvedInv`, and proves the
`68..65535` native `payload_limits`, `Host.link_parameters`, `IpPayloadFitsMtu`,
and `IpEgressMtu` bounds with no `576` premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: `RoutedConfigOk`, `IpNativeLiveBounds`, and `68..65535` native specs -/

section NativeConfig

theorem _root_.IpLayerTop.RoutedConfigOk.toConfigOk {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (h : RoutedConfigOk c e4 e6 g4 g6)
    (h576 : 576 ≤ c.mtu.val ∨ e6.held ≠ []) :
    ConfigOk c e4 e6 g4 g6 where
  mtu_ge := by
    have h1 := h.mtu_ge
    by_cases he : e6.held = []
    · simp only [he, ↓reduceIte] at h1 ⊢
      rcases h576 with hlo | hne
      · exact hlo
      · exact (hne he).elim
    · simp only [he, ↓reduceIte] at h1 ⊢
      exact h1
  mtu_le := h.mtu_le
  hop_limit_pos := h.hop_limit_pos
  reassembly_timeout_pos := h.reassembly_timeout_pos
  addrs4_ok := h.addrs4_ok
  addrs6_ok := h.addrs6_ok
  groups4_ok := h.groups4_ok
  groups6_ok := h.groups6_ok

theorem nativeConfigOk_mtu4_ge_68 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (h : RoutedConfigOk c e4 e6 g4 g6) :
    68 ≤ c.mtu.val ∧ c.mtu.val ≤ 65535 := by
  have h1 := h.mtu_ge; have h2 := h.mtu_le
  split at h1 <;> omega

theorem nativeConfigOk_mtu6_ge_1280 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (h : RoutedConfigOk c e4 e6 g4 g6) (hne : e6.held ≠ []) :
    1280 ≤ c.mtu.val ∧ (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := by
  have h1 := h.mtu_ge
  simp only [hne, ↓reduceIte] at h1
  exact ⟨h1, rfl⟩

/-- Native live IP bounds matching `IpLiveBounds` down to the native 68-byte
link MTU floor. -/
structure IpNativeLiveBounds {im : IpMemory} (ip : StackDriven.IpState im) : Prop where
  memLaws : MemLaws (ipMem im)
  v4Len : ip.host.v4_len.val ≤ 4
  v6Len : ip.host.v6_len.val ≤ 4
  routes4Len : ip.host.routes4_len.val ≤ 8
  routes6Len : ip.host.routes6_len.val ≤ 8
  sixLen : ip.host.six.len.val ≤ 8
  mtuGe : 68 ≤ ip.host.config.mtu.val
  mtuLe : ip.host.config.mtu.val ≤ 65535
  mtu6Ge : 68 ≤ IpLayerPmtu.hostMtu6 ip.host
  mtu6Le : IpLayerPmtu.hostMtu6 ip.host ≤ 65535
  icmpCountHalf : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max

theorem IpLiveBounds.toNativeOfFloor {im : IpMemory} {floor : Nat} {ip : StackDriven.IpState im}
    (h : IpLiveBounds ip floor) (floorBound : 68 ≤ floor) : IpNativeLiveBounds ip where
  memLaws := h.memLaws; v4Len := h.v4Len; v6Len := h.v6Len
  routes4Len := h.routes4Len; routes6Len := h.routes6Len; sixLen := h.sixLen
  mtuGe := floorBound.trans h.mtuGe
  mtuLe := h.mtuLe
  mtu6Ge := floorBound.trans h.mtu6Ge
  mtu6Le := h.mtu6Le
  icmpCountHalf := h.icmpCountHalf

theorem IpLiveBounds.toNative {im : IpMemory} {ip : StackDriven.IpState im}
    (h : IpLiveBounds ip) : IpNativeLiveBounds ip :=
  h.toNativeOfFloor (by decide)

/-- The configuration-specific fields are identical at the native floor. -/
theorem IpNativeLiveBounds.toLiveBounds {im : IpMemory} {ip : StackDriven.IpState im}
    (bound : IpNativeLiveBounds ip) : IpLiveBounds ip 68 :=
  ⟨bound.memLaws, bound.v4Len, bound.v6Len, bound.routes4Len, bound.routes6Len,
    bound.sixLen, bound.mtuGe, bound.mtuLe, bound.mtu6Ge, bound.mtu6Le, bound.icmpCountHalf⟩

/-- `IpPayloadFitsMtu` holds from `PayloadMax` down to the native 68-byte IPv4
link MTU floor (only `40 ≤ cfg.mtu.val` is needed for both headers). -/
theorem IpPayloadFitsMtu.of_ge_68 {im : IpMemory}
    {ip : StackDriven.IpState im} {cfg e4 e6 g4 g6 q}
    (cfgEq : ip.host.config.mtu = cfg.mtu) (floor : 68 ≤ cfg.mtu.val)
    (pmax : PayloadMax cfg e4 e6 g4 g6 ip q) :
    IpPayloadFitsMtu ip := by
  unfold IpPayloadFitsMtu
  rw [cfgEq, pmax.payload4, pmax.payload6]
  have low := pmax.mtu6_floor
  have cap := pmax.mtu6_le
  omega

/-- Payload limits over the native 68-byte to 65535-byte link MTU range. -/
theorem payload_limits_spec_ge_68 (mtu : Usize) (_hlo : 68 ≤ mtu.val) (hhi : mtu.val ≤ 65535) :
    payload_limits mtu ⦃ p => p.1.val = mtu.val - 20 ∧ p.2.val = mtu.val - 40 ⦄ :=
  poll_payload_limits_at_most_65535 mtu hhi

/-- `Host.link_parameters` specification over the entire native link MTU range
`68 ≤ h.config.mtu ≤ 65535`. -/
theorem host_link_parameters_spec_ge_68 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p : fictionet_interface_packets.LinkParameters)
    (minimum : 68 ≤ h.config.mtu.val) (maximum : h.config.mtu.val ≤ 65535) :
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
      · rename_i more; simp only [ceilingValue]; exact (Nat.min_eq_left (by scalar_tac)).symm
      · rename_i within; exact (Nat.min_eq_right (by scalar_tac)).symm
    have linkMin : 68 ≤ link.val := by rw [linkValue]; omega
    have linkMax : link.val ≤ 65535 := by rw [linkValue]; omega
    have nonzero : link ≠ 0#u32 := by intro zero; rw [zero] at linkMin; scalar_tac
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
      unfold Host.mtu6; simp only [nonzero, ↓reduceIte]
    rw [current, bind_ok]
    have currentVal : (UScalar.cast .Usize link : Usize).val = link.val := U32.cast_Usize_val_eq link
    obtain ⟨limits, hLim, hLimV⟩ := Library.ok_of_spec
      (payload_limits_spec_ge_68 (UScalar.cast .Usize link) (by rw [currentVal]; exact linkMin)
        (by rw [currentVal]; exact linkMax))
    rw [hLim, bind_ok]
    exact ⟨_, rfl, by rw [ite_eq_left valid]; exact ⟨linkValue, by rw [hLimV.2, currentVal], rfl⟩⟩
  · have rejected : ¬ (UScalar.cast .Usize p.link_mtu : Usize) ≥ v6.MTU_MIN := by
      change ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize p.link_mtu : Usize).val
      simpa only [minMtu, receivedCast] using valid
    rw [ite_eq_right rejected]
    exact ⟨h, rfl, by rw [ite_eq_right valid]⟩

end NativeConfig

/-! ## Section 2: `IpNativeEvolvedInv` separating link MTU (`68`) from `dataRoom` (`≥ 576`) -/

section NativeEvolvedInv

variable {im : IpMemory}

/-- Revised evolved IP state invariant matching `IpEvolvedInv` field-for-field
while replacing `ConfigOk` with `RoutedConfigOk` (`68 ≤ c.mtu.val ≤ 65535`
without IPv6 addresses, `1280 ≤ c.mtu.val ≤ 65535` with IPv6 addresses) and
retaining RFC 1122 section 3.3.2 reassembly capacity (`dataRoom : max 576 c.mtu.val
≤ s.reasm.data_max.val + 20`) verbatim. -/
structure IpNativeEvolvedInv
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State) : Prop where
  memLaws : MemLaws (ipMem im)
  /-- `c` is the configuration after the setter calls: the timeout stored is `c`'s. -/
  cfgEq : s.host.config = c
  /-- The RFC state's loopback setting is the configuration's. -/
  loopback : q.loopback = c.loopback
  /-- The RFC state's IPv4 default gateway is the configuration's. -/
  gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4
  /-- The RFC state's IPv4 reassembly timeout is the configuration's. -/
  timeout4 : q.timeout4 = c.reassembly_timeout_ms.val
  /-- The IPv4 reassembly timeout is at most half the clock range (`Ip::build` and
  `Ip::set_reassembly_timeout_ms` refuse more). -/
  timeoutHalf : c.reassembly_timeout_ms.val ≤ U64.max / 2
  cfgOk : RoutedConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, (ipMem im).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, (ipMem im).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6.held
  groups4Len : s.host.groups4_len.val ≤ 8
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6Len : s.host.groups6_len.val ≤ 8
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  redirGateway : s.host.redirect4_set = true →
    RoutedRedirect c e4 r4 s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_gw s.host.redirect4_router
  routeCache : IpConfiguredRouteCache c e6 r4 r6 s
  /-- The native slots are the open reassemblies, each with its own deadline and timeout. -/
  reasm : ∃ cfg : HostConfig, ReasmInv (ipMem im) cfg s.reasm q.reasm
  owed : Owes (ipMem im) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeData : s.host.icmp.size.val = s.reasm.data_max.val + 40
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ IpLayerSend.OwedHeader f.bytes
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : RoutedPaths c (redirOf s.host) s.host.redirect4_router q.paths
  ident4Key : s.host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key
  counts6 : IpLayerId6.Counts6 s.host.ident6 q.sent6Frag
  heldNone : q.held = none
  routes4Len : s.host.routes4_len.val ≤ 8
  routes4Take : triedRoutes4 s = r4
  routes6Len : s.host.routes6_len.val ≤ 8
  routes6Take : triedRoutes6 s = r6
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  agedLe : q.aged ≤ s.host.now.val
  slotsFrozen : q.slots = s.reasm.count.val
  ringFrozen : q.ring = s.host.icmp.most.val
  placesFrozen : s.host.icmp.count.val = q.ring + q.slots
  /-- The ring has a place, so a full one owes a message. -/
  ringPos : 0 < q.ring
  waits : q.taken ≤ q.slots
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20 ∧
    (1280 ≤ c.mtu.val → 1460 ≤ s.reasm.data_max.val)
  reassemblyData4 : q.reassembly_data4 = some s.reasm.data_max.val
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  v4Live : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ q.reasm → r.abandoned = false
  pmtu : Pmtu6Related (ipMem im) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  pmtu4 : Pmtu4Related (ipMem im) s.host q.aged q.pmtu4
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  sixLen : s.host.six.len.val ≤ 8
  six : ConfiguredSix s.host.six e6 c.gateway6 (min 4 s.host.address_limits.2.val) q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

theorem IpNativeEvolvedInv.mtuEq {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.mtu = c.mtu := by rw [h.cfgEq]

/-- A ring slot holds a frame of the link MTU. -/
theorem IpNativeEvolvedInv.icmpSizeMtu {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) : c.mtu.val ≤ s.host.icmp.size.val :=
  IpLayerSend.mtu_le_place h.cfgOk.mtu_le h.dataRoom.1 h.icmpSizeData

/-- Each message owed can leave in its turn. -/
theorem IpNativeEvolvedInv.owedFits {c c₀ : Config} {e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) (mtu : c.mtu = c₀.mtu) :
    IpLayerTop.OwedFits c₀ q.owed :=
  ⟨fun f member => mtu ▸ ⟨(h.owedWire f member).1, (h.owedWire f member).2.1⟩, h.owed.sameWay⟩

theorem IpNativeEvolvedInv.expiryEq {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.path_mtu_expiry_ms = c.path_mtu_expiry_ms := by rw [h.cfgEq]

theorem IpEvolvedInv.toNative {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q :=
  { h with cfgOk := h.cfgOk.routed }

theorem IpNativeEvolvedInv.toEvolved {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q)
    (h576 : 576 ≤ c.mtu.val ∨ e6.held ≠ []) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q :=
  { h with cfgOk := h.cfgOk.toConfigOk h576 }

theorem IpNativeEvolvedInv.nativeBounds {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeLiveBounds s := by
  have hv4 : s.host.v4_len.val ≤ 4 := by
    obtain ⟨s4, hs4, hle, _⟩ := h.addr4
    have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hv6 : s.host.v6_len.val ≤ 4 := by
    obtain ⟨s6, hs6, hle, _⟩ := h.addr6
    have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  obtain ⟨hMtuLo, hMtuHi⟩ := nativeConfigOk_mtu4_ge_68 h.cfgOk
  have hMtu6Lo : 68 ≤ IpLayerPmtu.hostMtu6 s.host := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_floor; omega
  have hMtu6Hi : IpLayerPmtu.hostMtu6 s.host ≤ 65535 := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_le; omega
  exact ⟨h.memLaws, hv4, hv6, h.routes4Len, h.routes6Len, h.sixLen,
    by rw [h.mtuEq]; exact hMtuLo, by rw [h.mtuEq]; exact hMtuHi,
    hMtu6Lo, hMtu6Hi, h.icmpCountHalf⟩

/-- Unconditional RFC 1122 section 3.3.2 reassembly capacity readback from
`IpNativeEvolvedInv`: `data_max + 20 ≥ max 576 c.mtu.val`. -/
theorem IpNativeEvolvedInv.data_room_576 {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    max 576 c.mtu.val ≤ s.reasm.data_max.val + 20 := by
  have hr := h.dataRoom.1
  have hle := h.cfgOk.mtu_le
  unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf ipv4MinReassembly at hr
  dsimp only at hr
  omega

/-- Unconditional native egress MTU & payload bounds from `IpNativeEvolvedInv`
(no `576 ≤ mtu` premise). -/
theorem IpEgressMtu.of_nativeInv {mtu : Usize} {ip : StackDriven.IpState im}
    {c e4 e6 r4 r6 g4 g6 q}
    (live : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 ip q)
    (fixed : ip.host.config.mtu = mtu) :
    IpEgressMtu mtu ip := by
  have floor := (nativeConfigOk_mtu4_ge_68 live.cfgOk).1
  refine ⟨fixed, ?_, IpPayloadFitsMtu.of_ge_68 live.mtuEq floor live.pmax⟩
  rw [← fixed, live.mtuEq, ← live.pmax.mtu6_eq]
  exact live.pmax.mtu6_le

end NativeEvolvedInv

#print axioms nativeConfigOk_mtu4_ge_68
#print axioms nativeConfigOk_mtu6_ge_1280
#print axioms IpLiveBounds.toNative
#print axioms IpPayloadFitsMtu.of_ge_68
#print axioms payload_limits_spec_ge_68
#print axioms host_link_parameters_spec_ge_68
#print axioms IpEvolvedInv.toNative
#print axioms IpNativeEvolvedInv.toEvolved
#print axioms IpNativeEvolvedInv.nativeBounds
#print axioms IpNativeEvolvedInv.data_room_576
#print axioms IpEgressMtu.of_nativeInv

end StackGlue.Poll
