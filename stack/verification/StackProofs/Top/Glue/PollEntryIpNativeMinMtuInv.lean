import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import StackProofs.Top.Glue.PollEntryIpTimes

/-! # Native IP minimum MTU (`68..65535`) separation from reassembly capacity (`EMTU_R ≥ 576`)

Separates the IPv4 link MTU floor (`68` without IPv6 addresses, RFC 791 section
3.2; `1280` with configured IPv6 addresses, RFC 8200 section 5) from IPv4
reassembly capacity (`EMTU_R = max 576 mtu ≤ data_max + 20`, RFC 1122 section
3.3.2) inside `NativeConfigOk` and `IpNativeEvolvedInv`, and proves the
`68..65535` native `payload_limits`, `Host.link_parameters`, `IpPayloadFitsMtu`,
and `IpEgressMtu` bounds with no `576` premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: `NativeConfigOk`, `IpNativeLiveBounds`, and `68..65535` native specs -/

section NativeConfig

/-- Configuration facts established by native `Stack::new` / `Ip::new` and
preserved across `Stack::configure`:
* IPv4 link MTU `68 ≤ c.mtu.val ≤ 65535` (RFC 791 section 3.2) when `e6 = []`,
  and `1280 ≤ c.mtu.val ≤ 65535` (RFC 8200 section 5) whenever IPv6 addresses
  are configured (`e6 ≠ []`);
* all other `ConfigOk` address, group, hop-limit, timeout, and `any_ip` laws
  unchanged. -/
structure NativeConfigOk
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) : Prop where
  mtu_ge : (if e6 = [] then 68 else 1280) ≤ c.mtu.val
  mtu_le : c.mtu.val ≤ 65535
  hop_limit_pos : 0 < c.hop_limit.val
  reassembly_timeout_pos : 0 < c.reassembly_timeout_ms.val
  addrs4_ok : ∀ e ∈ e4, Addr4Ok e4 e
  addrs6_ok : ∀ e ∈ e6, e.«prefix».val ≤ 128 ∧
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  groups4_ok : ∀ g ∈ g4, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32
  groups6_ok : ∀ g ∈ g6, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧ g ≠ mld.ALL_NODES

theorem configOk_toNative {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (h : ConfigOk c e4 e6 g4 g6) :
    NativeConfigOk c e4 e6 g4 g6 where
  mtu_ge := by have h1 := h.mtu_ge; split at h1 <;> split <;> omega
  mtu_le := h.mtu_le
  hop_limit_pos := h.hop_limit_pos
  reassembly_timeout_pos := h.reassembly_timeout_pos
  addrs4_ok := h.addrs4_ok
  addrs6_ok := h.addrs6_ok
  groups4_ok := h.groups4_ok
  groups6_ok := h.groups6_ok

theorem NativeConfigOk.toConfigOk {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (h : NativeConfigOk c e4 e6 g4 g6)
    (h576 : 576 ≤ c.mtu.val ∨ e6 ≠ []) :
    ConfigOk c e4 e6 g4 g6 where
  mtu_ge := by
    have h1 := h.mtu_ge
    by_cases he : e6 = []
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

theorem nativeConfigOk_mtu4_ge_68 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (h : NativeConfigOk c e4 e6 g4 g6) :
    68 ≤ c.mtu.val ∧ c.mtu.val ≤ 65535 := by
  have h1 := h.mtu_ge; have h2 := h.mtu_le
  split at h1 <;> omega

theorem nativeConfigOk_mtu6_ge_1280 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (h : NativeConfigOk c e4 e6 g4 g6) (hne : e6 ≠ []) :
    1280 ≤ c.mtu.val ∧ (hostOf c e4 e6 g4 g6).mtu6 = c.mtu.val := by
  have h1 := h.mtu_ge
  simp only [hne, ↓reduceIte] at h1
  exact ⟨h1, rfl⟩

/-- Native live IP bounds matching `IpLiveBounds` down to the native 68-byte
link MTU floor. -/
structure IpNativeLiveBounds {R MB : Usize} (ip : StackDriven.IpState R MB) : Prop where
  memLaws : MemLaws (ipMem R MB)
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

theorem IpLiveBounds.toNativeOfFloor {R MB : Usize} {floor : Nat} {ip : StackDriven.IpState R MB}
    (h : IpLiveBounds ip floor) (floorBound : 68 ≤ floor) : IpNativeLiveBounds ip where
  memLaws := h.memLaws; v4Len := h.v4Len; v6Len := h.v6Len
  routes4Len := h.routes4Len; routes6Len := h.routes6Len; sixLen := h.sixLen
  mtuGe := floorBound.trans h.mtuGe
  mtuLe := h.mtuLe
  mtu6Ge := floorBound.trans h.mtu6Ge
  mtu6Le := h.mtu6Le
  icmpCountHalf := h.icmpCountHalf

theorem IpLiveBounds.toNative {R MB : Usize} {ip : StackDriven.IpState R MB}
    (h : IpLiveBounds ip) : IpNativeLiveBounds ip :=
  h.toNativeOfFloor (by decide)

/-- The configuration-specific fields are identical at the native floor. -/
theorem IpNativeLiveBounds.toLiveBounds {R MB : Usize} {ip : StackDriven.IpState R MB}
    (bound : IpNativeLiveBounds ip) : IpLiveBounds ip 68 :=
  ⟨bound.memLaws, bound.v4Len, bound.v6Len, bound.routes4Len, bound.routes6Len,
    bound.sixLen, bound.mtuGe, bound.mtuLe, bound.mtu6Ge, bound.mtu6Le, bound.icmpCountHalf⟩

/-- `IpPayloadFitsMtu` holds from `PayloadMax` down to the native 68-byte IPv4
link MTU floor (only `40 ≤ cfg.mtu.val` is needed for both headers). -/
theorem IpPayloadFitsMtu.of_ge_68 {R MB : Usize}
    {ip : StackDriven.IpState R MB} {cfg e4 e6 g4 g6 q}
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

variable {R MB : Usize}

/-- Revised evolved IP state invariant matching `IpEvolvedInv` field-for-field
while replacing `ConfigOk` with `NativeConfigOk` (`68 ≤ c.mtu.val ≤ 65535`
without IPv6 addresses, `1280 ≤ c.mtu.val ≤ 65535` with IPv6 addresses) and
retaining RFC 1122 section 3.3.2 reassembly capacity (`dataRoom : max 576 c.mtu.val
≤ s.reasm.data_max.val + 20`) verbatim. -/
structure IpNativeEvolvedInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (times : IpTimes := .steady c) : Prop where
  memLaws : MemLaws (ipMem R MB)
  stored : s.host.config = { c with reassembly_timeout_ms := times.stored }
  within : times.Within c
  cfgOk : NativeConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  groups4Len : s.host.groups4_len.val ≤ 8
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6Len : s.host.groups6_len.val ≤ 8
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  redirGateway : s.host.redirect4_set = true → bcastHop4 e4 s.host.redirect4_gw = false
  routeCache : IpConfiguredRouteCache c e6 r4 r6 s
  slots : times.Slots (ipMem R MB) s.reasm q.reasm
  owed : Owes (ipMem R MB) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeMtu : c.mtu.val ≤ s.host.icmp.size.val
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : ConfiguredPaths c (redirOf s.host) q.paths
  ident4Valid : IpLayerId4.Valid s.host.ident4
  ident4Clock : IpLayerId4.TableAt s.host.ident4 s.host.now.val (hostOf c e4 e6 g4 g6).mdl times.longestHold
  ident4Deadline : s.host.ident4_wake.val ≤ s.host.now.val + times.longestHold
  sent4Ids : Ipv4IdHistory (hostOf c e4 e6 g4 g6).mdl s.host.now.val
    (IpLayerId4.windows s.host.ident4) q.sent4
  heldNone : q.held = none
  routes4Len : s.host.routes4_len.val ≤ 8
  routes4Take : liveRoutes4 s = r4
  routes6Len : s.host.routes6_len.val ≤ 8
  routes6Take : liveRoutes6 s = r6
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  agedLe : q.aged ≤ s.host.now.val
  slotsFrozen : q.slots = s.reasm.count.val
  ringFrozen : q.ring = s.host.icmp.count.val
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20
  reassemblyData4 : q.reassembly_data4 = some s.reasm.data_max.val
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  v4Live : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ q.reasm → r.abandoned = false
  pmtu : Pmtu6Related (ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  pmtu4 : Pmtu4Related (ipMem R MB) s.host q.aged q.pmtu4
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  sixLen : s.host.six.len.val ≤ 8
  six : ConfiguredSix s.host.six e6 c.gateway6 (min 4 s.host.address_limits.2.val) q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

/-- With no setter call the stored configuration is the one the settings name. -/
theorem IpNativeEvolvedInv.cfgEq {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) : s.host.config = c := h.stored

/-- A setter call of the timeout changes nothing else of the configuration. -/
theorem IpNativeEvolvedInv.mtuEq {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.mtu = c.mtu := by rw [h.stored]

theorem IpNativeEvolvedInv.expiryEq {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.path_mtu_expiry_ms = c.path_mtu_expiry_ms := by rw [h.stored]

/-- Then the open reassemblies go by the configured timeouts. -/
theorem IpNativeEvolvedInv.reasm {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    ∃ reasmCfg : HostConfig, (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
      FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧ ReasmInv (ipMem R MB) reasmCfg s.reasm q.reasm := by
  obtain ⟨cfg, same, inv⟩ := IpTimes.slots_steady.mp h.slots
  exact ⟨cfg, fun k => (same k).trans (by cases k <;> rfl), inv⟩

theorem IpEvolvedInv.toNative {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q where
  memLaws := h.memLaws; stored := h.stored; within := h.within
  cfgOk := configOk_toNative h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := h.redirGateway
  routeCache := h.routeCache; slots := h.slots
  owed := h.owed
  icmpCountHalf := h.icmpCountHalf; icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := h.owedWire; limit := h.limit; limit4 := h.limit4
  limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax; paths := h.paths
  ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock; ident4Deadline := h.ident4Deadline
  sent4Ids := h.sent4Ids; heldNone := h.heldNone
  routes4Len := h.routes4Len; routes4Take := h.routes4Take
  routes6Len := h.routes6Len; routes6Take := h.routes6Take
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixValid; holdNone := h.holdNone

theorem IpNativeEvolvedInv.toEvolved {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (h576 : 576 ≤ c.mtu.val ∨ e6 ≠ []) :
    IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q where
  memLaws := h.memLaws; within := h.within; stored := h.stored; cfgOk := h.cfgOk.toConfigOk h576; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := h.redirGateway
  routeCache := h.routeCache; slots := h.slots; owed := h.owed
  icmpCountHalf := h.icmpCountHalf; icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := h.owedWire; limit := h.limit; limit4 := h.limit4
  limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax; paths := h.paths
  ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock; ident4Deadline := h.ident4Deadline
  sent4Ids := h.sent4Ids; heldNone := h.heldNone
  routes4Len := h.routes4Len; routes4Take := h.routes4Take
  routes6Len := h.routes6Len; routes6Take := h.routes6Take
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixValid; holdNone := h.holdNone

theorem IpNativeEvolvedInv.nativeBounds {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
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
theorem IpNativeEvolvedInv.data_room_576 {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    max 576 c.mtu.val ≤ s.reasm.data_max.val + 20 := by
  have hr := h.dataRoom
  have hle := h.cfgOk.mtu_le
  unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf ipv4MinReassembly at hr
  dsimp only at hr
  omega

/-- Unconditional native egress MTU & payload bounds from `IpNativeEvolvedInv`
(no `576 ≤ mtu` premise). -/
theorem IpEgressMtu.of_nativeInv {mtu : Usize} {ip : StackDriven.IpState R MB}
    {times : IpTimes} {c e4 e6 r4 r6 g4 g6 q}
    (live : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 ip q)
    (fixed : ip.host.config.mtu = mtu) :
    IpEgressMtu mtu ip := by
  have floor := (nativeConfigOk_mtu4_ge_68 live.cfgOk).1
  refine ⟨fixed, ?_, IpPayloadFitsMtu.of_ge_68 live.mtuEq floor live.pmax⟩
  rw [← fixed, live.mtuEq, ← live.pmax.mtu6_eq]
  exact live.pmax.mtu6_le

end NativeEvolvedInv

#print axioms configOk_toNative
#print axioms NativeConfigOk.toConfigOk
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
