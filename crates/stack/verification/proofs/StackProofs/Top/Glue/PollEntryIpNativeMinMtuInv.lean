import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import IpLayer.Top.Routed.Inv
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

theorem nativeConfigOk_mtu4_ge_68 {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} (h : RoutedConfigOk c e4 e6 g4 g6) :
    68 ≤ c.mtu.val ∧ c.mtu.val ≤ 65535 := by
  have h1 := h.mtu_ge; have h2 := h.mtu_le
  split at h1 <;> omega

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

/-- The configuration-specific fields are identical at the native floor. -/
theorem IpNativeLiveBounds.toLiveBounds {im : IpMemory} {ip : StackDriven.IpState im}
    (bound : IpNativeLiveBounds ip) : IpLiveBounds ip 68 :=
  ⟨bound.memLaws, bound.v4Len, bound.v6Len, bound.routes4Len, bound.routes6Len,
    bound.sixLen, bound.mtuGe, bound.mtuLe, bound.mtu6Ge, bound.mtu6Le⟩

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

end NativeConfig

/-! ## Section 2: `IpNativeEvolvedInv` separating link MTU (`68`) from `dataRoom` (`≥ 576`) -/

section NativeEvolvedInv

variable {im : IpMemory}

/-- The state of IP and that of the rules agree, for a link MTU from 68 (from 1,280 with IPv6 addresses) to 65,535: IP's own
`RoutedInv` on the stack's memory, with the IPv6 addresses held the first of those assigned. -/
structure IpNativeEvolvedInv
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State) : Prop
    extends routed : RoutedInv (ipMem im) c e4 e6 r4 r6 g4 g6 s q where
  of_routed ::
  held_assigned : q.six.held = q.six.assigned.take (min 4 s.host.address_limits.2.val)

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State}

theorem IpNativeEvolvedInv.routes4_tried (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : triedRoutes4 s = r4 := by
  obtain ⟨_, read, _, tried⟩ := inv.routes4Take
  cases Library.ok_inj read
  simpa [triedRoutes4, liveRoutes4] using tried

theorem IpNativeEvolvedInv.routes6_tried (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : triedRoutes6 s = r6 := by
  obtain ⟨_, read, _, tried⟩ := inv.routes6Take
  cases Library.ok_inj read
  simpa [triedRoutes6, liveRoutes6] using tried

theorem IpNativeEvolvedInv.routes4_len (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : s.host.routes4_len.val ≤ 8 := by
  obtain ⟨_, read, fits, _⟩ := inv.routes4Take
  cases Library.ok_inj read
  simpa using fits

theorem IpNativeEvolvedInv.routes6_len (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : s.host.routes6_len.val ≤ 8 := by
  obtain ⟨_, read, fits, _⟩ := inv.routes6Take
  cases Library.ok_inj read
  simpa using fits

theorem IpNativeEvolvedInv.mtuEq {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.mtu = c.mtu := by rw [h.cfgEq]

/-- Each message owed can leave in its turn. -/
theorem IpNativeEvolvedInv.owedFits {c c₀ : Config} {e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) (mtu : c.mtu = c₀.mtu) :
    IpLayerTop.OwedFits c₀ q.owed :=
  ⟨fun f member => mtu ▸ ⟨(h.owedWire f member).1, (h.owedWire f member).2.1⟩, h.owed.sameWay⟩

theorem IpNativeEvolvedInv.expiryEq {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpNativeEvolvedInv (im := im) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.path_mtu_expiry_ms = c.path_mtu_expiry_ms := by rw [h.cfgEq]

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
  exact ⟨h.memLaws, hv4, hv6, h.routes4_len, h.routes6_len, h.sixLen,
    by rw [h.mtuEq]; exact hMtuLo, by rw [h.mtuEq]; exact hMtuHi,
    hMtu6Lo, hMtu6Hi⟩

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
#print axioms IpPayloadFitsMtu.of_ge_68
#print axioms IpNativeEvolvedInv.nativeBounds
#print axioms IpNativeEvolvedInv.data_room_576
#print axioms IpEgressMtu.of_nativeInv

end StackGlue.Poll
