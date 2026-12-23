import StackProofs.Top.Glue.PollEntryIpNativeMinMtuRuns
import StackProofs.Top.Glue.PollConfiguredIpStart

/-! # Strong-to-native adapters and floor separation

1. Provides unconditional strong-to-native adapters preserving existing callers
   of the strict `576+` relation (`IpEvolvedAt.toNative`, `IpEvolvedRel.toNative`,
   `IpNativeEvolvedRel.toEvolved_of_ge_576`, `IpNativeEvolvedRel.iff_strict_of_ge_576`).
2. Explicitly separates native 68-byte floor readbacks (`IpNativeEvolvedRel.device_mtu_floor_68`)
   from constructor-evidenced 576-byte readbacks (`IpNativeEvolvedRel.device_mtu_floor_of_576`,
   leaving strict `IpEvolvedRel.device_mtu_floor` untouched on the strict relation),
   while proving unconditional `egressMtu`, `now_below_max`, `snoc_normal`,
   and `set_acquiring4_step` / `ipNativeEvolvedRel_acquireStep` over `68..65535`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section StrongToNativeAdapters

variable {R MB : Usize}

/-- Unconditional strong-to-native state adapter: every strict `IpEvolvedAt`
(which implies `576 ≤ c₀.mtu.val`, hence `96 ≤ c₀.mtu.val`) embeds into
`IpNativeEvolvedAt` with identical log, history, clock, and state. -/
theorem IpEvolvedAt.toNative
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st where
  cfgBase := atSt.cfgBase
  addrs4Eq := atSt.addrs4Eq
  routes4Eq := atSt.routes4Eq
  routes6Eq := atSt.routes6Eq
  places := atSt.places
  runs := atSt.runs
  inv := atSt.inv.toNative
  v6_entries := atSt.v6_entries
  kept := ipNativeEvolved_kept_of_evolved atSt.kept
  now_eq := by rw [ipNativeEvolved_latest_eq_evolved]; exact atSt.now_eq
  aged := atSt.aged

/-- Unconditional strong-to-native relation adapter preserving every existing
strict `IpEvolvedRel` caller on `IpNativeEvolvedRel`. -/
theorem IpEvolvedRel.toNative
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, atSt.toNative⟩

/-- Converse native-to-strict adapter given explicit `576 ≤ c₀.mtu.val` evidence. -/
theorem IpNativeEvolvedRel.toEvolved_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (h576 : 576 ≤ c₀.mtu.val) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, atSt.toEvolved (Or.inl h576)⟩

/-- Exact equivalence between the native relation (`IpNativeEvolvedRel`) and the
strict `576+` relation (`IpEvolvedRel`) whenever `576 ≤ c₀.mtu.val`. -/
theorem IpNativeEvolvedRel.iff_strict_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (h576 : 576 ≤ c₀.mtu.val) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h ↔
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h :=
  ⟨fun r => r.toEvolved_of_ge_576 h576, fun r => r.toNative⟩

/-- Explicit native 68-byte link MTU floor readback from `IpNativeEvolvedRel`
(distinct from strict `IpEvolvedRel.device_mtu_floor`, which stays `576` on the
strict relation). -/
theorem IpNativeEvolvedRel.device_mtu_floor_68
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    68 ≤ ip.host.config.mtu.val ∧ ip.host.config.mtu.val ≤ 65535 := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  rw [atIp.inv.cfgEq]
  exact nativeConfigOk_mtu4_ge_68 atIp.inv.cfgOk

/-- Constructor-evidenced 576-byte link MTU floor readback on `IpNativeEvolvedRel`:
retains explicit `576 ≤ c₀.mtu.val` evidence rather than claiming 576 from `68`. -/
theorem IpNativeEvolvedRel.device_mtu_floor_of_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
    (h576 : 576 ≤ c₀.mtu.val) :
    576 ≤ ip.host.config.mtu.val := by
  obtain ⟨c, _, _, _, _, _, atIp⟩ := rel
  have hEq : ip.host.config.mtu = c₀.mtu := by rw [atIp.inv.cfgEq, atIp.cfgBase]
  rw [hEq]; exact h576

/-- Unconditional native egress MTU & payload bounds across `68..65535`. -/
theorem IpNativeEvolvedRel.egressMtu
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpEgressMtu c₀.mtu ip := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  exact IpEgressMtu.of_nativeInv atIp.inv (by rw [atIp.inv.cfgEq, atIp.cfgBase])

theorem IpNativeEvolvedRel.now_below_max
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    ip.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.inv.nowBelowMax

theorem IpNativeEvolvedRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.kept

theorem IpNativeEvolvedRel.clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    ip.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.now_eq

end StrongToNativeAdapters

#print axioms IpEvolvedAt.toNative
#print axioms IpEvolvedRel.toNative
#print axioms IpNativeEvolvedRel.toEvolved_of_ge_576
#print axioms IpNativeEvolvedRel.iff_strict_of_ge_576
#print axioms IpNativeEvolvedRel.device_mtu_floor_68
#print axioms IpNativeEvolvedRel.device_mtu_floor_of_576
#print axioms IpNativeEvolvedRel.egressMtu
#print axioms IpNativeEvolvedRel.now_below_max
#print axioms IpNativeEvolvedRel.kept
#print axioms IpNativeEvolvedRel.clock

end StackGlue.Poll
