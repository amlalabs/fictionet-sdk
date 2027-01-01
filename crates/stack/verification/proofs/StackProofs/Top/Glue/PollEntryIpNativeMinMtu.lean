import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Lemmas.IpLessons
import StackProofs.Top.Glue.PollIpIdle
import IpLayer.Top.Form.EvolvedStep

/-! # Native 68-byte IP evolved RFC and `InterfaceOf.new` startup

Completes the proof-side alignment between native `InterfaceOf::new` (`68 ≤ mtu ≤ 65535`)
and the evolved IP RFC model:
1. Defines `ipNativeEvolvedRfc` over IP's `IpEvolvedStep`
   (`IpLayer.Top.Form.EvolvedStep`), and shows that it is `ipEvolvedRfc`;
2. Establishes `ipNativeEvolvedRel_start_of_iface_new` directly from `InterfaceOf.new`
   with zero caller MTU guard across all media, recovering `IpEvolvedRel` whenever
   `576 ≤ s.cx.device_ip_mtu.val`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

/-! ## Section 1: `IpEvolvedStep` and `ipNativeEvolvedRfc` -/

section NativeEvolvedRfc

abbrev IpNativeEvolvedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpEvolvedStep c₀) l st

def NativeEvolvedOnTimeLog (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (log : List IpEvolvedEv) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post →
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ pre st →
    ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t

/-- Native-MTU evolved IP host RFC over `RfcFormIpReading.ipReading`, reusing
the exact `IpEvolvedState`, `IpEvolvedEv`, initial state, and boundary readings
of `ipEvolvedRfc`. -/
def ipNativeEvolvedRfc (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) :
    Machines.Rfc IpEvolvedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := Machines.Rfc.ofSteps
    (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (IpEvolvedStep c₀)
    (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    (ipEvolvedBelow c₀) (ipEvolvedAbove c₀) (ipEvolvedUp c₀) (ipEvolvedDown c₀) (ipEvolvedTime c₀)
  { base with
    Finished := fun log => base.Finished log ∧ NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ log
    controlOnly := fun log b => ∀ st, IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ log st →
      Whole.controlOnly (st.hostConfig c₀) [] b }

/-- RFC equality at every MTU: `ipNativeEvolvedRfc` and
`ipEvolvedRfc` are identical `Machines.Rfc` objects (same `Allowed`, `Finished`,
`controlOnly`, and boundary readings). -/
theorem ipNativeEvolvedRfc_eq_evolved
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} :
    ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀ = ipEvolvedRfc c₀ e4₀ g4 g6 six₀ := rfl

end NativeEvolvedRfc

/-! ## Section 2: `IpNativeEvolvedAt`, `IpNativeEvolvedRel`, and `InterfaceOf.new` startup -/

section NativeEvolvedRelation

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- State-level relation between a native `IpState` and an `IpEvolvedState`
running under `ipNativeEvolvedRfc` over the entire native `68..65535` MTU range. -/
structure IpNativeEvolvedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState im) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.tried4 = r4
  routes6Eq : st.tried6 = r6
  places : IpPlaces six₀ s
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

macro_rules
  | `(tactic| ip_places) => `(tactic| exact (IpNativeEvolvedAt.places (by assumption)).kept (by keeps_places))

/-- Public native-MTU evolved IP relation covering all native `68..65535` links. -/
def IpNativeEvolvedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState im) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

/-- Above `576` bytes (or whenever IPv6 addresses are configured, hence `1280 ≤ mtu`),
every `IpNativeEvolvedAt` immediately recovers full `IpEvolvedAt`. -/
theorem IpNativeEvolvedAt.toEvolved
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val ∨ e6.held ≠ []) :
    IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st := by
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have h576c : 576 ≤ c.mtu.val ∨ e6.held ≠ [] := by
    rcases h576 with hlo | hne
    · exact Or.inl (by rw [hMtu]; exact hlo)
    · exact Or.inr hne
  exact { atSt with
    places := atSt.places.kept (by keeps_places)
    inv := atSt.inv.toEvolved h576c
    kept := by rw [← ipNativeEvolvedRfc_eq_evolved]; exact atSt.kept
    now_eq := by rw [← ipNativeEvolvedRfc_eq_evolved]; exact atSt.now_eq }

/-- **Unconditional `InterfaceOf::new` startup into `IpNativeEvolvedRel`** with
zero caller MTU guard across all supported media (IPv6-capable Ethernet,
IPv6-disabled Ethernet, and Bare IP):
* derives `68 ≤ s.cx.device_ip_mtu.val ≤ 65535` and `max 576 mtu ≤ data_max + 20`;
* establishes `IpNativeEvolvedAt`, `IpNativeEvolvedRel`, `IpPayloadFitsMtu`, and
  `IpEgressMtu` at the empty log `[]` and empty history `[]`;
* automatically recovers full `IpEvolvedRel` whenever `576 ≤ s.cx.device_ip_mtu.val`. -/
theorem ipNativeEvolvedRel_start_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : fictionet_core.Time) (s : ifaceOn! lm im)
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback ipv4Ids.seed
      let six₀ := publicInitialSix
      let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.most.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀.table with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
      IpNativeEvolvedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] ∧
      (576 ≤ s.cx.device_ip_mtu.val →
        IpEvolvedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] []) := by
  obtain ⟨mtu, loopback, hMtuVal, h68, hHi, hRoom, hNow, hIcmpPos, hSlotsPos, hPay, hEgress,
      hInv, hV6, _⟩ :=
    ip_native_evolved_inv_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s hNew
  let cfg := initStackIpConfig mtu loopback ipv4Ids.seed
  let six₀ := publicInitialSix
  let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.most.val
    s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
    (some s.stack.ip.reasm.data_max.val) six₀.table with
    loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
  let st₀ : IpEvolvedState := ⟨cfg.any_ip, [], [], [], cfg.reassembly_timeout_ms, cfg.gateway4, [], [], 0, [], 0, six₀.places, q₀⟩
  have hInitQ : Whole.State.Initial q₀ :=
    initialWholeState_initial (pmtu4 := s.stack.ip.host.path_mtu_entries.1.val)
      (pmtu6 := s.stack.ip.host.path_mtu_entries.2.val) (arenaData4 := some s.stack.ip.reasm.data_max.val)
      (six := six₀.table) hSlotsPos hIcmpPos
  have slots : s.stack.ip.reasm.count.val = 4 := congrArg UScalar.val
    (iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew).ip_slots
  have hStart : ipEvolvedStart cfg [] [] [] six₀ (fun q => q = q₀) st₀ :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hInitQ, ⟨rfl, rfl, rfl, rfl, slots⟩, rfl⟩
  have hAt : IpNativeEvolvedAt cfg [] [] [] six₀ (fun q => q = q₀) cfg [] ⟨[], [], []⟩ [] []
      s.stack.ip [] [] st₀ := {
    cfgBase := rfl, addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl, places := ⟨iface_new_table_limits hNew, rfl⟩
    runs := .nil hStart
    inv := hInv
    v6_entries := hV6
    kept := ⟨⟨st₀, .nil (ipEvolvedStart_any hStart)⟩, rfl, rfl, .nil, .nil⟩
    now_eq := by rw [hNow]; rfl
    aged := by rw [hNow]; rfl }
  refine ⟨mtu, loopback, hMtuVal, h68, hHi, hRoom, hPay, hEgress,
    ⟨cfg, [], ⟨[], [], []⟩, [], [], st₀, hAt⟩, fun h576 => ?_⟩
  exact ⟨cfg, [], ⟨[], [], []⟩, [], [], st₀,
    hAt.toEvolved (Or.inl (by show 576 ≤ mtu.val; rw [← hMtuVal]; exact h576))⟩

end NativeEvolvedRelation

#print axioms ipNativeEvolvedRfc_eq_evolved
#print axioms IpNativeEvolvedAt.toEvolved
#print axioms ipNativeEvolvedRel_start_of_iface_new

end StackGlue.Poll
