import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuOps

/-! # Native 68-byte IP evolved RFC, `v4.send` `68..95` quote silence, and `InterfaceOf.new` startup

Completes the proof-side alignment between native `InterfaceOf::new` (`68 ≤ mtu ≤ 65535`)
and the evolved IP RFC model:
1. Binds the exact `68..95` atomic ICMPv4 reassembly-timeout quote silence disjunct
   (`Expire4NativeSilence`) directly to translated `fictionet_layer_ip.v4.send`
   (`layers/ip/src/v4.rs:746`) and existing permitted RFC 792/1122 behavior;
2. Defines `IpNativeEvolvedStep` and `ipNativeEvolvedRfc` over the existing
   `IpEvolvedState` and `IpEvolvedEv` (zero new event alphabet or state type);
3. Proves independent high-MTU equivalence (`96 ≤ c₀.mtu.val → IpNativeEvolvedStep ↔ IpEvolvedStep`,
   lifted to runs and full RFC equality `ipNativeEvolvedRfc = ipEvolvedRfc`);
4. Establishes `ipNativeEvolvedRel_start_of_iface_new` directly from `InterfaceOf.new`
   with zero caller MTU guard across all media, recovering `IpEvolvedRel` whenever
   `576 ≤ s.cx.device_ip_mtu.val`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Exact `68..95` native `v4.send` quote-silence binding and RFC 792/1122 link -/

section NativeV4TimeoutSilence

/-- Exact native `v4.send` silent-drop check (`layers/ip/src/v4.rs:746`):
whenever an atomic (unfragmented) ICMPv4 packet of length `28 + data.length`
exceeds `host.config.mtu`, `v4.send` leaves `host` completely unchanged and
queues no ICMP frame. -/
theorem v4_send_drops_oversize_quote {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ends : U32 × U32) (message : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (hFit : 28 + data.length ≤ Usize.max)
    (hOver : host.config.mtu.val < 28 + data.length) :
    v4.send mem host ends message data = ok host := by
  rcases ends with ⟨from_, to_⟩
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := (20#usize : Usize)) (y := 8#usize) (by scalar_tac))
  have hi28 : i.val = 28 := by simpa using hiv
  obtain ⟨len, hlen, hlenv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := i) (y := Slice.len data) (by
      have hdl : (Slice.len data).val = data.length := rfl
      omega))
  have hlenEq : len.val = 28 + data.length := by
    have hdl : (Slice.len data).val = data.length := rfl
    omega
  have hgt : len > host.config.mtu := by
    show host.config.mtu.val < len.val; omega
  have h28 : v4.HEADER + 8#usize = ok i := by rw [IpEffect.v4_HEADER_eq]; exact hi
  unfold v4.send
  change Std.bind (v4.HEADER + 8#usize) (fun x => Std.bind (x + Slice.len data)
    (fun length => if length > host.config.mtu then ok host else _)) = ok host
  rw [h28, bind_ok, hlen, bind_ok]
  simp only [hgt, ↓reduceIte]

/-- Exact `68..95` atomic ICMPv4 reassembly-timeout quote silence condition:
the RFC 792 quote (`v4HeaderLen z.invoking + 8` octets, 28..68 octets depending
on IPv4 options) plus the outer 20-byte IPv4 header and 8-byte ICMPv4 header
exceeds `c₀.mtu.val`. -/
def Expire4NativeSilence (c₀ : Config) (z : Zero) : Prop :=
  c₀.mtu.val < 28 + (z.invoking.take (v4HeaderLen z.invoking + 8)).length

/-- Every IPv4 header length read from the 4-bit IHL nibble is at most 60 octets,
so the ICMPv4 timeout quote (`IHL * 4 + 8`) is unconditionally at most 68 octets. -/
theorem expire4NativeSilence_quote_le_68 (z : Zero) :
    (z.invoking.take (v4HeaderLen z.invoking + 8)).length ≤ 68 := by
  have hIhl : v4HeaderLen z.invoking ≤ 60 := by
    unfold v4HeaderLen v4Ihl
    have hmod : byteAt z.invoking 0 % 16 < 16 := Nat.mod_lt _ (by decide)
    omega
  have hTake : (z.invoking.take (v4HeaderLen z.invoking + 8)).length ≤ v4HeaderLen z.invoking + 8 :=
    List.length_take_le _ _
  omega

/-- Above 95 bytes (`96 ≤ c₀.mtu.val`), `Expire4NativeSilence` is unconditionally
`False` for every invoking datagram (including maximum 60-byte IPv4 option headers). -/
theorem expire4NativeSilence_false_of_ge_96 {c₀ : Config} (h96 : 96 ≤ c₀.mtu.val) (z : Zero) :
    ¬ Expire4NativeSilence c₀ z := by
  have hq := expire4NativeSilence_quote_le_68 z
  unfold Expire4NativeSilence
  omega

/-- Direct binding from `Expire4NativeSilence` to native `v4.send` on the exact
quote slice constructed by `v4.timed_out` (`wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8)`). -/
theorem v4_send_drops_of_expire4NativeSilence {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config)
    (from_ src : U32) (quote : Slice U8) (z : Zero)
    (hCfg : host.config = c₀)
    (hQuote : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (hSil : Expire4NativeSilence c₀ z) :
    v4.send mem host (from_, src) (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote = ok host := by
  have hLenEq : quote.length = (z.invoking.take (v4HeaderLen z.invoking + 8)).length := by
    have hwl : (wire quote.val).length = quote.length := by
      simp [wire, Slice.length]
    rw [← hwl, hQuote]
  have hLe68 : quote.length ≤ 68 := by rw [hLenEq]; exact expire4NativeSilence_quote_le_68 z
  have hFit : 28 + quote.length ≤ Usize.max := by
    have : 96 ≤ Usize.max := by scalar_tac
    omega
  exact v4_send_drops_oversize_quote mem host (from_, src)
    (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote hFit
    (by rw [hCfg, hLenEq]; exact hSil)

/-- Permitted RFC 792 / RFC 1122 ICMPv4 error-silence baseline: `Whole.HandBack4`
already permits silent error omission (`owe = []`), and `Expire4NativeSilence`
precisely characterizes the `68..95` range where an atomic (unfragmented) ICMPv4
Time Exceeded reply of wire length `28 + quote.length` cannot fit in `c₀.mtu.val`. -/
theorem expire4NativeSilence_rfc792_permitted {c₀ : Config} {z : Zero}
    (hSil : Expire4NativeSilence c₀ z) :
    c₀.mtu.val < 96 ∧
    c₀.mtu.val < 28 + (z.invoking.take (v4HeaderLen z.invoking + 8)).length ∧
    (∀ cfg st p link why, Whole.HandBack4 cfg st p link why []) := by
  have hq := expire4NativeSilence_quote_le_68 z
  exact ⟨by unfold Expire4NativeSilence at hSil; omega, hSil, fun _ _ _ _ _ => Or.inl rfl⟩

end NativeV4TimeoutSilence

/-! ## Section 2: `IpNativeEvolvedStep`, `ipNativeEvolvedRfc`, and independent `96+` equivalence -/

section NativeEvolvedRfc

/-- Native-MTU transition relation matching `IpEvolvedStep` constructor-for-constructor
over the existing `IpEvolvedState` and `IpEvolvedEv`, differing only in the single
`Expire4NativeSilence c₀ z` disjunct inside `.configuredExpire4` (vacuous for all
`96 ≤ c₀.mtu.val`). -/
def IpNativeEvolvedStep (c₀ : Config)
    (st : IpEvolvedState) : IpEvolvedEv → IpEvolvedState → Prop
  | .configuredExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
            ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
              Expire4NativeSilence c₀ z ∨
              ¬ ∃ fs, Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            Expire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | ev, st' => IpEvolvedStep c₀ st ev st'

abbrev IpNativeEvolvedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpNativeEvolvedStep c₀) l st

def NativeEvolvedOnTimeLog (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (log : List IpEvolvedEv) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post →
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ pre st →
    ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t

/-- Native-MTU evolved IP host RFC over `RfcFormIpReading.ipReading`, reusing
the exact `IpEvolvedState`, `IpEvolvedEv`, initial state, and boundary readings
of `ipEvolvedRfc`. -/
def ipNativeEvolvedRfc (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) :
    Machines.Rfc IpEvolvedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := Machines.Rfc.ofSteps
    (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (IpNativeEvolvedStep c₀)
    (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    (ipEvolvedBelow c₀) (ipEvolvedAbove c₀) (ipEvolvedUp c₀) (ipEvolvedDown c₀) (ipEvolvedTime c₀)
  { base with
    Finished := fun log => base.Finished log ∧ NativeEvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ log
    controlOnly := fun log b => ∀ st, IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ log st →
      Whole.controlOnly (st.hostConfig c₀) [] b }

/-- Every `IpEvolvedStep` is unconditionally an `IpNativeEvolvedStep`. -/
theorem ipEvolvedStep_imp_native {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (h : IpEvolvedStep c₀ st ev st') :
    IpNativeEvolvedStep c₀ st ev st' := by
  cases ev with
  | configuredExpire4 now k owe =>
    obtain ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩ := h
    refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
    rcases hbody with ⟨howe, hsil⟩ | hrep
    · left
      refine ⟨howe, ?_⟩
      rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hno⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr hno)⟩))
    · exact Or.inr hrep
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ => exact h

/-- **Independent high-MTU step equivalence (`96 ≤ c₀.mtu.val`)**: above 95 bytes,
`Expire4NativeSilence` is unconditionally false, so `IpNativeEvolvedStep` and
`IpEvolvedStep` coincide identically. -/
theorem ipNativeEvolvedStep_iff_evolved_of_ge_96 {c₀ : Config}
    (h96 : 96 ≤ c₀.mtu.val) (st : IpEvolvedState) (ev : IpEvolvedEv) (st' : IpEvolvedState) :
    IpNativeEvolvedStep c₀ st ev st' ↔ IpEvolvedStep c₀ st ev st' := by
  constructor
  · intro h
    cases ev with
    | configuredExpire4 now k owe =>
      obtain ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩ := h
      refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
      rcases hbody with ⟨howe, hsil⟩ | hrep
      · left
        refine ⟨howe, ?_⟩
        rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hnat | hno⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
        · exact absurd hnat (expire4NativeSilence_false_of_ge_96 h96 z)
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr hno⟩))
      · exact Or.inr hrep
    | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ _ | routedWrap6 _ _ _ _ | commit _ | configuredOut _ _
    | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ => exact h
  · exact ipEvolvedStep_imp_native

theorem ipNativeEvolvedStep_eq_evolved_of_ge_96 {c₀ : Config}
    (h96 : 96 ≤ c₀.mtu.val) :
    IpNativeEvolvedStep c₀ = IpEvolvedStep c₀ := by
  funext st ev st'
  exact propext (ipNativeEvolvedStep_iff_evolved_of_ge_96 h96 st ev st')

/-- High-MTU run equivalence (`96 ≤ c₀.mtu.val`) for arbitrary start predicate `ctor`. -/
theorem ipNativeEvolvedRuns_iff_evolved_of_ge_96
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (h96 : 96 ≤ c₀.mtu.val) (l : List IpEvolvedEv) (st : IpEvolvedState) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st ↔
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st := by
  rw [ipNativeEvolvedStep_eq_evolved_of_ge_96 h96]

/-- Full RFC equality for all `96 ≤ c₀.mtu.val`: `ipNativeEvolvedRfc` and
`ipEvolvedRfc` are identical `Machines.Rfc` objects (same `Allowed`, `Finished`,
`controlOnly`, and boundary readings). -/
theorem ipNativeEvolvedRfc_eq_evolved_of_ge_96
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    (h96 : 96 ≤ c₀.mtu.val) :
    ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀ = ipEvolvedRfc c₀ e4₀ g4 g6 six₀ := by
  unfold ipNativeEvolvedRfc ipEvolvedRfc NativeEvolvedOnTimeLog EvolvedOnTimeLog
    IpNativeEvolvedRuns IpEvolvedRuns
  rw [ipNativeEvolvedStep_eq_evolved_of_ge_96 h96]

end NativeEvolvedRfc

/-! ## Section 3: `IpNativeEvolvedAt`, `IpNativeEvolvedRel`, and `InterfaceOf.new` startup -/

section NativeEvolvedRelation

variable {R MB : Usize}

/-- State-level relation between a native `IpState` and an `IpEvolvedState`
running under `ipNativeEvolvedRfc` over the entire native `68..65535` MTU range. -/
structure IpNativeEvolvedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) l st
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

/-- Public native-MTU evolved IP relation covering all native `68..65535` links. -/
def IpNativeEvolvedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

/-- Above `576` bytes (or whenever IPv6 addresses are configured, hence `1280 ≤ mtu`),
every `IpNativeEvolvedAt` immediately recovers full `IpEvolvedAt`. -/
theorem IpNativeEvolvedAt.toEvolved
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val ∨ e6 ≠ []) :
    IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st := by
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have h576c : 576 ≤ c.mtu.val ∨ e6 ≠ [] := by
    rcases h576 with hlo | hne
    · exact Or.inl (by rw [hMtu]; exact hlo)
    · exact Or.inr hne
  have h96 : 96 ≤ c₀.mtu.val := by
    rcases h576 with hlo | hne
    · omega
    · have := (nativeConfigOk_mtu6_ge_1280 atSt.inv.cfgOk hne).1
      rw [hMtu] at this; omega
  exact {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := (ipNativeEvolvedRuns_iff_evolved_of_ge_96 h96 l st).mp atSt.runs
    inv := atSt.inv.toEvolved h576c
    v6_entries := atSt.v6_entries
    kept := by rw [← ipNativeEvolvedRfc_eq_evolved_of_ge_96 h96]; exact atSt.kept
    now_eq := by rw [← ipNativeEvolvedRfc_eq_evolved_of_ge_96 h96]; exact atSt.now_eq
    aged := atSt.aged }

/-- **Unconditional `InterfaceOf::new` startup into `IpNativeEvolvedRel`** with
zero caller MTU guard across all supported media (IPv6-capable Ethernet,
IPv6-disabled Ethernet, and Bare IP):
* derives `68 ≤ s.cx.device_ip_mtu.val ≤ 65535` and `max 576 mtu ≤ data_max + 20`;
* establishes `IpNativeEvolvedAt`, `IpNativeEvolvedRel`, `IpPayloadFitsMtu`, and
  `IpEgressMtu` at the empty log `[]` and empty history `[]`;
* automatically recovers full `IpEvolvedRel` whenever `576 ≤ s.cx.device_ip_mtu.val`. -/
theorem ipNativeEvolvedRel_start_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback
      let six₀ := RfcFormIpReading.ipSixOf 0#u128 []
      let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀ with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
      IpNativeEvolvedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] ∧
      (576 ≤ s.cx.device_ip_mtu.val →
        IpEvolvedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] []) := by
  obtain ⟨mtu, loopback, hMtuVal, h68, hHi, hRoom, hNow, hIcmpPos, hSlotsPos, hPay, hEgress,
      hInv, hV6, _⟩ :=
    ip_native_evolved_inv_of_iface_new driver address linkSources ports dev dev' now s hNew
  let cfg := initStackIpConfig mtu loopback
  let six₀ := RfcFormIpReading.ipSixOf 0#u128 []
  let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
    s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
    (some s.stack.ip.reasm.data_max.val) six₀ with
    loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
  let st₀ : IpEvolvedState := ⟨cfg.any_ip, [], [], cfg.reassembly_timeout_ms, cfg.gateway4, [], [], [], q₀⟩
  have hInitQ : Whole.State.Initial q₀ :=
    initialWholeState_initial (pmtu4 := s.stack.ip.host.path_mtu_entries.1.val)
      (pmtu6 := s.stack.ip.host.path_mtu_entries.2.val) (arenaData4 := some s.stack.ip.reasm.data_max.val)
      (six := six₀) hSlotsPos hIcmpPos
  have hStart : ipEvolvedStart cfg [] [] [] six₀ (fun q => q = q₀) st₀ :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hInitQ, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have hStartTrue : ipEvolvedStart cfg [] [] [] six₀ (fun _ => True) st₀ :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hInitQ, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩
  have hAt : IpNativeEvolvedAt cfg [] [] [] six₀ (fun q => q = q₀) cfg [] [] [] []
      s.stack.ip [] [] st₀ := {
    cfgBase := rfl, addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := .nil hStart
    inv := hInv
    v6_entries := hV6
    kept := ⟨⟨st₀, .nil hStartTrue⟩, rfl, rfl, .nil, .nil⟩
    now_eq := by rw [hNow]; rfl
    aged := by rw [hNow]; rfl }
  refine ⟨mtu, loopback, hMtuVal, h68, hHi, hRoom, hPay, hEgress,
    ⟨cfg, [], [], [], [], st₀, hAt⟩, fun h576 => ?_⟩
  exact ⟨cfg, [], [], [], [], st₀,
    hAt.toEvolved (Or.inl (by show 576 ≤ mtu.val; rw [← hMtuVal]; exact h576))⟩

end NativeEvolvedRelation

#print axioms v4_send_drops_oversize_quote
#print axioms expire4NativeSilence_quote_le_68
#print axioms expire4NativeSilence_false_of_ge_96
#print axioms v4_send_drops_of_expire4NativeSilence
#print axioms expire4NativeSilence_rfc792_permitted
#print axioms ipEvolvedStep_imp_native
#print axioms ipNativeEvolvedStep_iff_evolved_of_ge_96
#print axioms ipNativeEvolvedStep_eq_evolved_of_ge_96
#print axioms ipNativeEvolvedRuns_iff_evolved_of_ge_96
#print axioms ipNativeEvolvedRfc_eq_evolved_of_ge_96
#print axioms IpNativeEvolvedAt.toEvolved
#print axioms ipNativeEvolvedRel_start_of_iface_new

end StackGlue.Poll
