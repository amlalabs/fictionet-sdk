import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeExpire
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Top.Glue.PollAdmittedClockIpBoundary
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

/-! # Empty-route native IP relation and admitted-clock RFC specification

Carries `IpNativeEmptyRoutes s` inductively inside `IpNativeEmptyRoutesRel`:
1. `IpNativeEmptyRoutesRel c₀ e4₀ g4 g6 six₀ ctor s l h`:
   `IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h ∧ IpNativeEmptyRoutes s`.
2. `ipNativeEmptyRoutesRel_start_of_iface_new`: constructor seed directly from
   `InterfaceOf.new` across the full `68..65535` MTU range.
3. `ipNativeEmptyRoutesBoundaryWitness`, `ipNativeEmptyRoutesRel_acquireStep`, and
   `ipNativeEmptyRoutesRel_configure_empty` (empty-route `Stack.configure` batch step).
4. `ipNativeEmptyRoutesRel_admittedClockSpec`: full `IpAdmittedClockSpec` discharging
   `header` and `prepareAt` via `ipNativeEvolvedRel_header_of_empty_routes` and
   `ipNativeEvolvedRel_prepare_spec_of_routes4_empty` with zero global `emptyRoutes`
   premise, leaving only the explicit native arrival clause `IpNativeEmptyRoutesArriveClause`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section EmptyRoutesIpRelation

variable {R MB : Usize}

/-- Native evolved IP relation refined by the inductive empty static-route invariant. -/
def IpNativeEmptyRoutesRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h ∧
    IpNativeEmptyRoutes s

theorem IpNativeEmptyRoutesRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h :=
  rel.1.kept

theorem IpNativeEmptyRoutesRel.egressMtu
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s :=
  rel.1.egressMtu

theorem IpNativeEmptyRoutesRel.v6_transport_from_below
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (fictionet_interface_packets.ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h :=
  rel.1.v6_transport_from_below handed v6

theorem IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {source copied : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor source.ip l h)
    (hCopy : Stack.copied source = ok copied) :
    StackUdpSourcesValid copied :=
  IpNativeEvolvedRel.stack_copied_udpSourcesValid rel.1 hCopy

/-- Constructor seed for `IpNativeEmptyRoutesRel` directly from `InterfaceOf.new`
across the full `68..65535` MTU range. -/
theorem ipNativeEmptyRoutesRel_start_of_iface_new {D : Type}
    (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback ipv4Ids.seed
      let six₀ := publicInitialSix
      let q₀ := { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀.table with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val }
      IpNativeEmptyRoutesRel (R := R) (MB := MB) cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] ∧
      EmptyContextRoutes s.cx := by
  obtain ⟨mtu, loopback, hMtu, h68, hMax, hRoom, hPay, hEgress, ipStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  exact ⟨mtu, loopback, hMtu, h68, hMax, hRoom, hPay, hEgress,
    ⟨ipStart, ipNativeEmptyRoutes_of_iface_new ifaceNew⟩,
    emptyContextRoutes_of_iface_new ifaceNew⟩

/-- Native IP boundary witness for `IpNativeEmptyRoutesRel` (callbacks only update
retry/deferral/failed-v6 fields and never touch static route tables). -/
theorem ipNativeEmptyRoutesBoundaryWitness
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpBoundaryWitness R MB (IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  apply IpBoundaryWitness.of_ringWf_and_fields
  · rintro _ _ _ ⟨⟨_, _, _, _, _, _, atIp⟩, _⟩
    exact ipIcmpRingWf_of_owes atIp.inv.owed
  · intro _ _ _ deferAt retry rel
    exact ⟨rel.1.with_retry deferAt retry, rel.2⟩
  · rintro s l h ⟨⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩, hEmpty⟩
    refine ⟨⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with inv := atIp.inv.with_failed_v6 0#u64, kept := ?_ }⟩, hEmpty⟩
    by_cases empty : s.failed_v6 = 0#u64
    · simpa [empty] using atIp.kept
    · simpa [empty] using kept_append_failedUp atIp.kept s.failed_v6.val
  · rintro _ _ _ token ⟨⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩, hEmpty⟩
    exact ⟨⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with kept := kept_append_failed atIp.kept token.val rfl }⟩, hEmpty⟩
  · rintro _ _ _ _ token ⟨⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩, hEmpty⟩
    exact ⟨⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with kept := kept_insert_waiting_before_deferred atIp.kept token.val rfl }⟩, hEmpty⟩

/-- `Ip.set_acquiring4` preserves `IpNativeEmptyRoutesRel`. -/
theorem ipNativeEmptyRoutesRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro link ip g h active rel
  obtain ⟨s', hSet, hRel'⟩ := rel.1.set_acquiring4_step (acquiringEnabled link.medium active)
  exact ⟨s', hSet, hRel', rel.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws hSet)).settled)⟩

/-- Whole-batch IP commit law restricted to completed `Stack.configure` calls whose
`Routing` carries empty static IPv4 and IPv6 route tables. -/
def IpConfigureEmptyCommitStep {E₂ : Type}
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop) : Prop :=
  ∀ {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List E₂} {h₂ : List PollIpEv},
    Rel₂ before.ip g₂ h₂ →
    EmptyRouting routing →
    Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    ∃ es₂, Rel₂ out.ip (g₂ ++ es₂) h₂

/-- Completed empty-route `Stack.configure = ok (true, out)` preserves
`IpNativeEmptyRoutesRel`. -/
theorem ipNativeEmptyRoutesRel_configure_empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpConfigureEmptyCommitStep (R := R) (MB := MB)
      (IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing g₂ h₂ rel hEmpty hCfg
  obtain ⟨es₂, hEvolved'⟩ := ipConfigureCommitStep_native rel.1 hCfg
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel.1
  exact ⟨es₂, hEvolved',
    stack_configure_true_empty_routes atIp.inv.nativeBounds atIp.inv.owed hEmpty hCfg⟩

/-- Native arrival continuation clause under `IpNativeEmptyRoutesRel`: the caller
receives `IpNativeEmptyRoutes s` as an inductive state hypothesis and only needs to
establish `IpNativeEvolvedRel` on the post-states (empty-route preservation on
`arrive`, `release`, and `refused` is discharged automatically by the native leaves). -/
def IpNativeEmptyRoutesArriveClause (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (evidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop) := none) : Prop :=
  ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
    IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    s.host.now.val ≤ callTime now → withArrivalEvidence evidence b <|
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
          ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
          Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

private theorem heldThen_to_emptyRoutes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List PollIpEv} {now : U64}
    (hEmpty : IpNativeEmptyRoutes s)
    (hHeld : HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) s l h now) :
    HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) s l h now where
  drop := by
    obtain ⟨s', es, hRel, hEv, hAt, hOn⟩ := hHeld.drop
    exact ⟨s', es, hRel, ⟨hEv, hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))⟩, hAt, hOn⟩
  held := by
    obtain ⟨o, hO, hSome⟩ := hHeld.held
    refine ⟨o, hO, fun x hx => ?_⟩
    obtain ⟨⟨s', es, hRel, hEv, hAt, hOn⟩, hRef⟩ := hSome x hx
    refine ⟨⟨s', es, hRel, ⟨hEv, hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))⟩, hAt, hOn⟩, ?_⟩
    intro why hBack
    obtain ⟨k, hK, s'', es', hRel', hEv', hAt', hOn'⟩ := hRef why hBack
    exact ⟨k, hK, s'', es', hRel',
      ⟨hEv', hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel'))⟩, hAt', hOn'⟩

/-- Full-range (`68..65535`) admitted-clock IP RFC specification on
`IpNativeEmptyRoutesRel`: discharges `header` and `prepareAt` unconditionally from
the inductive `IpNativeEmptyRoutes` invariant, leaving only the explicit native
arrival continuation `arrive`. -/
theorem ipNativeEmptyRoutesRel_admittedClockSpec
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    {evidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    (arrive : IpNativeEmptyRoutesArriveClause R MB c₀ e4₀ g4 g6 six₀ ctor evidence) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true evidence where
  kept := fun rel => rel.1.kept
  expireAt := fun now rel hclk => by
    obtain ⟨s', es, ran, after⟩ := ipNativeEvolvedRel_expire_of_routes4_empty now rel.1 hclk
      (routes4_len_eq_zero_of_liveRoutes4_nil rel.2.1)
    exact ⟨s', es, ran, after, rel.2.of_sameRouteLens (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)).settled⟩
  arriveAt := fun now b rel hclk => withArrivalEvidence_map (fun arrived => by
    obtain ⟨a, s', harr, hhands, hdisj⟩ := arrived
    have hEmpty' : IpNativeEmptyRoutes s' := ip_arrive_keeps_empty_routes harr rel.2
    refine ⟨a, s', harr, hhands, ?_⟩
    rcases hdisj with ⟨es, hne, hAt, hOn, hHeld, hUp⟩ | ⟨haDone, hOwes, es, hCtrl, hEv, hAt, hOn⟩
    · left
      refine ⟨es, fun hneA => ⟨hne hneA, hEmpty'⟩, hAt, hOn,
        fun haH => heldThen_to_emptyRoutes hEmpty' (hHeld haH), ?_⟩
      intro u hu why hBack
      obtain ⟨s'', es', href, hEv'', hAt', hOn'⟩ := hUp u hu why hBack
      exact ⟨s'', es', href, ⟨hEv'', hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws href))⟩, hAt', hOn'⟩
    · right
      exact ⟨haDone, hOwes, es, hCtrl, ⟨hEv, hEmpty'⟩, hAt, hOn⟩)
    (arrive now b rel hclk)
  call := fun now q adm rel => by
    cases q with
    | maxSizes query =>
      obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipNativeEvolvedRel_call_maxSizes now query rel.1
      exact ⟨.sizes ans, _, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
        ⟨hrel', rel.2⟩, hAt, hOn⟩
    | pathTooBig report =>
      obtain ⟨s', es, hcall, hrel', hAt, hOn⟩ := ipNativeEvolvedRel_call_pathTooBig now report rel.1
      exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
        ⟨hrel', rel.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws hcall)).settled)⟩, hAt, hOn⟩
    | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm
  pull := fun now rel =>
    ⟨.Nothing, _, [], pull_spec (ipMem R MB) _ now,
      ⟨by simpa [Machines.Calls.pulled] using rel.1, rel.2⟩,
      (fun _ hmem => by cases hmem), (fun hrec => by simpa using hrec), (fun _ h => by cases h)⟩
  headerDecision := fun rq rel => by
    obtain ⟨o, header, _⟩ := ipNativeEvolvedRel_header_of_empty_routes rq rel.1 rel.2.1 rel.2.2
    have decision := layer_header_of_host header
    refine ⟨o, _, decision, rel, decision, fun hd isReady => ?_⟩
    subst o
    obtain ⟨bound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd header
    exact ⟨bound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩
  header := fun rq rel => by
    obtain ⟨o, header, ready, later, never⟩ :=
      ipNativeEvolvedRel_header_of_empty_routes rq rel.1 rel.2.1 rel.2.2
    have decision := layer_header_of_host header
    refine ⟨o, _, decision, rel, decision, ?_, later, ?_⟩
    · intro hd isReady
      subst o
      obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd header
      refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, ?_⟩
      · intro now clock out fits sized
        obtain ⟨next, out', events, wrapped, payload, live, atTime, onTime⟩ :=
          (ready hd rfl).1 now clock out fits sized
        have length := ip_wrap_length wrapped
        have noPadding : pad hd.least.val out'.val = out'.val :=
          pad_of_le (by rw [least]; exact Nat.zero_le _)
        have hEmptyNext : IpNativeEmptyRoutes next :=
          rel.2.of_sameRouteLens ((SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws wrapped).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled)
        refine ⟨next, out', events, wrapped, length, payload, ?_, ?_, atTime, onTime⟩
        · rw [noPadding]
          change out'.length = hd.requested.bytes.val
          change out.length - hd.len.val = rq.payload.val at sized
          rw [length, bytes]
          omega
        · exact ⟨by simpa only [noPadding] using live, hEmptyNext⟩
      · intro f selected
        obtain ⟨g, href, hEv⟩ := (ready hd rfl).2 f selected
        exact ⟨g, href, fun now => by
          obtain ⟨es, hRel', hAt, hOn⟩ := hEv now
          exact ⟨es, ⟨hRel', rel.2⟩, hAt, hOn⟩⟩
    · intro f isNever now
      obtain ⟨es, hRel', hAt, hOn⟩ := never f isNever now
      exact ⟨es, ⟨hRel', rel.2⟩, hAt, hOn⟩
  want := fun now rq rel => by
    obtain ⟨o, header, _⟩ := ipNativeEvolvedRel_header_of_empty_routes rq rel.1 rel.2.1 rel.2.2
    obtain ⟨s', es, hWant, hRel', hAt, hOn⟩ :=
      ipNativeEvolvedRel_want_of_header now rq rel.1 ⟨o, _, layer_header_of_host header⟩
    exact ⟨s', es, hWant, ⟨hRel', rel.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws hWant)).settled)⟩, hAt, hOn⟩
  prepareAt := fun {_ l h} now rel hclk => by
    obtain ⟨hdrOpt, written, events, prepare, reached, atTime, ready, idle⟩ :=
      ipNativeEvolvedRel_prepare_spec_of_routes4_empty now rel.1 hclk
        (routes4_len_eq_zero_of_liveRoutes4_nil rel.2.1)
    have hEmptyW : IpNativeEmptyRoutes written :=
      rel.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws prepare)).settled)
    refine ⟨hdrOpt, written, events, prepare, ⟨reached, hEmptyW⟩, atTime, ?_, idle⟩
    intro hd isSome
    subst hdrOpt
    have front := ip_prepare_some_front prepare
    obtain ⟨timely, fitLarge⟩ := ready hd rfl
    have fits : IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor written (l ++ events) h := by
      by_cases small : written.host.config.mtu.val ≤ 1280
      · exact ipNativePreparedFrameFits_of_mtu_le_1280 small
      · exact fitLarge (by omega)
    have hReached := reached
    obtain ⟨_, _, _, _, _, state, post⟩ := reached
    obtain ⟨candidate, read, empty, nonempty⟩ :=
      front_spec (ipMem R MB) written.host.icmp state.q.owed post.inv.owed
    have candidateEq := Library.ok_inj (read.symm.trans front)
    cases queue : state.q.owed with
    | nil => rw [empty queue] at candidateEq; cases candidateEq
    | cons frame rest =>
      obtain ⟨actual, actualEq, size, bounded, _, bytes, _, _⟩ := nonempty frame rest queue
      have same := Option.some.inj (actualEq.symm.trans candidateEq)
      refine ⟨same ▸ bounded.trans post.inv.icmpSizeMax, same ▸ size.trans bytes.symm,
        timely, ?_, ?_, ?_⟩
      · intro input inputLength
        obtain ⟨next, output, more, wrote, nextRel, moreAt, moreTime⟩ :=
          ipNativeEvolvedRel_prepared_emit now input hReached front fits inputLength
        exact ⟨next, output, more, wrote, (ip_emit_length wrote).trans inputLength,
          ⟨by simpa only [List.append_assoc] using nextRel,
           hEmptyW.of_sameRouteLens ((SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws wrote)).settled)⟩, moreAt, moreTime⟩
      · intro why
        obtain ⟨next, more, hUns, nextRel, moreAt, moreTime⟩ :=
          ipNativeEvolvedRel_prepared_unsent now why hReached front
        exact ⟨next, more, hUns,
          ⟨by simpa only [List.append_assoc] using nextRel,
           hEmptyW.of_sameRouteLens ((SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws hUns)).settled)⟩, moreAt, moreTime⟩
      · obtain ⟨next, more, hDef, hDefThen, moreAt, moreTime⟩ :=
          ipNativeEvolvedRel_prepared_deferred now hd.requested hReached
        exact ⟨next, more, hDef,
          ⟨⟨hDefThen.1, hEmptyW.of_sameRouteLens ((SameFitted.of (IpLayerTop.deferred_reads StackDriven.ipMem_laws hDef)).settled)⟩, hDefThen.2⟩,
          moreAt, moreTime⟩
  unblocked := fun rel => by
    obtain ⟨s', hUnb, hRel'⟩ := ipNativeEvolvedRel_unblocked_spec rel.1
    exact ⟨s', hUnb, hRel', rel.2.of_sameRouteLens ((SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads hUnb).settled)⟩
  wake := fun rel => ipNativeEvolvedRel_wake_spec rel.1

end EmptyRoutesIpRelation

#print axioms IpNativeEmptyRoutesRel.kept
#print axioms IpNativeEmptyRoutesRel.egressMtu
#print axioms IpNativeEmptyRoutesRel.v6_transport_from_below
#print axioms IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid
#print axioms ipNativeEmptyRoutesRel_start_of_iface_new
#print axioms ipNativeEmptyRoutesBoundaryWitness
#print axioms ipNativeEmptyRoutesRel_acquireStep
#print axioms ipNativeEmptyRoutesRel_configure_empty
#print axioms ipNativeEmptyRoutesRel_admittedClockSpec

end StackGlue.Poll
