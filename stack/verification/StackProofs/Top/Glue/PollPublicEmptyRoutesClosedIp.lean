import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixOps
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSpec
import StackProofs.Top.Glue.PollNativeRouteFreeArrival

/-! # Discharged `576..65535` and `68..65535` snap-in IP RFC specifications

Refines `IpNativeEmptyRoutesRel` by the inductive IPv6 table-fit invariant
(`SixFitBounds s ∧ 4 ≤ s.host.address_limits.2.val`):
1. `IpNativeEmptyRoutesSixFitRel`: preserves empty static routes and `SixFitBounds`
   inductively from `InterfaceOf.new`, completed empty-route six-fit
   `Stack.configure`, and every poll-time IP operation.
2. `ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_ge_576`: complete
   `576..65535` `IpAdmittedClockSpec` discharging `arriveAt` via
   `ipNativeEmptyRoutesRel_arrive` with ZERO IP arrival premise, ZERO `SixFitBounds` premise, and ZERO empty-route premise.
3. `ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range`: unified
   `68..65535` `IpAdmittedClockSpec` wiring `ipNativeEmptyRoutesRel_arrive`
   and parameterized ONLY by `c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation`.
4. Direct `IpNativeEmptyRoutesArriveClause` adapters on `IpNativeEmptyRoutesRel`
   exposing ONLY the exact `SixFitBounds` premise for unrestricted `configure`
   sequences whose IPv6 address count is unconstrained. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section EmptyRoutesSixFitIpSpec

variable {R MB : Usize}

/-- Native evolved IP relation refined by inductive empty static routes,
`SixFitBounds s`, and the 4-slot native IPv6 address limit. -/
def IpNativeEmptyRoutesSixFitRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h ∧
    SixFitBounds s ∧
    4 ≤ s.host.address_limits.2.val

theorem IpNativeEmptyRoutesSixFitRel.toEmptyRoutes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h :=
  rel.1

theorem IpNativeEmptyRoutesSixFitRel.toEvolved
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h :=
  rel.1.1

theorem IpNativeEmptyRoutesSixFitRel.empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEmptyRoutes s :=
  rel.1.2

theorem IpNativeEmptyRoutesSixFitRel.sixFit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    SixFitBounds s :=
  rel.2.1

theorem IpNativeEmptyRoutesSixFitRel.addrLimit4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    4 ≤ s.host.address_limits.2.val :=
  rel.2.2

theorem IpNativeEmptyRoutesSixFitRel.egressMtu
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s :=
  rel.1.egressMtu

theorem IpNativeEmptyRoutesSixFitRel.v6_transport_from_below
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (fictionet_interface_packets.ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h :=
  rel.1.v6_transport_from_below handed v6

theorem IpNativeEmptyRoutesSixFitRel.stack_copied_udpSourcesValid
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {source copied : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor source.ip l h)
    (hCopy : Stack.copied source = ok copied) :
    StackUdpSourcesValid copied :=
  rel.1.stack_copied_udpSourcesValid hCopy

/-- Constructor seed for `IpNativeEmptyRoutesSixFitRel` directly from
`InterfaceOf.new` across the full `68..65535` MTU range. -/
theorem ipNativeEmptyRoutesSixFitRel_start_of_iface_new {D : Type}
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
      IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) (initStackIpConfig mtu loopback ipv4Ids.seed) [] [] []
        publicInitialSix
        (fun q => q = { IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
          s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
          (some s.stack.ip.reasm.data_max.val) publicInitialSix.table with
          loopback := (initStackIpConfig mtu loopback ipv4Ids.seed).loopback, timeout4 := (initStackIpConfig mtu loopback ipv4Ids.seed).reassembly_timeout_ms.val })
        s.stack.ip [] [] ∧
      EmptySixFitContext s.cx := by
  obtain ⟨mtu, loopback, hMtu, h68, hMax, hRoom, hPay, hEgress, ipStart, _⟩ :=
    ipNativeEmptyRoutesRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, hLim4, hFit⟩ := sixFit_initial_of_iface_new ifaceNew
  exact ⟨mtu, loopback, hMtu, h68, hMax, hRoom, hPay, hEgress,
    ⟨ipStart, hFit, by rw [hLim4]; decide⟩,
    emptySixFitContext_of_iface_new ifaceNew⟩

/-- Native IP boundary witness for `IpNativeEmptyRoutesSixFitRel` (callbacks
only touch retry/deferral/failed-v6 fields and preserve `host` verbatim). -/
theorem ipNativeEmptyRoutesSixFitBoundaryWitness
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpBoundaryWitness R MB (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  apply IpBoundaryWitness.of_ringWf_and_fields
  · rintro _ _ _ ⟨⟨⟨_, _, _, _, _, _, atIp⟩, _⟩, _, _⟩
    exact ipIcmpRingWf_of_owes atIp.inv.owed
  · intro _ _ _ deferAt retry rel
    exact ⟨⟨rel.1.1.with_retry deferAt retry, rel.1.2⟩,
      rel.2.1.of_sameSixRoom (SameSettled.refl _), rel.2.2⟩
  · rintro s l h ⟨⟨⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩, hEmpty⟩, hFit, hLim⟩
    refine ⟨⟨⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with inv := atIp.inv.with_failed_v6 0#u64, kept := ?_ }⟩, hEmpty⟩,
      hFit.of_sameSixRoom (SameSettled.refl _), hLim⟩
    by_cases empty : s.failed_v6 = 0#u64
    · simpa [empty] using atIp.kept
    · simpa [empty] using kept_append_failedUp atIp.kept s.failed_v6.val
  · rintro _ _ _ token ⟨⟨⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩, hEmpty⟩, hFit, hLim⟩
    exact ⟨⟨⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with kept := kept_append_failed atIp.kept token.val rfl }⟩, hEmpty⟩, hFit, hLim⟩
  · rintro _ _ _ _ token ⟨⟨⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩, hEmpty⟩, hFit, hLim⟩
    exact ⟨⟨⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with kept := kept_insert_waiting_before_deferred atIp.kept token.val rfl }⟩, hEmpty⟩, hFit, hLim⟩

/-- `Ip.set_acquiring4` preserves `IpNativeEmptyRoutesSixFitRel`. -/
theorem ipNativeEmptyRoutesSixFitRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro link ip g h active rel
  obtain ⟨s', hSet, hRel'⟩ := ipNativeEmptyRoutesRel_acquireStep c₀ e4₀ g4 g6 six₀ ctor link ip g h active rel.1
  have hSame := (SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws hSet))
  exact ⟨s', hSet, hRel', rel.2.1.of_sameSixRoom hSame.settled, by rw [address_limits_eq hSame.settled.limits]; exact rel.2.2⟩

/-- Whole-batch IP commit law for completed `Stack.configure` calls whose
`Routing` carries empty static routes and whose IPv6 count fits the 4-slot
native table (with `1280 ≤ mtu` when nonzero). -/
def IpConfigureEmptySixFitCommitStep {E₂ : Type}
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop) : Prop :=
  ∀ {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List E₂} {h₂ : List PollIpEv},
    Rel₂ before.ip g₂ h₂ →
    EmptyRouting routing →
    addrs6Len.val ≤ 4 →
    (addrs6Len.val ≠ 0 → 1280 ≤ before.ip.host.config.mtu.val) →
    Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out) →
    ∃ es₂, Rel₂ out.ip (g₂ ++ es₂) h₂

/-- Completed empty-route six-fit `Stack.configure = ok (true, out)` preserves
`IpNativeEmptyRoutesSixFitRel`. -/
theorem ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} :
    IpConfigureEmptySixFitCommitStep (R := R) (MB := MB)
      (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing g₂ h₂ rel hEmpty hLe4 hMtu hCfg
  obtain ⟨es₂, hEmptyRel'⟩ := ipNativeEmptyRoutesRel_configure_empty rel.1 hEmpty hCfg
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel.1.1
  obtain ⟨hFit', hLim'⟩ :=
    stack_configure_true_six_fit atIp.inv.nativeBounds atIp.inv.owed rel.2.2 hLe4 hMtu hCfg
  exact ⟨es₂, hEmptyRel', hFit', hLim'⟩

private theorem heldThen_to_emptyRoutesSixFit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List PollIpEv} {now : U64}
    (hEmpty : IpNativeEmptyRoutes s) (hFit : SixFitBounds s) (hLim : 4 ≤ s.host.address_limits.2.val)
    (hHeld : HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) s l h now) :
    HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) s l h now where
  drop := by
    obtain ⟨s', es, hRel, hEv, hAt, hOn⟩ := hHeld.drop
    have hSame := (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))
    exact ⟨s', es, hRel, ⟨⟨hEv, hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))⟩,
      hFit.of_sameSixRoom hSame, by rw [address_limits_eq hSame.limits]; exact hLim⟩, hAt, hOn⟩
  held := by
    obtain ⟨o, hO, hSome⟩ := hHeld.held
    refine ⟨o, hO, fun x hx => ?_⟩
    obtain ⟨⟨s', es, hRel, hEv, hAt, hOn⟩, hRef⟩ := hSome x hx
    have hSame := (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))
    refine ⟨⟨s', es, hRel, ⟨⟨hEv, hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))⟩,
      hFit.of_sameSixRoom hSame, by rw [address_limits_eq hSame.limits]; exact hLim⟩, hAt, hOn⟩, ?_⟩
    intro why hBack
    obtain ⟨k, hK, s'', es', hRel', hEv', hAt', hOn'⟩ := hRef why hBack
    have hSame' := (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel'))
    exact ⟨k, hK, s'', es', hRel',
      ⟨⟨hEv', hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel'))⟩,
       hFit.of_sameSixRoom hSame', by rw [address_limits_eq hSame'.limits]; exact hLim⟩, hAt', hOn'⟩

private theorem ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_arrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (arrive : ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
      IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none where
  kept := fun rel => rel.1.kept
  expireAt := fun now rel hclk => by
    obtain ⟨s', es, ran, after⟩ := ipNativeEvolvedRel_expire_of_routes4_empty now rel.1.1 hclk
      (routes4_len_eq_zero_of_liveRoutes4_nil rel.1.2.1)
    have same := (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)).settled
    exact ⟨s', es, ran, ⟨after, rel.1.2.of_sameRouteLens same⟩,
      rel.2.1.of_sameSixRoom same, by rw [address_limits_eq same.limits]; exact rel.2.2⟩
  arriveAt := fun now b rel hclk => by
    obtain ⟨a, s', harr, hhands, hdisj⟩ := arrive now b rel hclk
    have hEmpty' : IpNativeEmptyRoutes s' := ip_arrive_keeps_empty_routes harr rel.1.2
    have hSame := (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws harr))
    have hFit' : SixFitBounds s' := rel.2.1.of_sameSixRoom hSame.settled
    have hLim' : 4 ≤ s'.host.address_limits.2.val := by rw [address_limits_eq hSame.settled.limits]; exact rel.2.2
    refine ⟨a, s', harr, hhands, ?_⟩
    rcases hdisj with ⟨es, hne, hAt, hOn, hHeld, hUp⟩ | ⟨haDone, hOwes, es, hCtrl, hEv, hAt, hOn⟩
    · left
      refine ⟨es, fun hneA => ⟨⟨hne hneA, hEmpty'⟩, hFit', hLim'⟩, hAt, hOn,
        fun haH => heldThen_to_emptyRoutesSixFit hEmpty' hFit' hLim' (hHeld haH), ?_⟩
      intro u hu why hBack
      obtain ⟨s'', es', href, hEv'', hAt', hOn'⟩ := hUp u hu why hBack
      have hSame'' := (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws href))
      exact ⟨s'', es', href,
        ⟨⟨hEv'', hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws href))⟩,
         hFit'.of_sameSixRoom hSame'', by rw [address_limits_eq hSame''.limits]; exact hLim'⟩, hAt', hOn'⟩
    · right
      exact ⟨haDone, hOwes, es, hCtrl, ⟨⟨hEv, hEmpty'⟩, hFit', hLim'⟩, hAt, hOn⟩
  call := fun now q adm rel => by
    cases q with
    | maxSizes query =>
      obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipNativeEvolvedRel_call_maxSizes now query rel.1.1
      exact ⟨.sizes ans, _, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
        ⟨⟨hrel', rel.1.2⟩, rel.2.1, rel.2.2⟩, hAt, hOn⟩
    | pathTooBig report =>
      obtain ⟨s', es, hcall, hrel', hAt, hOn⟩ := ipNativeEvolvedRel_call_pathTooBig now report rel.1.1
      have hSame := (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws hcall))
      exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
        ⟨⟨hrel', rel.1.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws hcall)).settled)⟩,
         rel.2.1.of_sameSixRoom hSame.settled, by rw [address_limits_eq hSame.settled.limits]; exact rel.2.2⟩, hAt, hOn⟩
    | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm
  pull := fun now rel =>
    ⟨.Nothing, _, [], pull_spec (ipMem R MB) _ now,
      ⟨⟨by simpa [Machines.Calls.pulled] using rel.1.1, rel.1.2⟩, rel.2.1, rel.2.2⟩,
      (fun _ hmem => by cases hmem), (fun hrec => by simpa using hrec), (fun _ h => by cases h)⟩
  headerDecision := fun rq rel => by
    obtain ⟨o, header, _⟩ := ipNativeEvolvedRel_header_of_empty_routes rq rel.1.1 rel.1.2.1 rel.1.2.2
    have decision := layer_header_of_host header
    refine ⟨o, _, decision, rel, decision, fun hd isReady => ?_⟩
    subst o
    obtain ⟨bound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd header
    exact ⟨bound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩
  header := fun rq rel => by
    obtain ⟨o, header, ready, later, never⟩ :=
      ipNativeEvolvedRel_header_of_empty_routes rq rel.1.1 rel.1.2.1 rel.1.2.2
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
        have hSame := (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws wrapped).mono fun _ _ => IpLayerTop.Wrapped.fitted))
        refine ⟨next, out', events, wrapped, length, payload, ?_, ?_, atTime, onTime⟩
        · rw [noPadding]
          change out'.length = hd.requested.bytes.val
          change out.length - hd.len.val = rq.payload.val at sized
          rw [length, bytes]; omega
        · exact ⟨⟨by simpa only [noPadding] using live,
            rel.1.2.of_sameRouteLens ((SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws wrapped).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled)⟩,
            rel.2.1.of_sameSixRoom hSame.settled, by rw [address_limits_eq hSame.settled.limits]; exact rel.2.2⟩
      · intro f selected
        obtain ⟨g, href, hEv⟩ := (ready hd rfl).2 f selected
        exact ⟨g, href, fun now => by
          obtain ⟨es, hRel', hAt, hOn⟩ := hEv now
          exact ⟨es, ⟨⟨hRel', rel.1.2⟩, rel.2.1, rel.2.2⟩, hAt, hOn⟩⟩
    · intro f isNever now
      obtain ⟨es, hRel', hAt, hOn⟩ := never f isNever now
      exact ⟨es, ⟨⟨hRel', rel.1.2⟩, rel.2.1, rel.2.2⟩, hAt, hOn⟩
  want := fun now rq rel => by
    obtain ⟨o, header, _⟩ := ipNativeEvolvedRel_header_of_empty_routes rq rel.1.1 rel.1.2.1 rel.1.2.2
    obtain ⟨s', es, hWant, hRel', hAt, hOn⟩ :=
      ipNativeEvolvedRel_want_of_header now rq rel.1.1 ⟨o, _, layer_header_of_host header⟩
    have hSame := (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws hWant))
    exact ⟨s', es, hWant, ⟨⟨hRel', rel.1.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws hWant)).settled)⟩,
      rel.2.1.of_sameSixRoom hSame.settled, by rw [address_limits_eq hSame.settled.limits]; exact rel.2.2⟩, hAt, hOn⟩
  prepareAt := fun {_ l h} now rel hclk => by
    obtain ⟨hdrOpt, written, events, prepare, reached, atTime, ready, idle⟩ :=
      ipNativeEvolvedRel_prepare_spec_of_routes4_empty now rel.1.1 hclk
        (routes4_len_eq_zero_of_liveRoutes4_nil rel.1.2.1)
    have hEmptyW : IpNativeEmptyRoutes written :=
      rel.1.2.of_sameRouteLens ((SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws prepare)).settled)
    have hSameW := (SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws prepare))
    have hFitW : SixFitBounds written := rel.2.1.of_sameSixRoom hSameW.settled
    have hLimW : 4 ≤ written.host.address_limits.2.val := by rw [address_limits_eq hSameW.settled.limits]; exact rel.2.2
    refine ⟨hdrOpt, written, events, prepare, ⟨⟨reached, hEmptyW⟩, hFitW, hLimW⟩, atTime, ?_, idle⟩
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
        have hSameE := (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws wrote))
        exact ⟨next, output, more, wrote, (ip_emit_length wrote).trans inputLength,
          ⟨⟨by simpa only [List.append_assoc] using nextRel,
            hEmptyW.of_sameRouteLens ((SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws wrote)).settled)⟩,
           hFitW.of_sameSixRoom hSameE.settled, by rw [address_limits_eq hSameE.settled.limits]; exact hLimW⟩, moreAt, moreTime⟩
      · intro why
        obtain ⟨next, more, hUns, nextRel, moreAt, moreTime⟩ :=
          ipNativeEvolvedRel_prepared_unsent now why hReached front
        have hSameU := (SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws hUns))
        exact ⟨next, more, hUns,
          ⟨⟨by simpa only [List.append_assoc] using nextRel,
            hEmptyW.of_sameRouteLens ((SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws hUns)).settled)⟩,
           hFitW.of_sameSixRoom hSameU.settled, by rw [address_limits_eq hSameU.settled.limits]; exact hLimW⟩, moreAt, moreTime⟩
      · obtain ⟨next, more, hDef, hDefThen, moreAt, moreTime⟩ :=
          ipNativeEvolvedRel_prepared_deferred now hd.requested hReached
        have hSameD := (SameFitted.of (IpLayerTop.deferred_reads StackDriven.ipMem_laws hDef))
        exact ⟨next, more, hDef,
          ⟨⟨⟨hDefThen.1, hEmptyW.of_sameRouteLens ((SameFitted.of (IpLayerTop.deferred_reads StackDriven.ipMem_laws hDef)).settled)⟩,
            hFitW.of_sameSixRoom hSameD.settled, by rw [address_limits_eq hSameD.settled.limits]; exact hLimW⟩, hDefThen.2⟩,
          moreAt, moreTime⟩
  unblocked := fun rel => by
    obtain ⟨s', hUnb, hRel'⟩ := ipNativeEvolvedRel_unblocked_spec rel.1.1
    have hSame := (SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads hUnb)
    exact ⟨s', hUnb, ⟨hRel', rel.1.2.of_sameRouteLens ((SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads hUnb).settled)⟩,
      rel.2.1.of_sameSixRoom hSame.settled, by rw [address_limits_eq hSame.settled.limits]; exact rel.2.2⟩
  wake := fun rel => ipNativeEvolvedRel_wake_spec rel.1.1

/-- **Zero-IP-premise `576..65535` admitted-clock IP RFC specification**:
discharges arrival, header, prepare, calls, pulls, and boundary preservation
completely via `ipNativeEmptyRoutesRel_arrive` and inductive
`SixFitBounds`. -/
theorem ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_ge_576
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (h576 : 576 ≤ c₀.mtu.val) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none :=
  ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_arrives c₀ e4₀ g4 g6 six₀ ctor
    fun {s _ _} now b rel admitted => by
      have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
        cases b with
        | Parameters _ | Address _ => exact rel.2.1
        | Packet _ | Unreachable _ => trivial
      exact ipNativeEmptyRoutesRel_arrive now b rel.1 admitted hFit fun low => absurd low (by omega)

/-- **Unified `68..65535` snap-in admitted-clock IP RFC specification**:
discharges `576..65535` with zero low-MTU obligations and routes `68..575`
exclusively through `IpNativeLowMtuPacketObligation` via
`ipNativeEmptyRoutesRel_arrive`. -/
theorem ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (lowOb : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesSixFitRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none :=
  ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_arrives c₀ e4₀ g4 g6 six₀ ctor
    fun {s _ _} now b rel admitted => by
      have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
        cases b with
        | Parameters _ | Address _ => exact rel.2.1
        | Packet _ | Unreachable _ => trivial
      exact ipNativeEmptyRoutesRel_arrive now b rel.1 admitted hFit lowOb

/-- Direct `576..65535` arrival clause adapter on unrestricted
`IpNativeEmptyRoutesRel`, exposing ONLY the exact `SixFitBounds` premise needed
when arbitrary `configure` steps may install unconstrained IPv6 counts. -/
theorem ipNativeEmptyRoutesRel_arrive_of_ge_576_of_sixFit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    (h576 : 576 ≤ c₀.mtu.val)
    (hSixFit : ∀ {s l h},
      IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h → SixFitBounds s) :
    IpNativeEmptyRoutesArriveClause R MB c₀ e4₀ g4 g6 six₀ ctor := by
  intro s l h now b rel admitted
  have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
    cases b with
    | Parameters _ | Address _ => exact hSixFit rel
    | Packet _ | Unreachable _ => trivial
  exact ipNativeEmptyRoutesRel_arrive now b rel admitted hFit fun low => absurd low (by omega)

/-- Direct `68..65535` arrival clause adapter on unrestricted
`IpNativeEmptyRoutesRel`, exposing ONLY `SixFitBounds` and
`c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation`. -/
theorem ipNativeEmptyRoutesRel_arrive_full_range_of_sixFit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    (hSixFit : ∀ {s l h},
      IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h → SixFitBounds s)
    (lowOb : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeEmptyRoutesArriveClause R MB c₀ e4₀ g4 g6 six₀ ctor := by
  intro s l h now b rel admitted
  have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
    cases b with
    | Parameters _ | Address _ => exact hSixFit rel
    | Packet _ | Unreachable _ => trivial
  exact ipNativeEmptyRoutesRel_arrive now b rel admitted hFit lowOb

end EmptyRoutesSixFitIpSpec

#print axioms ipNativeEmptyRoutesSixFitRel_start_of_iface_new
#print axioms ipNativeEmptyRoutesSixFitBoundaryWitness
#print axioms ipNativeEmptyRoutesSixFitRel_acquireStep
#print axioms ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
#print axioms ipNativeEmptyRoutesSixFitRel_admittedClockSpec_of_ge_576
#print axioms ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range
#print axioms ipNativeEmptyRoutesRel_arrive_of_ge_576_of_sixFit
#print axioms ipNativeEmptyRoutesRel_arrive_full_range_of_sixFit

end StackGlue.Poll
