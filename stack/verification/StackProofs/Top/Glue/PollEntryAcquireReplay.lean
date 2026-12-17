import StackProofs.Top.Glue.PollEntryAcquireSpec
import StackProofs.Top.Glue.PollEntryAddressedPulls

/-! Native `Stack.set_acquiring4` replay for `PrefixOperations.setAcquiring4`,
preserving both Ethernet (`OnLink` / `No`) and bare-IP (always `No`) cases,
together with generic `PrefixReplay` / `PrefixOperations` / `PrefixLive`
lifts into `chainAcquireApi` and `openPollAcquireApi`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section AcquireReplay

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-! ## Section 1: Exact `Stack.set_acquiring4` replay -/

/-- Exact discharge of `PrefixOperations.setAcquiring4` under `chainAcquireApi`:
from `PollReach` to `joined`, `Related s ss control joined`, and
`Stack.set_acquiring4 s.stack acquiring = ok s'`, proves `PollReach` to
`joinedView { s with stack := s' } ss control`. Preserves both native media,
including bare IP staying `Acquiring.No`. -/
theorem set_acquiring4_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    (prior : PollReach tcp udp (chainAcquireApi api) initial joined)
    (related : Related s ss control joined)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    PollReach tcp udp (chainAcquireApi api) initial
      (joinedView { s with stack := s' } ss control) := by
  obtain ⟨hRun, hRel'⟩ := set_acquiring4_related s ss acquiring related
  have hStackEq : s' = { s.stack with
      ip := { s.stack.ip with
        host := { s.stack.ip.host with
          acquiring4 := match s.stack.link.medium with
            | .Ethernet => if acquiring then Acquiring.OnLink else .No
            | .Ip => .No } } } :=
    Library.ok_inj (write.symm.trans hRun)
  subst hStackEq
  have hJoinedEq : joined = joinedView s ss control := related
  subst hJoinedEq
  have hIpWrite : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB)
      (joinedView s ss control).lower.upper
      (acquiringEnabled (joinedView s ss control).lower.lower.medium acquiring) =
      ok { s.stack.ip with
        host := { s.stack.ip.host with
          acquiring4 := match s.stack.link.medium with
            | .Ethernet => if acquiring then Acquiring.OnLink else .No
            | .Ip => .No } } := by
    unfold Ip.set_acquiring4 acquiringEnabled joinedView
    cases s.stack.link.medium <;> cases acquiring <;> simp
  have hReach := ip_set_acquiring4_reaches prior hIpWrite
  have hViewEq :
      { joinedView s ss control with
        lower := { (joinedView s ss control).lower with
          upper := { s.stack.ip with
            host := { s.stack.ip.host with
              acquiring4 := match s.stack.link.medium with
                | .Ethernet => if acquiring then Acquiring.OnLink else .No
                | .Ip => .No } } } } =
      joinedView
        { s with
          stack := { s.stack with
            ip := { s.stack.ip with
              host := { s.stack.ip.host with
                acquiring4 := match s.stack.link.medium with
                  | .Ethernet => if acquiring then Acquiring.OnLink else .No
                  | .Ip => .No } } } }
        ss control := rfl
  exact hViewEq ▸ hReach

/-- Replay the acquisition write under an API that embeds its addressed call. -/
theorem set_acquiring4_reaches_of_lift
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A Q' A' : Type} {base : Api Layers Q A} {api : Api Layers Q' A'} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    (embed : ∀ {before after}, PollReach tcp udp (chainAcquireApi base) before after →
      PollReach tcp udp api before after)
    (prior : PollReach tcp udp api initial joined)
    (related : Related s ss control joined)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    PollReach tcp udp api initial (joinedView { s with stack := s' } ss control) :=
  prior.append (embed (set_acquiring4_reaches .start related write))

/-- Explicit Ethernet specialization of `set_acquiring4_reaches`: sets
`acquiring4` to `OnLink` when `acquiring = true` and `No` when `acquiring = false`. -/
theorem set_acquiring4_ethernet_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    (prior : PollReach tcp udp (chainAcquireApi api) initial joined)
    (related : Related s ss control joined)
    (eth : s.stack.link.medium = .Ethernet)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    PollReach tcp udp (chainAcquireApi api) initial
      (joinedView { s with stack := s' } ss control) ∧
      s'.ip.host.acquiring4 = (if acquiring then Acquiring.OnLink else .No) ∧
      s'.link = s.stack.link ∧ s'.last_now = s.stack.last_now := by
  obtain ⟨hRun, _⟩ := set_acquiring4_related s ss acquiring related
  have hStackEq := Library.ok_inj (write.symm.trans hRun)
  refine ⟨set_acquiring4_reaches prior related write, ?_, ?_, ?_⟩
  · rw [hStackEq, eth]
  · rw [hStackEq]
  · rw [hStackEq]

/-- Explicit bare-IP specialization of `set_acquiring4_reaches`: regardless of
`acquiring`, bare IP always writes `Acquiring.No` and preserves `PollReach`. -/
theorem set_acquiring4_bare_ip_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    (prior : PollReach tcp udp (chainAcquireApi api) initial joined)
    (related : Related s ss control joined)
    (bare : s.stack.link.medium = .Ip)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    PollReach tcp udp (chainAcquireApi api) initial
      (joinedView { s with stack := s' } ss control) ∧
      s'.ip.host.acquiring4 = Acquiring.No ∧
      s'.link = s.stack.link ∧ s'.last_now = s.stack.last_now := by
  obtain ⟨hRun, _⟩ := set_acquiring4_related s ss acquiring related
  have hStackEq := Library.ok_inj (write.symm.trans hRun)
  refine ⟨set_acquiring4_reaches prior related write, ?_, ?_, ?_⟩
  · rw [hStackEq, bare]
  · rw [hStackEq]
  · rw [hStackEq]

/-- On bare IP when `acquiring4` is already `Acquiring.No`, `Stack.set_acquiring4`
is a state no-op and preserves `PollReach` under ANY `api` (including unmodified
`openPollApi`, with zero API extension). -/
theorem set_acquiring4_bare_ip_no_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related s ss control joined)
    (bare : s.stack.link.medium = .Ip)
    (alreadyNo : s.stack.ip.host.acquiring4 = Acquiring.No)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    s' = s.stack ∧
      PollReach tcp udp api initial (joinedView { s with stack := s' } ss control) := by
  obtain ⟨hRun, _⟩ := set_acquiring4_related s ss acquiring related
  have hStackEq := Library.ok_inj (write.symm.trans hRun)
  have hSame : s' = s.stack := by
    rw [hStackEq, bare, ← alreadyNo]
  have hJoinedEq : joined = joinedView s ss control := related
  subst hSame
  subst hJoinedEq
  exact ⟨rfl, prior⟩

/-! ## Section 2: Preservation of `PrefixLive` and `IpControlAt` -/

/-- `Stack.set_acquiring4` preserves both `PollReach` and `PrefixLive` under
`chainAcquireApi`. -/
theorem set_acquiring4_preserves_prefixLive
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    (prior : PollReach tcp udp (chainAcquireApi api) initial joined)
    (live : PrefixLive tcp udp (PollReach tcp udp (chainAcquireApi api) initial)
      s ss control joined)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    let j' := joinedView { s with stack := s' } ss control
    PollReach tcp udp (chainAcquireApi api) initial j' ∧
      PrefixLive tcp udp (PollReach tcp udp (chainAcquireApi api) initial)
        { s with stack := s' } ss control j' := by
  have hReach' := set_acquiring4_reaches prior live.related write
  obtain ⟨hRun, _⟩ := set_acquiring4_related s ss acquiring live.related
  have hStackEq := Library.ok_inj (write.symm.trans hRun)
  have hClock : s'.last_now = s.stack.last_now := by rw [hStackEq]
  refine ⟨hReach', ⟨rfl, hReach', ?_, live.udpCount, live.udpNoNamed⟩⟩
  intro tick later
  exact live.cache tick (by rwa [hClock] at later)

/-- Pair `set_acquiring4_reaches` with `PrefixLive.acquisition` (`PollEntryIpState`):
advances joined `PollReach` under `chainAcquireApi` while threading the IP
control relation `IpControlAt` (`log ++ [.setAcquiring4 enabled]`,
`calls ++ [.above (.call (.acquiring enabled))]`, `{ q with acquiring4 := enabled }`)
and keeping Link and the transport pair unchanged. -/
theorem set_acquiring4_preserves_ipControl_and_reach
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {s' : Stack R MB} {ss : Socks}
    {acquiring : Bool} {control : Control}
    {hosts : Whole.Hosts} {cfg : Config} {v4 : List Cidr4} {v6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {ctor : Whole.State → Prop}
    {log : List Whole.Ev} {calls : List IpControlEv} {q : Whole.State}
    (prior : PollReach tcp udp (chainAcquireApi api) initial joined)
    (live : PrefixLive tcp udp
      (fun j => IpControlAt hosts cfg v4 v6 g4 g6 ctor j.lower.upper log calls q)
      s ss control joined)
    (write : Stack.set_acquiring4 s.stack acquiring = ok s') :
    let enabled := acquiringEnabled s.stack.link.medium acquiring
    let j' := joinedView { s with stack := s' } ss control
    PollReach tcp udp (chainAcquireApi api) initial j' ∧
      PrefixLive tcp udp
        (fun j => IpControlAt hosts cfg v4 v6 g4 g6 ctor j.lower.upper
          (log ++ [.setAcquiring4 enabled])
          (calls ++ [.above (.call (.acquiring enabled))])
          { q with acquiring4 := enabled })
        { s with stack := s' } ss control j' ∧
      j'.lower.lower = joined.lower.lower ∧ j'.upper = joined.upper := by
  have hReach' := set_acquiring4_reaches prior live.related write
  obtain ⟨hLive', hLink, hUpper⟩ := PrefixLive.acquisition live write
  exact ⟨hReach', hLive', hLink, hUpper⟩

/-! ## Section 3: Generic `PrefixReplay`, `PrefixOperations`, and `PrefixConfigBridge` lifts -/

/-- Lift any universally-quantified `FailedV6ReportHook` into `chainAcquireApi`. -/
theorem failedV6ReportHook_withAcquireCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    (base : ∀ {init : Layers}, FailedV6ReportHook (R := R) (MB := MB) tcp udp api init) :
    FailedV6ReportHook (R := R) (MB := MB) tcp udp (chainAcquireApi api) initial := by
  intro l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
    prior pull delivered read h1 h2 h3 callback resume
  have step := base l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop rec tFail uFail why
    Reach.start pull delivered read h1 h2 h3 callback resume
  exact prior.append step.withAcquireCalls

/-- Lift any `IdleLinkPullReplay` into `chainAcquireApi`. -/
theorem idleLinkPullReplay_withAcquireCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A}
    (base : IdleLinkPullReplay (R := R) (MB := MB) tcp udp api) :
    IdleLinkPullReplay (R := R) (MB := MB) tcp udp (chainAcquireApi api) := by
  intro initial joined tick next prior pull
  exact prior.append (base Reach.start pull).withAcquireCalls

/-- Lift any `TransportReportReplay` into `chainAcquireApi`. -/
theorem transportReportReplay_withAcquireCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A}
    (base : TransportReportReplay (R := R) (MB := MB) tcp udp api) :
    TransportReportReplay (R := R) (MB := MB) tcp udp (chainAcquireApi api) := by
  intro initial s before after control prior pull
  exact prior.append (base Reach.start pull).withAcquireCalls

/-- Lift any universally-quantified `PrefixReplay` into `chainAcquireApi`. -/
theorem prefixReplay_withAcquireCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    (base : ∀ {init : Layers}, PrefixReplay (R := R) (MB := MB) tcp udp api init) :
    PrefixReplay (R := R) (MB := MB) tcp udp (chainAcquireApi api) initial :=
  PrefixReplay.lift base (fun run => run.withAcquireCalls)

/-- Specialize `prefixReplay_withAcquireCalls` to `openPollAcquireApi` using
the existing `prefixReplay_with_addressed_pulls` (`PollEntryAddressedPulls`). -/
theorem prefixReplay_with_open_poll_acquire
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32}
    (entries : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PrefixReplay (R := R) (MB := MB) tcp udp (openPollAcquireApi tcp udp deviceMtu) initial :=
  prefixReplay_withAcquireCalls (fun {init} =>
    prefixReplay_with_addressed_pulls (initial := init) (deviceMtu := deviceMtu) entries)

/-- Construct `PrefixOperations` for `chainAcquireApi api` with `setAcquiring4`
completely discharged (requiring only `routesApplied` and `syncSocketsSlow`). -/
theorem prefixOperations_with_acquire
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop}
    (routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (chainAcquireApi api) initial joined →
      Related s ss control joined → Live s ss control joined →
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
      let j' := joinedView { s with changed := false, stack := s' } ss control
      PollReach tcp udp (chainAcquireApi api) initial j' ∧
      s'.link.medium = s.stack.link.medium)
    (syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (chainAcquireApi api) initial joined →
      Related s ss control joined → Live s ss control joined →
      iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
      let j' := joinedView s ss' control
      PollReach tcp udp (chainAcquireApi api) initial j') :
    PrefixOperations tcp udp (chainAcquireApi api) initial Live where
  routesApplied := routesApplied
  syncSocketsSlow := syncSocketsSlow
  setAcquiring4 := fun _ _ _ _ _ _ prior related _ write =>
    set_acquiring4_reaches prior related write

/-- Build the full `PrefixConfigBridge` for `openPollAcquireApi` via
`PrefixLive.of_operations` (the acquisition-enabled counterpart of
`PrefixLive.of_open_poll_operations`), with `setAcquiring4` and all three
`PrefixReplay` hooks completely discharged. -/
theorem prefixLive_of_open_poll_acquire_operations
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32}
    (tcpRows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : Machines.Storage.RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
      let j' := joinedView { s with changed := false, stack := s' } ss control
      PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial j' ∧
      s'.link.medium = s.stack.link.medium)
    (syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial)
        s ss control joined →
      iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
      let j' := joinedView s ss' control
      PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial j') :
    PrefixConfigBridge tcp udp (openPollAcquireApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollAcquireApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries
    (prefixReplay_with_open_poll_acquire entries)
    (prefixOperations_with_acquire routesApplied syncSocketsSlow)

/-- Direct feed into unmodified `PrefixLive.of_open_poll_operations` (`openPollApi`,
zero API extension) when the interface stays on bare IP with `acquiring4 = .No`. -/
theorem prefixLive_of_open_poll_operations_bare_ip
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {initial : Layers} {deviceMtu : U32}
    (tcpRows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : Machines.Storage.RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (bareNo : ∀ (s : iface.InterfaceOf R MB) (ss : Socks) (control : Control) (joined : Layers),
      PrefixLive tcp udp (PollReach tcp udp (openPollApi tcp udp deviceMtu) initial)
        s ss control joined →
      s.stack.link.medium = .Ip ∧ s.stack.ip.host.acquiring4 = Acquiring.No)
    (routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollApi tcp udp deviceMtu) initial)
        s ss control joined →
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
      let j' := joinedView { s with changed := false, stack := s' } ss control
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial j' ∧
      s'.link.medium = s.stack.link.medium)
    (syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
      (control : Control) (joined : Layers),
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined →
      Related s ss control joined →
      PrefixLive tcp udp (PollReach tcp udp (openPollApi tcp udp deviceMtu) initial)
        s ss control joined →
      iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
      let j' := joinedView s ss' control
      PollReach tcp udp (openPollApi tcp udp deviceMtu) initial j') :
    PrefixConfigBridge tcp udp (openPollApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_open_poll_operations tcpRows udpRows entries
    { routesApplied := routesApplied
      syncSocketsSlow := syncSocketsSlow
      setAcquiring4 := fun s _ ss _ control joined prior related live write =>
        let ⟨hBare, hNo⟩ := bareNo s ss control joined live
        (set_acquiring4_bare_ip_no_reaches prior related hBare hNo write).2 }

end AcquireReplay

#print axioms set_acquiring4_reaches
#print axioms set_acquiring4_reaches_of_lift
#print axioms set_acquiring4_ethernet_reaches
#print axioms set_acquiring4_bare_ip_reaches
#print axioms set_acquiring4_bare_ip_no_reaches
#print axioms set_acquiring4_preserves_prefixLive
#print axioms set_acquiring4_preserves_ipControl_and_reach
#print axioms failedV6ReportHook_withAcquireCalls
#print axioms idleLinkPullReplay_withAcquireCalls
#print axioms transportReportReplay_withAcquireCalls
#print axioms prefixReplay_withAcquireCalls
#print axioms prefixReplay_with_open_poll_acquire
#print axioms prefixOperations_with_acquire
#print axioms prefixLive_of_open_poll_acquire_operations
#print axioms prefixLive_of_open_poll_operations_bare_ip

end StackGlue.Poll
