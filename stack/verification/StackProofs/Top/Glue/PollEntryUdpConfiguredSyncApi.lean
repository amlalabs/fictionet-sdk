import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! # Guarded UDP synchronization API and atomic whole-sync outer-chain bridge

Provides:
1. Guarded concrete UDP/TCP socket-sync API (`chainGuardedSocketSyncApi`,
   `openPollGuardedConfigApi`) with forgetful embedding into
   `openPollAddressedConfigApi` and guarded `OuterChainInv` / `LayerStatesLive`
   lifts preserving all proved IP and TCP admissions.
2. Atomic whole-sync outer-chain bridge (`outerChainInv_of_native_socket_sync_atomic`,
   `layerStatesLive_of_native_socket_sync_atomic`) and common staged transition
   law (`StagedUdpSyncStep`) keeping internal `.pendingCheck`/`.unfit` modes
   strictly inside `sync_sockets_slow` and emitting exact `pullHistoryOfReports`
   updates for staged outer-chain composition. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section GuardedSocketSyncApi

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Extend any joined-layer poll API with guarded transport configuration calls:
TCP calls require `allowTcp = true` and UDP calls require `udpAdmit`. -/
def chainGuardedSocketSyncApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (allowTcp : Bool := true)
    (udpAdmit : UdpState → UdpSyncCall Addr → Prop) :
    Api Layers (Sum Q (SocketSyncCall Addr)) (Sum A Unit) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr (.tcp _) => allowTcp = true
    | .inr (.udp req) => udpAdmit state.upper.second req
  call state now request := match request with
    | .inl q => do let (answer, next) ← api.call state now q; ok (.inl answer, next)
    | .inr (.udp req) => do
        let next ← runUdpSyncCall udp.fictionet_layer_udpmemoryMemoryInst state.upper.second req
        ok (.inr (), { state with upper := { state.upper with second := next } })
    | .inr (.tcp req) => do
        let next ← runTcpSyncCall tcp.fictionet_layer_tcpmemoryMemoryInst state.upper.first req
        ok (.inr (), { state with upper := { state.upper with first := next } })

/-- Guarded counterpart of `openPollAddressedConfigApi`: adds addressed
transport, routes, guarded socket sync, and acquisition calls over `openPollApi`. -/
abbrev openPollGuardedConfigApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool := true)
    (udpAdmit : UdpState → UdpSyncCall Addr → Prop) :=
  pollAddressedTransportApi (R := R) (MB := MB) tcp udp
    (chainRoutesApi (chainGuardedSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp udpAdmit))

private theorem pollReach_map_guarded
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q₁ A₁ Q₂ A₂ : Type} {api₁ : Api Layers Q₁ A₁} {api₂ : Api Layers Q₂ A₂} {initial final : Layers}
    (lift : ∀ {before after tick q x}, api₁.admits before q → api₁.call before tick q = ok (x, after) →
      ∃ q' x', api₂.admits before q' ∧ api₂.call before tick q' = ok (x', after))
    (run : PollReach tcp udp api₁ initial final) : PollReach tcp udp api₂ initial final := by
  refine run.oneCall (P := PollReach tcp udp api₂ initial) .start ?_
  intro before after tick _ reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release => exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
      obtain ⟨q', x', adm', ret'⟩ := lift admitted returned
      exact .call (now := tick) (q := q') (x := x') reached adm' ret'
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

theorem _root_.Machines.Calls.Reach.withGuardedSocketSyncCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial final : Layers}
    {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    (run : PollReach tcp udp api initial final) :
    PollReach tcp udp (chainGuardedSocketSyncApi tcp udp api allowTcp udpAdmit) initial final :=
  pollReach_map_guarded
    (fun {_ _ _ q x} adm ret => ⟨.inl q, .inl x, adm, by simp [chainGuardedSocketSyncApi, ret]⟩) run

theorem with_guarded_config_api
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    {before after : Layers}
    (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after) :
    PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp udpAdmit) before after :=
  with_addressed_transport_api (run.withAcquireCalls.withGuardedSocketSyncCalls.withRoutesCalls)

/-- Every guarded configuration trace embeds directly into the unguarded
`openPollAddressedConfigApi` trace, preserving compatibility with existing
egress and closing proofs. -/
theorem guarded_to_open_addressed_config_api
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    {before after : Layers}
    (run : PollReach tcp udp (openPollGuardedConfigApi tcp udp deviceMtu allowTcp udpAdmit) before after) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) before after := by
  refine pollReach_map_guarded (fun {st _ _ q x} adm ret => ?_) run
  cases q with
  | inl q1 =>
    cases q1 with
    | inl q2 =>
      cases q2 with
      | inl q3 =>
        cases q3 with
        | inl q4 => exact ⟨.inl (.inl (.inl (.inl q4))), x, adm, ret⟩
        | inr syncReq =>
          cases syncReq with
          | tcp tReq =>
            have hT : allowTcp = true := adm
            refine ⟨.inl (.inl (.inl (.inr (.tcp tReq)))), x, ?_, ret⟩
            change (if allowTcp then True else False); rw [hT]; trivial
          | udp uReq =>
            refine ⟨.inl (.inl (.inl (.inr (.udp uReq)))), x, ?_, ret⟩
            change (if allowTcp then True else True); cases allowTcp <;> trivial
      | inr rReq => exact ⟨.inl (.inl (.inr rReq)), x, adm, ret⟩
    | inr cReq =>
      cases cReq with
      | turn turn => exact ⟨.inl (.inr (.turn turn)), x, adm, ret⟩
      | expire tick => exact ⟨.inl (.inr (.expire tick)), x, adm, ret⟩
  | inr iReq =>
    cases iReq with
    | tcp tick => exact ⟨.inr (.tcp tick), x, adm, ret⟩
    | udp tick => exact ⟨.inr (.udp tick), x, adm, ret⟩

/-- Guarded one-way layer transition seam: the invariant only needs to be
preserved on admitted configuration calls. -/
def GuardedLayerSyncStep {S Q H : Type} (run : S → Q → Result S)
    (guard : S → Q → Prop) (I : S → H → Prop) : Prop :=
  ∀ {s s' : S} {h : H} {req : Q}, I s h → guard s req → run s req = ok s' → I s' h

abbrev GuardedUdpSyncStep {Q₄ X₄ : Type}
    (udpMem : memory.Memory UM U P Rows Addr)
    (guard : UdpState → UdpSyncCall Addr → Prop)
    (I₄ : UdpState → List (StackDriven.UdpEv Q₄ X₄) → Prop) : Prop :=
  GuardedLayerSyncStep (runUdpSyncCall udpMem) guard I₄

theorem udp_set_sources_guarded_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers}
    {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    (tick : U64) (source4 : U32) (source6 : U128) (addresses : Addr)
    (admitted : udpAdmit joined.upper.second (.setSources source4 source6 addresses)) :
    PollReach tcp udp (chainGuardedSocketSyncApi tcp udp api allowTcp udpAdmit) joined
      { joined with upper := { joined.upper with second := { joined.upper.second with source4, source6, addresses } } } :=
  Reach.call (now := tick) (q := .inr (.udp (.setSources source4 source6 addresses))) (x := .inr ())
    Reach.start admitted (by simp [chainGuardedSocketSyncApi, runUdpSyncCall])

theorem udp_set_sizes_guarded_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers}
    {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    {size4_max size6_max : Usize} {next : UdpState} (tick : U64)
    (admitted : udpAdmit joined.upper.second (.setSizes size4_max size6_max))
    (run : Udp.set_sizes udp.fictionet_layer_udpmemoryMemoryInst joined.upper.second size4_max size6_max = ok next) :
    PollReach tcp udp (chainGuardedSocketSyncApi tcp udp api allowTcp udpAdmit) joined
      { joined with upper := { joined.upper with second := next } } :=
  Reach.call (now := tick) (q := .inr (.udp (.setSizes size4_max size6_max))) (x := .inr ())
    Reach.start admitted (by simp [chainGuardedSocketSyncApi, runUdpSyncCall, run])

theorem udp_check_sources_guarded_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers}
    {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    {next : UdpState} (tick : U64)
    (admitted : udpAdmit joined.upper.second .checkSources)
    (run : Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst joined.upper.second = ok next) :
    PollReach tcp udp (chainGuardedSocketSyncApi tcp udp api allowTcp udpAdmit) joined
      { joined with upper := { joined.upper with second := next } } :=
  Reach.call (now := tick) (q := .inr (.udp .checkSources)) (x := .inr ())
    Reach.start admitted (by simp [chainGuardedSocketSyncApi, runUdpSyncCall, run])

theorem tcp_set_device_mtu_guarded_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers}
    {allowTcp : Bool} {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    {mtu : U32} {next : TcpState} (tick : U64)
    (admitted : allowTcp = true)
    (run : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      joined.upper.first mtu = ok next) :
    PollReach tcp udp (chainGuardedSocketSyncApi tcp udp api allowTcp udpAdmit) joined
      { joined with upper := { joined.upper with first := next } } :=
  Reach.call (now := tick) (q := .inr (.tcp (.setDeviceMtu mtu))) (x := .inr ())
    Reach.start admitted (by simp [chainGuardedSocketSyncApi, runTcpSyncCall, run])

section GuardedOuterChain

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- Lift any guarded socket-sync reach trace through `OuterChainInv`, invoking
`tcpSync` only when `allowTcp = true` and `udpSync` only on admitted UDP calls. -/
theorem outerChainInv_of_guarded_socket_sync_from
    {Q A : Type} {base : Api Layers Q A} {allowTcp : Bool}
    {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Layers}
    (baseStep : ∀ {before after}, PollReach tcp udp base before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : GuardedUdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst udpAdmit
      (fun state history => ∃ log, Rel₄ state log history))
    (live : OuterChainInv bundle pre)
    (run : PollReach tcp udp (chainGuardedSocketSyncApi tcp udp base allowTcp udpAdmit) pre s) :
    OuterChainInv bundle s := by
  induction run with
  | start => exact live
  | @call before after now request answer _ admitted returned ih =>
    cases request with
    | inl baseReq =>
      obtain ⟨⟨a, next⟩, hbase, hok⟩ := Library.bind_ok_inv returned
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      exact baseStep (.call (now := now) (q := baseReq) (x := a) .start admitted hbase) ih
    | inr syncReq =>
      obtain ⟨H, hLo, hUp, loInv, ⟨h₃, h₄, i₃, i₄, mg⟩, lk, eb, ec, ed, eu, ea, el, dk⟩ := ih
      cases syncReq with
      | tcp tReq =>
        obtain ⟨t', ht', hok⟩ := Library.bind_ok_inv returned
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
        exact ⟨H, hLo, hUp, loInv, ⟨h₃, h₄, tcpSync admitted i₃ ht', i₄, mg⟩, lk, eb, ec, ed, eu, ea, el, dk⟩
      | udp uReq =>
        obtain ⟨u', hu', hok⟩ := Library.bind_ok_inv returned
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
        exact ⟨H, hLo, hUp, loInv, ⟨h₃, h₄, i₃, udpSync i₄ admitted hu', mg⟩, lk, eb, ec, ed, eu, ea, el, dk⟩
  | arrive _ e neq ih => exact baseStep (.arrive .start e neq) ih
  | refused _ arrive backs refuse ih => exact baseStep (.refused .start arrive backs refuse) ih
  | release _ arrive release ih => exact baseStep (.release .start arrive release) ih
  | heldRefused _ arrive held backs refuse release ih =>
    exact baseStep (.heldRefused .start arrive held backs refuse release) ih
  | pull _ e ih => exact baseStep (.pull .start e) ih
  | pulledRefused _ pull backs refuse ih => exact baseStep (.pulledRefused .start pull backs refuse) ih
  | want _ e ih => exact baseStep (.want .start e) ih
  | prepare _ e ih => exact baseStep (.prepare .start e) ih
  | emit _ prepare len emit ih => exact baseStep (.emit .start prepare len emit) ih
  | unsent _ prepare unsent ih => exact baseStep (.unsent .start prepare unsent) ih
  | deferred _ prepare defer ih => exact baseStep (.deferred .start prepare defer) ih
  | wrap _ header len sized wrap ih => exact baseStep (.wrap .start header len sized wrap) ih

/-- Follow all four layer histories across configured routes, acquisition,
guarded UDP/TCP socket sync, and addressed transport steps. -/
theorem layerStatesLive_of_reach_configured_transport_with_guarded_sync
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Layers} {event : Bool → E₂} {allowTcp : Bool}
    {udpAdmit : UdpState → UdpSyncCall Addr → Prop}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : GuardedUdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst udpAdmit
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (run : PollReach tcp udp
      (pollAddressedTransportApi tcp udp
        (chainRoutesApi (chainGuardedSocketSyncApi tcp udp
          (chainAcquireApi (chainScheduleApi (networkTakes R MB)
            (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
              udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))))
          allowTcp udpAdmit)))
      initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_addressed_transport_of
    (fun ran outer => outerChainInv_of_routes_from
      (fun syncRun beforeSync => outerChainInv_of_guarded_socket_sync_from
        (fun acquireRun beforeAcquire => (layerStatesLive_of_acquire_from acquire
          (layerStatesLive_of_outerChainInv beforeAcquire) acquireRun).outerInv)
        tcpSync udpSync beforeSync syncRun)
      linkStep ipStep internalCall outer ran) run

end GuardedOuterChain

end GuardedSocketSyncApi

section AtomicWholeSyncBridge

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- An event list is upper-call-only when every item is an upper API call or
an upper API answer, with zero lower-boundary arrivals, downs, deferrals,
losses, or resolution events. -/
def UpperOnlyEvs {Bl Ab Rq Ur Rd Rf Q A N : Type}
    (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∀ e ∈ es, (∃ q, e = .above (.call q)) ∨ (∃ x, e = .up (.answer x))

/-- Every `pullHistoryOfReports reports` trace is upper-call-only. -/
theorem pullHistoryOfReports_upperOnly (reports : List Ab) :
    UpperOnlyEvs (pullHistoryOfReports reports) := by
  intro e he; unfold pullHistoryOfReports at he
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨.inr (), rfl⟩
  · exact Or.inr ⟨.inr (.Up r), rfl⟩

private theorem upperOnly_projections {Bl Ab Rq Ur Rd Rf Q A N : Type}
    {es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (h : UpperOnlyEvs es) :
    arrivals es = [] ∧ came es = [] ∧ downs es = [] ∧ faileds es = [] ∧
    waitings es = [] ∧ belows es = [] ∧ losts es = [] ∧ deferreds es = [] ∧
    resolvings es = [] ∧ failedUps es = [] ∧ outs es = ups es := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h e List.mem_cons_self with ⟨q, rfl⟩ | ⟨x, rfl⟩ <;>
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem upperOnly_map_lift {Bl Ab Ab' Rq Rq' Ur Ur' Rd Rf Rf' Q Q' A A' N : Type}
    (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q') (fx : A → A')
    {es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (h : UpperOnlyEvs es) :
    UpperOnlyEvs (es.map (Ev.lift (Bl := Bl) (Rd := Rd) (N := N) fa fr fu ff fq fx)) := by
  intro e he; obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  rcases h e0 he0 with ⟨q, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inl ⟨fq q, rfl⟩
  · exact Or.inr ⟨fx x, rfl⟩

/-- Lift an upper-only second-layer state/history step atomically through
`PairInv`, keeping the first layer and merged arrival/resolution links intact. -/
theorem pair_upper_only_second_step
    {A₀ B₀ Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N KA KB : Type}
    {num : layer.Routed Bl}
    {I₁ : A₀ → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
    {I₂ : B₀ → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}
    {pair : layer.Pair A₀ B₀ Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H} {b' : B₀}
    (inv : PairInv num I₁ I₂ pair H)
    (step : ∀ h₂, I₂ pair.second h₂ →
      ∃ es : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N), UpperOnlyEvs es ∧ I₂ b' (h₂ ++ es)) :
    ∃ es : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N), UpperOnlyEvs es ∧
      PairInv num I₁ I₂
        ({ pair with second := b' } : layer.Pair A₀ B₀ Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
        (H ++ es.map (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂)
          (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf)
          (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂)
          .Second .Second .Second .Refused .Second .Second)) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨es, upper, i₂'⟩ := step h₂ i₂
  obtain ⟨hArr, _, _, hFail, _⟩ := upperOnly_projections upper
  exact ⟨es, upper, h₁, h₂ ++ es, i₁, i₂',
    Merge.second es mg (fun b hb => by rw [hArr] at hb; cases hb) hFail⟩

private theorem upperOnly_filterMap_sync
    {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q' A' N : Type}
    (es : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) (upper : UpperOnlyEvs es) :
    let es' : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N) :=
      es.filterMap fun
        | .above w => some (.above w)
        | .up t => some (.up t)
        | _ => none
    UpperOnlyEvs es' ∧ outs es' = ups es ∧ aboves es' = aboves es := by
  induction es with
  | nil =>
    refine ⟨(fun _ h => by cases h), rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨hUp, hO, hA⟩ := ih (fun x hx => upper x (List.mem_cons_of_mem _ hx))
    rcases upper e List.mem_cons_self with ⟨q, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨?_, by simp [hO], by simp [hA]⟩
      intro y hy; simp only [List.filterMap_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Or.inl ⟨q, rfl⟩
      · exact hUp y hy
    · refine ⟨?_, by simp [hO], by simp [hA]⟩
      intro y hy; simp only [List.filterMap_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Or.inr ⟨x, rfl⟩
      · exact hUp y hy

/-- Lift an upper-only upper-layer state/history step atomically through
`ChainInv`, keeping the lower layer and every lower-side projection unchanged. -/
theorem chain_upper_only_step
    {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {state : layer.Chain L U Rq' Rq N} {H} {u' : U}
    (inv : ChainInv lo up I₁ I₂ state H)
    (step : ∀ h₂, I₂ state.upper h₂ →
      ∃ es : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N), UpperOnlyEvs es ∧ I₂ u' (h₂ ++ es)) :
    ∃ H', ChainInv lo up I₁ I₂ { state with upper := u' } H' := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ec, ed, eu, ea, el, dk⟩ := inv
  obtain ⟨es, upper, i₂'⟩ := step h₂ i₂
  let es' : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N) :=
    es.filterMap fun
      | .above w => some (.above w)
      | .up t => some (.up t)
      | _ => none
  obtain ⟨hEs'Upper, hSyncO, hSyncA⟩ := upperOnly_filterMap_sync (Bl := Bl) (Rd := Rd) (Rf := Rf) es upper
  obtain ⟨_, hC, hD, hF, hW, _, _, hDef, hRes, hFU, _⟩ := upperOnly_projections upper
  obtain ⟨_, hC', hD', _, _, hB', hL', hDef', hRes', hFU', _⟩ := upperOnly_projections hEs'Upper
  refine ⟨H ++ es', h₁, h₂ ++ es, i₁, i₂', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [came_append, hC, List.append_nil]; exact lk.up,
           by rw [downs_append, hD, List.append_nil]; exact lk.down,
           by rw [faileds_append, hF, List.append_nil]; exact lk.failed,
           by rw [waitings_append, hW, List.append_nil]; exact lk.waiting⟩
  · rw [belows_append, hB', List.append_nil]; exact eb
  · rw [came_append, hC', List.append_nil]; exact ec
  · rw [downs_append, hD', List.append_nil]; exact ed
  · rw [outs_append, ups_append, eu, hSyncO]
  · rw [aboves_append, aboves_append, ea, hSyncA]
  · rw [losts_append, hL', List.append_nil]; exact el
  · exact ⟨by rw [deferreds_append]; exact List.Subset.trans dk.lower (List.subset_append_left _ _),
           by rw [deferreds_append, deferreds_append, hDef, List.append_nil]; exact List.Subset.trans dk.upper (List.subset_append_left _ _),
           by rw [resolvings_append, hRes', List.append_nil, resolvings_append, hRes, List.append_nil]; exact dk.resolving,
           by rw [failedUps_append, hFU', List.append_nil, failedUps_append, hFU, List.append_nil]; exact dk.failed⟩

/-- Common staged whole-sync transition law for UDP:
collapses `setSources → preDrain → setSizes → postDrain → checkSources` into
one atomic transition of the outer UDP relation `Rel₄`, emitting the exact
report history `pullHistoryOfReports (preReports ++ postReports)` while keeping
intermediate `.pendingCheck` / `.unfit` modes strictly internal. -/
def StagedUdpSyncStep
    {E₄ : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (Rel₄ : UdpState → List E₄ → List UdpPullHistoryItem → Prop) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks} {addrs' uPre uSized uDrained uChecked tMtu}
    {h₄ : List UdpPullHistoryItem},
    (∃ log, Rel₄ ss.udp.udp log h₄) →
    SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu →
    ∃ reports : List Ab, ∃ log',
      Rel₄ uChecked log' (h₄ ++ pullHistoryOfReports reports)

/-- Atomic whole-sync outer-chain bridge: lifts an entire native
`InterfaceOf.sync_sockets_slow` call directly from `OuterChainInv bundle before`
to `OuterChainInv bundle after` using `StagedUdpSyncStep` (with internal staged
modes never exposed to `OuterChainInv`), optional TCP MTU admission (skipped
when `s.cx.device_ip_mtu = ss.tcp.host.device_mtu`), and `unblockStep` for the
trailing `unblocked_cold` call. -/
theorem outerChainInv_of_native_socket_sync_atomic
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ Q₃ A₃ : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {a₃ : Api TcpState Q₃ A₃}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : TcpState → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ UdpLayerSim.Bl UdpLayerSim.Ab UdpLayerSim.Ur UdpLayerSim.Rd}
    {rd₄ : PollUdpReading UdpLayerSim.Bl UdpLayerSim.Ab UdpLayerSim.Ur UdpLayerSim.Rd
      UdpPullCall UdpPullAnswer}
    {b₄ : Nat} {Rel₄ : UdpState → List E₄ → List UdpPullHistoryItem → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)} {initial before : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃
      (udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (unblockStep : ∀ {pre post},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst
        (chainApi (pairApi a₃ (udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
          (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))))) pre post →
      OuterChainInv bundle pre → OuterChainInv bundle post)
    (tcpSync : s.cx.device_ip_mtu ≠ ss.tcp.host.device_mtu →
      TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
        (fun state history => ∃ log, Rel₃ state log history))
    (udpStaged : ∀ {addrs' uPre uSized uDrained uChecked tMtu h₄},
      (∃ log, Rel₄ ss.udp.udp log h₄) →
      SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu →
      ∃ reports : List Ab, ∃ log', Rel₄ uChecked log' (h₄ ++ pullHistoryOfReports reports))
    (live : OuterChainInv bundle before)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control before)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ after,
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        s ss' control after ∧
      OuterChainInv bundle after := by
  obtain ⟨addrs, pre, sized, drained, checked, mtuHost, steps⟩ := sync_sockets_slow_factor run
  have hBefEq : before = joinedView s { ss with tcp := { ss.tcp with host := { ss.tcp.host with rows := before.upper.first.rows } } } control :=
    related.2
  have hUdpBef : before.upper.second = ss.udp.udp := by rw [hBefEq]; rfl
  obtain ⟨H, chainInv⟩ := live
  obtain ⟨H1, hChain1⟩ := chain_upper_only_step (u' := { before.upper with second := checked })
    chainInv (fun _ upInv => by
      obtain ⟨es, hUpper, hPair⟩ := pair_upper_only_second_step (b' := checked) upInv
        (fun _ i₄ => by
          rw [hUdpBef] at i₄
          obtain ⟨reports, log', relChecked⟩ := udpStaged i₄ steps
          exact ⟨pullHistoryOfReports reports, pullHistoryOfReports_upperOnly reports, log', relChecked⟩)
      exact ⟨_, upperOnly_map_lift .Second .Second .Second .Refused .Second .Second hUpper, hPair⟩)
  have hMtu := steps.setDeviceMtu; unfold fictionet_layer_tcp.Tcp.set_device_mtu at hMtu
  have hMtuEq := Library.ok_inj hMtu
  let tJoined : TcpState := { before.upper.first with device_mtu := s.cx.device_ip_mtu }
  have hMtuRunJoined : fictionet_layer_tcp.Tcp.set_device_mtu
      tcp.fictionet_layer_tcpmemoryMemoryInst before.upper.first s.cx.device_ip_mtu = ok tJoined := rfl
  have hChain2 : OuterChainInv bundle { before with upper := { before.upper with first := tJoined, second := checked } } := by
    obtain ⟨hLo1, hUp1, loInv1, ⟨h₃', h₄', i₃', i₄', mg'⟩, frame1⟩ := hChain1
    by_cases hsame : s.cx.device_ip_mtu = ss.tcp.host.device_mtu
    · have htSame : tJoined = before.upper.first := by
        have hdm : before.upper.first.device_mtu = ss.tcp.host.device_mtu := by rw [hBefEq]; rfl
        cases hfb : before.upper.first; simp only [tJoined, hfb] at hdm ⊢; rw [hsame, ← hdm]
      rw [htSame]; exact ⟨H1, hLo1, hUp1, loInv1, ⟨h₃', h₄', i₃', i₄', mg'⟩, frame1⟩
    · exact ⟨H1, hLo1, hUp1, loInv1, ⟨h₃', h₄', tcpSync hsame i₃' hMtuRunJoined, i₄', mg'⟩, frame1⟩
  have pairUnb := steps.unblocked s.stack.turn control.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked mtuHost
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked checked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, control.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pairUnb
  obtain ⟨tU, tcpUnb, pairUnb⟩ := Library.bind_ok_inv pairUnb
  obtain ⟨uU, udpUnb, pairUnb⟩ := Library.bind_ok_inv pairUnb
  have pairUnbEq := Library.ok_inj pairUnb
  have sameTcp : tU = ss'.tcp.host := congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.first) pairUnbEq
  have sameUdp : uU = ss'.udp.udp := congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) pairUnbEq
  rw [sameTcp] at tcpUnb; rw [sameUdp] at udpUnb
  obtain ⟨written, joinedTcpUnb, rowsAgree⟩ := tcp_unblocked_rows rows (by rw [← hMtuEq]; exact related.1) tcpUnb
  have hTJoinedEq : { mtuHost with rows := before.upper.first.rows } = tJoined := by
    dsimp only [tJoined]; rw [← hMtuEq]; (conv_rhs => rw [hBefEq]); rfl
  rw [hTJoinedEq] at joinedTcpUnb
  let mid : Layers := { before with upper := { before.upper with first := tJoined, second := checked } }
  let after : Layers :=
    joinedView s { ss' with tcp := { ss'.tcp with host := { ss'.tcp.host with rows := written } } } control
  have hUnbPairJoined :
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked mid.upper =
      ok after.upper := by
    have hTurn : before.upper.turn = s.stack.turn := by rw [hBefEq]; rfl
    have hHold : before.upper.holder = control.holder := by rw [hBefEq]; rfl
    have hFNum : before.upper.first_number = fictionet_layer_tcp.PROTOCOL := by rw [hBefEq]; rfl
    have hSNum : before.upper.second_number = fictionet_layer_udp.PROTOCOL := by rw [hBefEq]; rfl
    change (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tJoined = ok _ at joinedTcpUnb
    change (do
      let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tJoined
      let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked checked
      ok (⟨t, before.upper.first_number, u, before.upper.second_number,
        before.upper.turn, before.upper.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _
    rw [Std.bind_tc_eq, joinedTcpUnb, Std.bind_ok, Std.bind_tc_eq, udpUnb, Std.bind_ok,
      hTurn, hHold, hFNum, hSNum]
    rfl
  have hLowerEq : before.lower = after.lower := by rw [hBefEq]; rfl
  have hPendEq : before.pending = after.pending := by rw [hBefEq]; rfl
  have hAfterEq : ({ mid with upper := after.upper } : Layers) = after := by
    have h : ({ mid with upper := after.upper } : Layers) = ⟨before.lower, after.upper, before.pending⟩ := rfl
    rw [h, hLowerEq, hPendEq]
  have hUnbReach :
      PollReach tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst
        (chainApi (pairApi a₃ (udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
          (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)))))
        mid after := by
    rw [← hAfterEq]
    exact Reach.call (now := s.stack.last_now) (q := .inr .unblock) (x := .inr true) Reach.start trivial
      (chainScheduleApi.call_unblock hUnbPairJoined)
  exact ⟨after, ⟨rowsAgree, rfl⟩, unblockStep hUnbReach hChain2⟩

/-- Unpack `outerChainInv_of_native_socket_sync_atomic` directly to `LayerStatesLive`. -/
theorem layerStatesLive_of_native_socket_sync_atomic
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ Q₃ A₃ : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {a₃ : Api TcpState Q₃ A₃}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : TcpState → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ UdpLayerSim.Bl UdpLayerSim.Ab UdpLayerSim.Ur UdpLayerSim.Rd}
    {rd₄ : PollUdpReading UdpLayerSim.Bl UdpLayerSim.Ab UdpLayerSim.Ur UdpLayerSim.Rd
      UdpPullCall UdpPullAnswer}
    {b₄ : Nat} {Rel₄ : UdpState → List E₄ → List UdpPullHistoryItem → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)} {initial before : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃
      (udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (unblockStep : ∀ {pre post},
      PollReach tcp udp (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst
        (chainApi (pairApi a₃ (udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
          (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))))) pre post →
      OuterChainInv bundle pre → OuterChainInv bundle post)
    (tcpSync : s.cx.device_ip_mtu ≠ ss.tcp.host.device_mtu →
      TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
        (fun state history => ∃ log, Rel₃ state log history))
    (udpStaged : ∀ {addrs' uPre uSized uDrained uChecked tMtu h₄},
      (∃ log, Rel₄ ss.udp.udp log h₄) →
      SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu →
      ∃ reports : List Ab, ∃ log', Rel₄ uChecked log' (h₄ ++ pullHistoryOfReports reports))
    (live : LayerStatesLive bundle before)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control before)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ after,
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        s ss' control after ∧
      LayerStatesLive bundle after := by
  obtain ⟨after, kept, outer⟩ :=
    outerChainInv_of_native_socket_sync_atomic rows unblockStep tcpSync udpStaged live.outerInv related run
  exact ⟨after, kept, layerStatesLive_of_outerChainInv outer⟩

end AtomicWholeSyncBridge

#print axioms _root_.Machines.Calls.Reach.withGuardedSocketSyncCalls
#print axioms with_guarded_config_api
#print axioms guarded_to_open_addressed_config_api
#print axioms udp_set_sources_guarded_reaches_joined
#print axioms udp_set_sizes_guarded_reaches_joined
#print axioms udp_check_sources_guarded_reaches_joined
#print axioms tcp_set_device_mtu_guarded_reaches_joined
#print axioms outerChainInv_of_guarded_socket_sync_from
#print axioms layerStatesLive_of_reach_configured_transport_with_guarded_sync
#print axioms pullHistoryOfReports_upperOnly
#print axioms pair_upper_only_second_step
#print axioms chain_upper_only_step
#print axioms outerChainInv_of_native_socket_sync_atomic
#print axioms layerStatesLive_of_native_socket_sync_atomic

end StackGlue.Poll
