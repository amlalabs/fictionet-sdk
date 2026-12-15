import StackProofs.Top.Glue.PollUdpRetainedReachability
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollInitialSockets
import FictionetStack.Groups.iface_InterfaceOf_configure
import FictionetStack.Groups.sockets_udp_calls_ends_of

/-! Constructor base case, public-transition inductive invariant preservation,
symbolic `SocketSet` facade audit (`sockets.udp_calls.ends_of`), and exact
equivalence between exclusion of `ordinaryHeldImplicitDrift`/`ordinaryLost` on
post-drain `RetainedCheckSourcesReceipt`s and `NativeUdpSyncSurvivorsCompatible`
(feeding `stagedUdpSyncBatchStep_of_evolvedUdp_survivors`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ConstructorAndPublicTransitions

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Constructor base case from `InterfaceOf.new`, `Udp.new`, and `SocketSet.new`:
establishes `StackUdpSourcesValid s.stack`, initial `Sim` with empty sending
queue (`q₀.sending = []`), vacuous `QueueSourcesCompatible` for every target
configuration `cNew`, and `c₀.boot = boot` (excluding both bootstrap
classifications whenever `boot = .Off`). -/
theorem constructor_retained_audit_base
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32}
    {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : UdpState} {udpEntries : UE} {caps : sockets.Capacities} {ss : Sockets}
    {boot : Bootstrap}
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hBoot : udp.fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok boot)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startUdp : Udp.new udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    let mem := udp.fictionet_layer_udpmemoryMemoryInst
    let ad : UdpEffect.AddressLists :=
      { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 udpArenas.addresses) (Slice.new U32),
        v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 udpArenas.addresses) (Slice.new U128),
        any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip udpArenas.addresses) false }
    let c₀ : Cfg :=
      { s4 := Udp.Host.readOr (source4_of mem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4,
        s6 := udpHost.source6, z4 := udpHost.size4_max, z6 := udpHost.size6_max,
        cap := udpCfg.payload_bytes.val, ephemeralKey := udpHost.ephemeral_key,
        slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows,
        addrs := ad, boot := boot }
    let q₀ : Udp.Host.Run := { host := { ports := [] }, sending := [], errors := [] }
    StackUdpSourcesValid s.stack ∧
    ss.udp.udp = udpState ∧
    c₀.boot = boot ∧
    (∃ n, CfgOk c₀ ∧ Sim mem c₀ ss.udp.udp q₀ [] n) ∧
    (∀ cNew : Cfg, QueueSourcesCompatible cNew q₀) := by
  have hValid := iface_new_udpSourcesValid ifaceNew
  have hFields := socket_set_new_fields sockNew
  obtain ⟨n, hOk, hSim, _, _⟩ :=
    UdpLayerSim.new_sim udp.fictionet_layer_udpmemoryMemoryInst hRows udpCfg udpHost udpArenas udpState hBoot startUdp
  refine ⟨hValid, hFields.udpLayerEq, rfl, ⟨n, hOk, hFields.udpLayerEq ▸ hSim⟩, fun _ p hp => by cases hp⟩

/-- Public `InterfaceOf.configure` either rejects (leaving `s.stack` unchanged)
or commits with `StackUdpSourcesValid s'.stack` when the evolved native IP
relation holds on the returned IP state. Because `InterfaceOf.configure` acts
only on `self` and never inspects `SocketSet`, discharging source compatibility
for non-empty queued ordinary sends requires a queue-level invariant across the
subsequent `sync_sockets_slow`. -/
theorem iface_configure_preserves_udpSourcesValid
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {six : FictionetSpec.Ip.Host.Whole.Six}
    {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s s' : iface.InterfaceOf R MB} {applied : Bool}
    {addr : iface.Addressing} {log : List IpEvolvedEv} {h : List IpLayerTop.IpEv}
    (valid : StackUdpSourcesValid s.stack)
    (hCfg : iface.InterfaceOf.configure s addr = ok (applied, s'))
    (relOut : IpNativeEvolvedRel c e4 g4 g6 six ctor s'.stack.ip log h) :
    StackUdpSourcesValid s'.stack ∧ (applied = false → s'.stack = s.stack) := by
  unfold iface.InterfaceOf.configure at hCfg
  obtain ⟨⟨b, st'⟩, hSt, hTail⟩ := Library.bind_ok_inv hCfg
  change (if b = true then
      ok (true, { s with cx := { s.cx with addressing := addr }, changed := false, stack := st' })
    else ok (false, { s with stack := st' })) = ok (applied, s') at hTail
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨rfl, rfl⟩ := hTail
    have hSame := (stack_configure_return_fields hSt).1 rfl
    exact ⟨hSame ▸ valid, fun _ => hSame⟩
  | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨rfl, rfl⟩ := hTail
    exact ⟨relOut.configure_udpSourcesValid valid hSt, fun hF => by cases hF⟩

/-- Any survivor-monotone transition (`∀ p ∈ q'.sending, p ∈ q.sending`) —
including every drained `sync_sockets_slow` prefix in
`sync_sockets_slow_retained_check_sources_readback` — inductively preserves
empty sending queues, explicit-source-only queues, and host-address subset
invariants on queued nonzero sources. -/
theorem survivor_monotone_preserves_queue_invariants
    {q q' : Udp.Host.Run} (hSub : ∀ p ∈ q'.sending, p ∈ q.sending) :
    (q.sending = [] → q'.sending = []) ∧
    ((∀ p ∈ q.sending, p.req.source ≠ none) → ∀ p ∈ q'.sending, p.req.source ≠ none) ∧
    (∀ S : Udp.Host.Address → Prop,
      (∀ p ∈ q.sending, ∀ a, p.source = some a → a.zero = false → S a) →
      ∀ p ∈ q'.sending, ∀ a, p.source = some a → a.zero = false → S a) := by
  refine ⟨fun hEmpty => ?_, fun hExp p hp => hExp p (hSub p hp),
    fun S hS p hp a ha hNz => hS p (hSub p hp) a ha hNz⟩
  cases hs : q'.sending with
  | nil => rfl
  | cons p _ =>
    have hm := hSub p (by rw [hs]; exact List.mem_cons_self)
    rw [hEmpty] at hm; cases hm

private theorem zero_v4_array_is_zero :
    (toAddress (.V4 (Array.repeat 4#usize 0#u8))).zero = true := by
  have hrep : (Array.repeat 4#usize 0#u8).val = [0#u8, 0#u8, 0#u8, 0#u8] := by decide
  simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hrep]

private theorem zero_v6_array_is_zero :
    (toAddress (.V6 (Array.repeat 16#usize 0#u8))).zero = true := by
  have hrep : (Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := by decide
  simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hrep]

/-- Symbolic audit of the public `SocketSet` UDP facade's address-selection
helper (`sockets.udp_calls.ends_of`):
1. When both `to.local = none` and `row.address = none`, `ends_of` stores the
   unspecified zero address of `to.remote.address`'s family (`(toAddress loc).zero = true`)
   rather than freezing a nonzero default host address.
2. When `to.local = some l`, `ends_of` stores `l` explicitly.
3. When `to.local = none` and `row.address = some l`, `ends_of` stores the
   socket's explicitly bound address `l`. -/
theorem udpSockets_ends_of_symbolic_audit
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    {loc rem : fictionet_core.addresses.Address} {sc : SourceCheck}
    (hOk : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits =
      ok (.Ok (loc, rem, sc))) :
    rem = to_.remote.address ∧
    (to_.local = none → row.address = none → (toAddress loc).zero = true) ∧
    (∀ l, to_.local = some l → loc = l) ∧
    (∀ l, to_.local = none → row.address = some l → loc = l) := by
  rcases limits with ⟨lim4, lim6⟩
  unfold sockets.udp_calls.ends_of at hOk
  split at hOk
  · cases Library.ok_inj hOk
  · cases hRem : to_.remote.address with
    | V4 r =>
      rw [hRem] at hOk
      simp only [lift, bind_ok] at hOk
      split at hOk
      · cases Library.ok_inj hOk
      · change (if size > lim4 then _ else _) = ok (core.result.Result.Ok (loc, rem, sc)) at hOk
        split at hOk
        · cases Library.ok_inj hOk
        · cases hLoc : to_.local with
          | none =>
            rw [hLoc] at hOk
            cases hRowA : row.address with
            | none =>
              rw [hRowA] at hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
              exact ⟨rfl, (fun _ _ => zero_v4_array_is_zero), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            | some a =>
              rw [hRowA] at hOk
              cases a with
              | V4 u =>
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
                exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => (Option.some.inj h))⟩
              | V6 _ => cases Library.ok_inj hOk
          | some a =>
            rw [hLoc] at hOk
            cases a with
            | V4 u =>
              obtain ⟨sc', _, hTail⟩ := Library.bind_ok_inv hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hTail))
              exact ⟨rfl, (fun h _ => by cases h), (fun _ h => (Option.some.inj h)), (fun _ h _ => by cases h)⟩
            | V6 _ => cases Library.ok_inj hOk
    | V6 r =>
      rw [hRem] at hOk
      simp only [lift, bind_ok] at hOk
      split at hOk
      · cases Library.ok_inj hOk
      · change (if size > lim6 then _ else _) = ok (core.result.Result.Ok (loc, rem, sc)) at hOk
        split at hOk
        · cases Library.ok_inj hOk
        · cases hLoc : to_.local with
          | none =>
            rw [hLoc] at hOk
            cases hRowA : row.address with
            | none =>
              rw [hRowA] at hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
              exact ⟨rfl, (fun _ _ => zero_v6_array_is_zero), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            | some a =>
              rw [hRowA] at hOk
              cases a with
              | V4 _ => cases Library.ok_inj hOk
              | V6 u =>
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
                exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => (Option.some.inj h))⟩
          | some a =>
            rw [hLoc] at hOk
            cases a with
            | V4 _ => cases Library.ok_inj hOk
            | V6 u =>
              obtain ⟨sc', _, hTail⟩ := Library.bind_ok_inv hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hTail))
              exact ⟨rfl, (fun h _ => by cases h), (fun _ h => (Option.some.inj h)), (fun _ h _ => by cases h)⟩

end ConstructorAndPublicTransitions

section NativeSyncConnection

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Exact symbolic inductive exclusion obligation at native `sync_sockets_slow`
boundaries: for every drained `RetainedCheckSourcesReceipt`, every surviving
queued entry excludes both `ordinaryHeldImplicitDrift` and `ordinaryLost`
(equivalently, lies in `{bootstrapActive, bootstrapRevoked, ordinaryHeldCurrent}`). -/
def RetainedSyncExclusionObligation
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c : Cfg) (facts : Udp.Host.Facts) (n : Usize) : Prop :=
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  ∀ {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
    LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
    UdpConfiguredStable mem c facts n ss.udp.udp log history q tagged →
    SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
    UdpConfiguredRel mem c facts n uDrained log' history' q' pending →
    HasPendingSources mem c uDrained q' (Machines.Calls.ups (projectUdpHistory history')) n pending
      s.stack.sources.1 s.stack.sources.2 (addressListsOf s.stack.addresses) →
    (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
    ∀ (rec : RetainedCheckSourcesReceipt mem (cfgWithLive c q'.live)
      (nativeUdpSourceTarget s.stack (cfgWithLive c q'.live))
      uDrained uChecked q'.res (Machines.Calls.ups (projectUdpHistory history')) n pending),
      NoDriftOrLostOnReceipt rec

private theorem target_cfg_eq_nativeUdpSourceTarget {st : Stack R MB} {c : Cfg} {lv : Option UdpLiveCfg} :
    let cOld := cfgWithLive c lv
    let ad := addressListsOf st.addresses
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of st.sources.1 ad, s6 := st.sources.2,
        addrs := ad, z4 := cOld.z4, z6 := cOld.z6 }
    cfgWithLive c (some lvNew) = nativeUdpSourceTarget st cOld := by
  cases lv <;> rfl

/-- Exact bidirectional equivalence connecting the symbolic retained-status
exclusion audit to `PollConfiguredEvolvingUdpSync.NativeUdpSyncSurvivorsCompatible`. -/
theorem nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) :
    NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n ↔
    RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n := by
  constructor
  · intro hCompat s ss ss' log history q tagged addrs uPre uSized uDrained uChecked tMtu
      log' history' q' pending hLow hSock hValid hStab hSteps hRel' hPend' hSub rec
    exact (rec.queueSourcesCompatible_iff_no_drift_or_lost).mp
      (hCompat hLow hSock hValid hStab hSteps hRel' hPend' hSub)
  · intro hExcl s ss ss' log history q tagged addrs uPre uSized uDrained uChecked tMtu
      log' history' q' pending hLow hSock hValid hStab hSteps hRel' hPend' hSub
    have hRec0 := udp_check_sources_retained_readback storage.metas storage.rows hRel' hPend'
      (Or.inl hSteps.postDrainEmpty) hSteps.checkSources
    dsimp only at hRec0
    rw [target_cfg_eq_nativeUdpSourceTarget] at hRec0
    exact (hRec0.queueSourcesCompatible_iff_no_drift_or_lost).mpr
      (hExcl hLow hSock hValid hStab hSteps hRel' hPend' hSub hRec0)

/-- Symbolic discharge 1: empty surviving queues at `sync_sockets_slow` (for
example, pure `PollSequence` runs or pre-reconfiguration drains) discharge
`NativeUdpSyncSurvivorsCompatible` unconditionally. -/
theorem nativeUdpSyncSurvivorsCompatible_of_empty_survivors
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (hEmpty : ∀ {s : iface.InterfaceOf R MB}
      {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp log history q tagged →
      SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c facts n uDrained log' history' q' pending →
      (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
      q'.res.udp.sending = []) :
    NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n := by
  rw [nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion storage]
  intro s ss ss' log history q tagged addrs uPre uSized uDrained uChecked tMtu
    log' history' q' pending hLow hSock hValid hStab hSteps hRel' _ hSub rec
  exact (noDriftOrLost_of_empty_sending rec (hEmpty hLow hSock hValid hStab hSteps hRel' hSub)).2

/-- Symbolic discharge 2: unchanged sources and addresses across
`sync_sockets_slow` (for example, route-only or MTU-only reconfigurations)
discharge `NativeUdpSyncSurvivorsCompatible` unconditionally. -/
theorem nativeUdpSyncSurvivorsCompatible_of_same_sources
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (hSame : ∀ {s : iface.InterfaceOf R MB}
      {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp log history q tagged →
      SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c facts n uDrained log' history' q' pending →
      let cOld := cfgWithLive c q'.live
      let cNew := nativeUdpSourceTarget s.stack cOld
      cNew.s4 = cOld.s4 ∧ cNew.s6 = cOld.s6 ∧ cNew.addrs = cOld.addrs) :
    NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n := by
  rw [nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion storage]
  intro s ss ss' log history q tagged addrs uPre uSized uDrained uChecked tMtu
    log' history' q' pending hLow hSock hValid hStab hSteps hRel' hPend' _ rec
  obtain ⟨hS4, hS6, hAddrs⟩ := hSame hLow hSock hValid hStab hSteps hRel'
  have hOkOld : CfgOk (cfgWithLive c q'.live) := by
    obtain ⟨_, _, _, _, hMode⟩ := hPend'
    cases hMode with
    | normal _ body => exact body.sim.config.cfg_ok
    | unfit _ _ _ _ _ _ body => exact body.sim.config.cfg_ok
  exact (noDriftOrLost_of_same_sources rec hOkOld hS4 hS6 hAddrs).1

/-- Symbolic discharge 3 (minimal open-obligation form): retaining every
surviving nonzero ordinary source in `hostAddressesOf cNew` (excluding
`ordinaryLost`) together with preserving family defaults or restricting
surviving ordinary sends to explicit sources (excluding
`ordinaryHeldImplicitDrift`) discharges `NativeUdpSyncSurvivorsCompatible`. -/
theorem nativeUdpSyncSurvivorsCompatible_of_retained_and_default_or_explicit
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (hRetain : ∀ {s : iface.InterfaceOf R MB}
      {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp log history q tagged →
      SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c facts n uDrained log' history' q' pending →
      (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
      ∀ p ∈ q'.res.udp.sending, ∀ a, p.source = some a → a.zero = false →
        a ∈ hostAddressesOf (nativeUdpSourceTarget s.stack (cfgWithLive c q'.live)))
    (hImplicit : ∀ {s : iface.InterfaceOf R MB}
      {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
      UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp log history q tagged →
      SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c facts n uDrained log' history' q' pending →
      (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
      ∀ p ∈ q'.res.udp.sending, ∀ a, p.source = some a → a.zero = false → p.req.source = none →
        (sendFactsOf (nativeUdpSourceTarget s.stack (cfgWithLive c q'.live)) [] [] p.req).chosenSource = some a) :
    NativeUdpSyncSurvivorsCompatible (R := R) (MB := MB) tcp udp c facts n := by
  rw [nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion storage]
  intro s ss ss' log history q tagged addrs uPre uSized uDrained uChecked tMtu
    log' history' q' pending hLow hSock hValid hStab hSteps hRel' _ hSub rec
  exact (noDriftOrLost_of_retained_and_default_or_explicit rec
    (hRetain hLow hSock hValid hStab hSteps hRel' hSub)
    (hImplicit hLow hSock hValid hStab hSteps hRel' hSub)).1

/-- Direct staged batch-step adapter: `RetainedSyncExclusionObligation` yields
`StagedUdpSyncBatchStepWhen` directly via `stagedUdpSyncBatchStep_of_evolvedUdp_survivors`. -/
theorem stagedUdpSyncBatchStep_of_retainedExclusion
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (hExcl : RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n) :
    StagedUdpSyncBatchStepWhen tcp udp (StackUdpSourcesValid (R := R) (MB := MB))
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n) :=
  stagedUdpSyncBatchStep_of_evolvedUdp_survivors storage addresses layerFacts
    ((nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion storage).mpr hExcl)

end NativeSyncConnection

#print axioms constructor_retained_audit_base
#print axioms iface_configure_preserves_udpSourcesValid
#print axioms survivor_monotone_preserves_queue_invariants
#print axioms udpSockets_ends_of_symbolic_audit
#print axioms nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion
#print axioms nativeUdpSyncSurvivorsCompatible_of_empty_survivors
#print axioms nativeUdpSyncSurvivorsCompatible_of_same_sources
#print axioms nativeUdpSyncSurvivorsCompatible_of_retained_and_default_or_explicit
#print axioms stagedUdpSyncBatchStep_of_retainedExclusion

end StackGlue.Poll
