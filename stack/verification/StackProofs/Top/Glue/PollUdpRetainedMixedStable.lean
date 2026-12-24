import StackProofs.Top.Glue.PollUdpRetainedMixedRecheck
import StackProofs.Top.Glue.PollUdpConfiguredCalls
import StackProofs.Top.Glue.PollUdpConfiguredMeets
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrame

/-! Retained-event stable UDP relation (`RetainedUdpStable`) carrying original
pending requests and accepted-source provenance across public enqueues, first
slow-sync refresh from `UdpConfiguredStable`, repeated slow-sync refresh
directly from `RetainedUdpStable` (after another `configure` or
`set_addressing`), and unchanged-source recovery of `UdpConfiguredStable` and
configured history projections. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev uRowsStab {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

section RetainedUdpStableRelation

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Concrete row-level backing of a stable retained-event UDP state:
either an unchanged configured state (`configured`) or a post-refresh
post-`unblocked` state backed directly by `RetainedRefreshPreservation` at `u`
(`refreshed`), with zero `QueueSourcesCompatible` or `NoDriftOrLostOnReceipt`
restriction. -/
inductive RetainedUdpBody (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (u : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  | configured (lCfg : List UdpConfiguredEvent)
      (hMap : l = lCfg.map RetainedUdpEvent.configured)
      (stable : UdpConfiguredStable mem c₀ facts₀ n u lCfg h q tagged) :
      RetainedUdpBody mem c₀ facts₀ n u l h q tagged
  | refreshed (cOld : Cfg) (lvNew : UdpLiveCfg) (uPre : UdpState)
      (lPre : List RetainedUdpEvent) (qPre : RunWithConfig)
      (hOkOld : CfgOk cOld)
      (hCntPre : (uRowsStab mem).count uPre.rows = ok n)
      (hPreTags : TableAcceptedTags mem n uPre)
      (hLog : l = lPre ++ [.refresh lvNew])
      (hQ : q = { res := qPre.res, live := some lvNew })
      (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew uPre u lPre h qPre n tagged)
      (hUnblocked : u.deferred_at = core.num.U64.MAX) :
      RetainedUdpBody mem c₀ facts₀ n u l h q tagged

/-- Stable retained-event UDP relation carrying original pending requests
(`q.res.pending` / `tagged`), accepted-source provenance (`accepted`), live
rows, `ReportSlotSound`, and an explicit `retainedUdpForm` history `(l, h)`. -/
structure RetainedUdpStable (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (u : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  body : RetainedUdpBody mem c₀ facts₀ n u l h q tagged
  accepted : RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n u tagged
  slotSound : q.res.ReportSlotSound

/-- Existential history-indexed form matching `UdpConfiguredStableRel`. -/
def RetainedUdpStableRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (u : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) : Prop :=
  ∃ q tagged, RetainedUdpStable mem c₀ facts₀ n u l h q tagged

/-- Lossless lift of any `UdpConfiguredStable` state into `RetainedUdpStable`. -/
theorem RetainedUdpStable.of_configured
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {lCfg : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n u lCfg h q tagged) :
    RetainedUdpStable mem c₀ facts₀ n u (lCfg.map RetainedUdpEvent.configured) h q tagged := by
  obtain ⟨hRun, hKept⟩ := udpConfiguredForm_lift_retained st.run st.kept
  exact ⟨hRun, hKept, .configured lCfg rfl st, st.body.toTableAccepted, st.slotSound⟩

/-- Fresh `Udp.new` starts in `RetainedUdpStable` at empty log and boundary
history with vacuously empty `RetainedTableAccepted`. -/
theorem retainedUdpStable_of_new
    (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsLawful (uRowsStab mem))
    (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas UM U P Rows Addr) (s₀ : UdpState)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts),
      facts₀ = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount (uRowsStab mem) arenas.rows) ephemeral_draw ∧
      LayerFactsOf c₀ facts₀ ∧
      FactsMatchesBase facts₀ c₀ ∧
      c₀.slotCount = Udp.Host.udpSlotCount (uRowsStab mem) arenas.rows ∧
      RetainedUdpStableRel mem c₀ facts₀ n s₀ [] [] := by
  obtain ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots, q, tagged, hSt⟩ :=
    udpConfiguredStableRel_of_new mem hRows config host arenas s₀ start
  exact ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots, q, tagged, .of_configured hSt⟩

/-- Public enqueue (`Udp.call ... (.Send req)`) from a configured stable state
carries the accepted entry into `RetainedUdpStable` across every FIFO row. -/
theorem RetainedUdpStable.send_public_enqueue
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {lCfg : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s lCfg h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsStab mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8) :
    ∃ x next q' es nextTagged,
      Udp.call mem s now (.Send req) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (lCfg ++ es)
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (x, out)))]) q' nextTagged ∧
      RetainedTableAccepted mem (cfgWithLive c₀ q'.live) q'.res n next nextTagged ∧
      RetainedUdpStable mem c₀ facts₀ n next ((lCfg ++ es).map RetainedUdpEvent.configured)
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (x, out)))]) q' nextTagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, q', es, nextTagged, hCall, st', hLive⟩ :=
    st.send metaLaw payload rows lf now req out
  exact ⟨x, next, q', es, nextTagged, hCall, st', st'.body.toTableAccepted, .of_configured st', hLive⟩

/-- Unconditional first whole-call `InterfaceOf.sync_sockets_slow` derivation
into `RetainedUdpStable` directly from `RetainedSyncSlowRefresh` — carrying
exact configure and refresh observations, original pending requests, accepted
sources, live rows, and `UdpSocketTableInv` with ZERO `QueueSourcesCompatible`
or `NoDriftOrLostOnReceipt` premise. -/
theorem retainedUdpStable_of_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q0 : RunWithConfig} {tagged0 : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (sources : StackUdpSourcesValid s.stack)
    (stable : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (hAcc0 : RetainedTableAccepted udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ q0.live)
      q0.res n ss.udp.udp tagged0)
    (hTable : UdpSocketTableInv udp ss.udp)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ d uPreOut,
      RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d ∧
      RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
        (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live) d.lvFinal uPreOut ss'.udp.udp
        ((l ++ [UdpConfiguredEvent.configure (udpSizedLive c₀ q0.live s.stack)]).map RetainedUdpEvent.configured)
        h (udpSizedRun c₀ q0 s.stack) n tagged0 ∧
      TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPreOut ∧
      RetainedUdpStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l.map RetainedUdpEvent.configured ++ [.configured (.configure (udpSizedLive c₀ q0.live s.stack)), .refresh d.lvFinal])
        h
        { res := q0.res, live := some d.lvFinal } tagged0 ∧
      UdpSocketTableInv udp ss'.udp ∧
      ss'.udp.udp.send_error = ss.udp.udp.send_error ∧
      ss'.udp.udp.deferred_at = core.num.U64.MAX := by
  obtain ⟨d, ref⟩ := retained_refresh_of_sync_sockets_slow storage addresses sources stable returned
  have hRowsOk := udpRowsOkOfLawful storage.rows
  have hSized : CfgOk (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live) := by
    have old := ref.before.body.config.cfg_ok
    have cap : (cfgWithLive c₀ q0.live).cap = c₀.cap := by cases q0.live <;> rfl
    exact ⟨cap ▸ old.min_receive_buffer, old.s4_not_group, old.s6_not_group, old.addrs4, old.addrs6_not_group⟩
  obtain ⟨uPreOut, presOut, hCntPreOut, hPreTagsLift, _, hDefOut, _, _⟩ :=
    ref.pres.after_unblocked hRowsOk stable.body.count ref.unblockedStep
  have hSendAcc0 : RetainedSendingAccepted (cfgWithLive c₀ q0.live) q0.res.udp.sending :=
    (retainedSendingAccepted_of_configured_runs (factsMatchesBase_of_layerFactsOf layerFacts) stable.run).mono
      (fun _ h => h)
  have hSendAccSized : RetainedSendingAccepted (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live)
      (udpSizedRun c₀ q0 s.stack).res.udp.sending := hSendAcc0.mono fun _ hp => hp
  have hViews : TableAcceptedViews udp.fictionet_layer_udpmemoryMemoryInst n (syncedUdp s ss.udp.udp d.addrs') :=
    TableAcceptedViews.of_tableAccepted stable.body.count hAcc0
  have hAccChecked := retainedTableAccepted_of_checkSourcesReceipt ref.pres.receipt
    hSendAccSized hViews.toTableAcceptedTags
  have hAccOut := retainedTableAccepted_after_unblocked hRowsOk ref.pres.receipt.count hAccChecked ref.unblockedStep
  have hPreTagsOut : TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPreOut :=
    hPreTagsLift hViews.toTableAcceptedTags
  have hTableOut : UdpSocketTableInv udp ss'.udp :=
    PollFrameInvariant.of_tableInv udp hTable
      (sync_sockets_slow_pollFrame storage.rows ⟨n, stable.body.count⟩ returned)
  have hLogEq : l.map RetainedUdpEvent.configured ++ [.configured (.configure (udpSizedLive c₀ q0.live s.stack)), .refresh d.lvFinal] =
      ((l ++ [UdpConfiguredEvent.configure (udpSizedLive c₀ q0.live s.stack)]).map RetainedUdpEvent.configured) ++ [.refresh d.lvFinal] := by
    simp [List.map_append, List.append_assoc]
  refine ⟨d, uPreOut, ref, presOut, hPreTagsOut,
    { run := by rw [hLogEq]; exact presOut.run
      kept := by rw [hLogEq]; exact presOut.kept
      body := .refreshed (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live) d.lvFinal uPreOut
        ((l ++ [UdpConfiguredEvent.configure (udpSizedLive c₀ q0.live s.stack)]).map RetainedUdpEvent.configured) (udpSizedRun c₀ q0 s.stack)
        hSized hCntPreOut hPreTagsOut hLogEq rfl presOut hDefOut
      accepted := hAccOut
      slotSound := stable.slotSound },
    hTableOut, ref.outOwed, hDefOut⟩

/-- Next real slow-sync refresh when the input is ALREADY `RetainedUdpStable`
after a prior drift or withdrawal (e.g., after another `configure` or
`set_addressing` before the next poll): consumes the retained row state
directly, supports repeated drift, withdrawal, or address return, preserves
`UdpSocketTableInv` and `RetainedTableAccepted`, and appends `.refresh lv₂`
to the `retainedUdpForm` history with ZERO `QueueSourcesCompatible` or
`NoDriftOrLostOnReceipt` premise. -/
theorem retainedUdpStable_of_retained_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {lv₁ : UdpLiveCfg} {uPre₁ : UdpState}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {lPre : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {qPre : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (hOkOld : CfgOk cOld)
    (hCntPre₁ : (uRowsStab udp.fictionet_layer_udpmemoryMemoryInst).count uPre₁.rows = ok n)
    (hPreTags₁ : TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPre₁)
    (hCap0 : cOld.cap = c₀.cap) (hEph0 : cOld.ephemeralKey = c₀.ephemeralKey)
    (hSlots0 : cOld.slotCount = c₀.slotCount) (hBoot0 : cOld.boot = c₀.boot)
    (hStable : RetainedUdpStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp
      (lPre ++ [.refresh lv₁]) h { res := qPre.res, live := some lv₁ } tagged)
    (pres₁ : RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
      cOld lv₁ uPre₁ ss.udp.udp lPre h qPre n tagged)
    (hTable : UdpSocketTableInv udp ss.udp)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let lv₂ : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
        s6 := s.stack.sources.2, addrs := addressListsOf s.stack.addresses,
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
    ∃ uPre₂,
      RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
        { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } lv₂ uPre₂ ss'.udp.udp
        (lPre ++ [.refresh lv₁]) h { res := qPre.res, live := some lv₁ } n tagged ∧
      TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPre₂ ∧
      RetainedUdpStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        ((lPre ++ [.refresh lv₁]) ++ [.refresh lv₂]) h
        { res := qPre.res, live := some lv₂ } tagged ∧
      UdpSocketTableInv udp ss'.udp ∧
      ss'.udp.udp.send_error = ss.udp.udp.send_error ∧
      ss'.udp.udp.deferred_at = core.num.U64.MAX := by
  intro lv₂
  have hRowsOk := udpRowsOkOfLawful storage.rows
  obtain ⟨addrs', uChecked, tMtu, steps⟩ := sync_sockets_slow_factor returned
  have hReads := addresses _ _ _ steps.setAddresses
  have hOk₂ : CfgOk (cfgWithLive c₀ (some lv₂)) := by
    have hT := sources.targetCfgOk (live := c₀) (hCap0 ▸ hOkOld.min_receive_buffer)
    exact ⟨hT.min_receive_buffer, hT.s4_not_group, hT.s6_not_group,
      hT.addrs4, hT.addrs6_not_group⟩
  have hOkOld' : CfgOk { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } :=
    ⟨hOkOld.min_receive_buffer, hOkOld.s4_not_group, hOkOld.s6_not_group,
     hOkOld.addrs4, hOkOld.addrs6_not_group⟩
  have hRec₂ := pres₁.receipt.recheck_again (uBase := syncedUdp s ss.udp.udp addrs') (c₂ := cfgWithLive c₀ (some lv₂)) (UdpLayerRfc.Lawful.of_chain storage.metas) storage.rows hRowsOk
    hPreTags₁ hOk₂ hCap0.symm hEph0.symm hSlots0.symm hBoot0.symm
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hReads steps.checkSources
  have hPresChecked : RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
      { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } lv₂ uPre₁ uChecked
      (lPre ++ [.refresh lv₁]) h { res := qPre.res, live := some lv₁ } n tagged :=
    retained_refresh_of_checkSourcesReceipt hRec₂ hStable.run hStable.kept
  have hPair := steps.unblocked s.stack.turn initControl.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hPair
  obtain ⟨_, _, hPair⟩ := Library.bind_ok_inv hPair
  obtain ⟨u, hUdpUnb, hPair⟩ := Library.bind_ok_inv hPair
  have hSameUdp : u = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj hPair)
  rw [hSameUdp] at hUdpUnb
  obtain ⟨uPre₂, presOut, hCntPre₂, hPreTagsLift₂, hErrOut, hDefOut, _, _⟩ :=
    hPresChecked.after_unblocked hRowsOk hCntPre₁ hUdpUnb
  have hPreTags₂ : TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPre₂ :=
    hPreTagsLift₂ hPreTags₁
  have hOwedOut : ss'.udp.udp.send_error = ss.udp.udp.send_error :=
    hErrOut.trans (hRec₂.sendErrorEq.trans pres₁.receipt.sendErrorEq.symm)
  have hSendAcc₁ : RetainedSendingAccepted (cfgWithLive c₀ (some lv₁)) qPre.res.udp.sending :=
    hStable.accepted.toSendingAccepted pres₁.receipt.perm pres₁.receipt.tagPresent
  have hSendAccOld : RetainedSendingAccepted { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
      qPre.res.udp.sending := hSendAcc₁.mono fun _ hp => hp
  have hAccChecked := retainedTableAccepted_of_checkSourcesReceipt hRec₂ hSendAccOld hPreTags₁
  have hAccOut := retainedTableAccepted_after_unblocked hRowsOk hRec₂.count hAccChecked hUdpUnb
  have hTableOut : UdpSocketTableInv udp ss'.udp :=
    PollFrameInvariant.of_tableInv udp hTable
      (sync_sockets_slow_pollFrame storage.rows ⟨n, pres₁.receipt.count⟩ returned)
  exact ⟨uPre₂, presOut, hPreTags₂,
    { run := presOut.run, kept := presOut.kept
      body := .refreshed { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } lv₂ uPre₂
        (lPre ++ [.refresh lv₁]) { res := qPre.res, live := some lv₁ }
        hOkOld' hCntPre₂ hPreTags₂ rfl rfl presOut hDefOut
      accepted := hAccOut, slotSound := hStable.slotSound },
    hTableOut, hOwedOut, hDefOut⟩

/-- Recover `UdpConfiguredStableRel` and `udpConfiguredForm` history projections
from `RetainedSyncSlowRefresh` whenever drift and ordinary source loss are
excluded for the queued sends that fit (`FittingNoDriftOrLostOnReceipt`). -/
theorem RetainedUdpStable.toConfiguredStable_of_noDriftOrLost
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {tagged0 : List (Usize × Udp.Host.PendingSend)} {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d)
    (hNo : FittingNoDriftOrLostOnReceipt ref.pres.receipt) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ [.configure (udpSizedLive c₀ q0.live s.stack)] ++ [.configure d.lvFinal])
      h ∧
    ss'.udp.udp.send_error = ss.udp.udp.send_error :=
  ref.toConfiguredStable_of_noDriftOrLost hNo

/-- Unchanged-source recovery: whenever target `(s4, s6, addrs)` match the
pre-check live configuration, `RetainedSyncSlowRefresh` recovers exact
`UdpConfiguredStableRel` and `udpConfiguredForm` history projections. -/
theorem RetainedUdpStable.toConfiguredStable_of_same_sources
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {tagged0 : List (Usize × Udp.Host.PendingSend)} {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d)
    (hS4 : d.lvFinal.s4 = (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live).s4)
    (hS6 : d.lvFinal.s6 = (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live).s6)
    (hAddrs : d.lvFinal.addrs = (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live).addrs)
    (hFits : ∀ p ∈ q0.res.udp.sending,
      Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ (some d.lvFinal)) [] [] p.req) p.req →
      Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ q0.live) [] [] p.req) p.req) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ [.configure (udpSizedLive c₀ q0.live s.stack)] ++ [.configure d.lvFinal])
      h ∧
    ss'.udp.udp.send_error = ss.udp.udp.send_error :=
  ref.toConfiguredStable_of_same_sources hS4 hS6 hAddrs hFits

end RetainedUdpStableRelation

#print axioms RetainedUdpStable.of_configured
#print axioms retainedUdpStable_of_new
#print axioms RetainedUdpStable.send_public_enqueue
#print axioms retainedUdpStable_of_sync_sockets_slow
#print axioms retainedUdpStable_of_retained_sync_sockets_slow
#print axioms RetainedUdpStable.toConfiguredStable_of_noDriftOrLost
#print axioms RetainedUdpStable.toConfiguredStable_of_same_sources

end StackGlue.Poll
