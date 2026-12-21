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
      (hQuiet : u.send_error = none)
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

/-- Lossless lift of any `UdpConfiguredStable` state carrying
`RetainedTableAccepted` into `RetainedUdpStable`. -/
theorem RetainedUdpStable.of_configured
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {lCfg : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n u lCfg h q tagged)
    (hAcc : RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n u tagged) :
    RetainedUdpStable mem c₀ facts₀ n u (lCfg.map RetainedUdpEvent.configured) h q tagged := by
  obtain ⟨hRun, hKept⟩ := udpConfiguredForm_lift_retained st.run st.kept
  exact ⟨hRun, hKept, .configured lCfg rfl st, hAcc, st.slotSound⟩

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
  intro v4 v6 s4
  obtain ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots, ⟨q, tagged, hSt⟩⟩ :=
    udpConfiguredStableRel_of_new mem hRows config host arenas s₀ start
  have hAcc : RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n s₀ tagged := by
    intro j sock hj hRow
    obtain ⟨es, met, pay, hTx⟩ := (hSt.body.fifo j sock hj hRow).tx
    have hLen : es.length = (pendingAtRow j tagged).length := by
      simpa [List.length_map] using List.Forall₂.length_eq hTx.sends
    have hNil : pendingAtRow j tagged = [] := by
      have hRun0 := hSt.run
      generalize hLEq : ([] : List UdpConfiguredEvent) = l0 at hRun0
      cases hRun0 with
      | nil hInit =>
        have hTagNil : tagged = [] := List.eq_nil_of_map_eq_nil (by rw [hInit.2] at hSt; exact hSt.body.queueMap)
        simp [pendingAtRow, hTagNil]
      | snoc _ _ => exact absurd hLEq.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    refine ⟨es, met, pay, hTx.view, hLen, fun k _ hkp => by rw [hNil] at hkp; cases hkp⟩
  exact ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots, q, tagged, RetainedUdpStable.of_configured hSt hAcc⟩

/-- Build `RetainedTableAccepted` on any `UdpConfiguredStable` state whose
configured rows carry accepted-origin tags (`Unspecified`, `Revoked`, or `Held`
for every queued entry). -/
theorem retainedTableAccepted_of_configuredStable
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {lCfg : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hFb : FactsMatchesBase facts₀ c₀)
    (st : UdpConfiguredStable mem c₀ facts₀ n u lCfg h q tagged)
    (hTags : ∀ j sock es met pay, j.val < n.val → (uRowsStab mem).row u.rows j = ok (some sock) →
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay →
      ∀ m ∈ es, ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
        o.check = .Unspecified ∨ o.check = .Revoked ∨ o.check = .Held) :
    RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n u tagged := by
  have hSendAcc := retainedSendingAccepted_of_configured_runs hFb st.run
  intro j sock hj hRow
  obtain ⟨es, met, pay, hTx⟩ := (st.body.fifo j sock hj hRow).tx
  have hLen : es.length = (pendingAtRow j tagged).length := by
    simpa [List.length_map] using List.Forall₂.length_eq hTx.sends
  refine ⟨es, met, pay, hTx.view, hLen, fun k hk1 hk2 => ?_⟩
  set m := es[k]'hk1
  set ps := (pendingAtRow j tagged)[k]'hk2
  have hSendK : SendOf (cfgWithLive c₀ q.live) pay.val m ps.taken := by
    have := (List.forall₂_iff_get.mp hTx.sends).2 k hk1 (by simpa [List.length_map] using hk2)
    simpa using this
  have hPsMem : ps ∈ pendingAtRow j tagged := List.getElem_mem hk2
  have hTakenIn : ps.taken ∈ q.res.udp.sending := by
    rw [← st.body.agrees, ← st.body.queueMap, List.map_map]
    unfold pendingAtRow at hPsMem
    obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hPsMem
    split at heEq
    · have hE2 : e.2 = ps := Option.some.inj heEq
      exact List.mem_map.mpr ⟨e, heMem, by simp [hE2]⟩
    · cases heEq
  obtain ⟨fAcc, out, hw, hAllow, hWire⟩ :=
    hSendAcc ps.taken hTakenIn (toAddress m.local) hSendK.reported hSendK.no_options.1 hSendK.no_options.2
  have hWireLive : SameWireSendFacts fAcc
      (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap ps.request) :=
    hWire.trans (sameWireSendFacts_of_sendFactsOf c₀ (cfgWithLive c₀ q.live) [] []
      q.res.udp.host.ports q.res.udp.host.bootstrap ps.request)
  refine ⟨hSendK.reported, ⟨fAcc, out, hw, hAllow, hWireLive⟩, ?_⟩
  obtain ⟨o, ho⟩ := hSendK.outbound
  have hOk := st.body.sim.config.cfg_ok
  rcases ho.source with hcs | hbs | hrv
  · obtain ⟨_, hSF⟩ := src_facts hOk (hcs.held.imp id And.left) hcs.resolved
    have hNz := hSF.not_zero
    have hScHeld : o.check = .Held := by
      rcases hTags j sock es met pay hj hRow hTx.view m (List.getElem_mem hk1) o ho.entry with hU | hR | hH
      · exact absurd hU hcs.specified
      · exact absurd hR hcs.not_revoked
      · exact hH
    have hNamed : namedSource m.local = true := (accepted_named_source_check hOk hSF).1
    have hMem : toAddress m.local ∈ hostAddressesOf (cfgWithLive c₀ q.live) := hSF.host
    have hGrp : (toAddress m.local).groupAddress = false := by
      rcases hw.originSpec with ⟨_, _, hZ, _⟩ | ⟨_, hG, _⟩
      · rw [hZ] at hNz; cases hNz
      · exact hG
    have hNE : ps.taken.ended = false := by
      rw [hSendK.ended]; exact (revokedEntry_false ho.entry hcs.not_revoked).symm
    exact Or.inr ⟨o, .Held, ⟨by rw [← hScHeld]; exact ho.entry, hNamed, Or.inl rfl,
      ⟨fun _ => hMem, fun _ => rfl⟩⟩, hNz, hGrp, hNE⟩
  · exact Or.inl ⟨o, Or.inl (by rw [← hbs.unspecified]; exact ho.entry), hbs.asked, hbs.v4, hbs.zero⟩
  · exact Or.inl ⟨o, Or.inr (by rw [← hrv.revoked]; exact ho.entry), hrv.boot.asked, hrv.boot.v4, hrv.boot.zero⟩

/-- Public enqueue (`Udp.call ... (.Send req)`) from a configured stable state
carries the accepted entry into `RetainedUdpStable` across every FIFO row. -/
theorem RetainedUdpStable.send_public_enqueue
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {lCfg : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hFb : FactsMatchesBase facts₀ c₀)
    (st : UdpConfiguredStable mem c₀ facts₀ n s lCfg h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsStab mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (hTagsAfter : ∀ x next, Udp.call mem s now (.Send req) out = ok (x, next, out) →
      ∀ j sock es met pay, j.val < n.val → (uRowsStab mem).row next.rows j = ok (some sock) →
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx es met pay →
        ∀ m ∈ es, ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
          o.check = .Unspecified ∨ o.check = .Revoked ∨ o.check = .Held) :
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
  have hAcc' := retainedTableAccepted_of_configuredStable hFb st' (hTagsAfter x next hCall)
  exact ⟨x, next, q', es, nextTagged, hCall, st', hAcc', RetainedUdpStable.of_configured st' hAcc', hLive⟩

/-- Unconditional first whole-call `InterfaceOf.sync_sockets_slow` derivation
into `RetainedUdpStable` directly from `RetainedSyncSlowRefresh` — carrying
exact configure/drain/refresh observations, original pending requests, accepted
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
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (sources : StackUdpSourcesValid s.stack)
    (stable : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (hAcc0 : RetainedTableAccepted udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ q0.live)
      q0.res n ss.udp.udp tagged0)
    (hTable : UdpSocketTableInv udp ss.udp)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ d uPreOut,
      RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d ∧
      RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
        (cfgWithLive c₀ d.qDrained.live) d.lvFinal uPreOut ss'.udp.udp
        ((l ++ d.drainEvents).map RetainedUdpEvent.configured)
        (h ++ pullHistoryOfReports d.reports) d.qDrained n d.taggedDrained ∧
      TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPreOut ∧
      RetainedUdpStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l.map RetainedUdpEvent.configured ++ d.addedRetainedEvents)
        (h ++ pullHistoryOfReports d.reports)
        { res := d.qDrained.res, live := some d.lvFinal } d.taggedDrained ∧
      UdpSocketTableInv udp ss'.udp ∧
      ss'.udp.udp.send_error = none ∧
      ss'.udp.udp.deferred_at = core.num.U64.MAX ∧
      (∀ p ∈ d.qDrained.res.udp.sending, p ∈ q0.res.udp.sending) := by
  obtain ⟨d, ref⟩ := retained_refresh_of_sync_sockets_slow storage addresses layerFacts sources stable returned
  have hRowsOk := udpRowsOkOfLawful storage.rows
  have hDrainedCfgOk : CfgOk (cfgWithLive c₀ d.qDrained.live) ∧
      (uRowsStab udp.fictionet_layer_udpmemoryMemoryInst).count d.uDrained.rows = ok n := by
    cases hM : ref.relDrained.mode with
    | synced sm =>
      cases sm with
      | normal _ b => exact ⟨b.sim.config.cfg_ok, b.sim.count⟩
      | unfit _ _ _ _ _ _ b => exact ⟨b.sim.config.cfg_ok, b.sim.count⟩
    | pendingCheck _ sm =>
      cases sm with
      | normal _ b => exact ⟨b.sim.config.cfg_ok, b.sim.count⟩
      | unfit _ _ _ _ _ _ b => exact ⟨b.sim.config.cfg_ok, b.sim.count⟩
  obtain ⟨uPreOut, presOut, hCntPreOut, hPreTagsLift, hErrOut, hDefOut, _, _⟩ :=
    ref.pres.after_unblocked hRowsOk hDrainedCfgOk.2 ref.unblockedStep
  have hSendAcc0 : RetainedSendingAccepted (cfgWithLive c₀ q0.live) q0.res.udp.sending :=
    (retainedSendingAccepted_of_configured_runs (factsMatchesBase_of_layerFactsOf layerFacts) stable.run).mono
      (fun _ h => h)
  have hSendAccDrained : RetainedSendingAccepted (cfgWithLive c₀ d.qDrained.live) d.qDrained.res.udp.sending :=
    hSendAcc0.mono ref.survivors
  have hViews0 : TableAcceptedViews udp.fictionet_layer_udpmemoryMemoryInst n
      { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := d.addrs' } :=
    TableAcceptedViews.of_tableAccepted stable.body.sim.count hAcc0
  have hViewsDrained : TableAcceptedViews udp.fictionet_layer_udpmemoryMemoryInst n d.uDrained :=
    ((hViews0.after_send_error_drain hRowsOk ref.steps.preDrain).after_set_sizes hRowsOk
      ref.steps.setSizes).after_send_error_drain hRowsOk ref.steps.postDrain
  have hAccChecked := retainedTableAccepted_of_checkSourcesReceipt ref.pres.receipt hDrainedCfgOk.1
    hSendAccDrained hViewsDrained.toTableAcceptedTags
  have hAccOut := retainedTableAccepted_after_unblocked hRowsOk ref.pres.receipt.count hAccChecked ref.unblockedStep
  have hPreTagsOut : TableAcceptedTags udp.fictionet_layer_udpmemoryMemoryInst n uPreOut :=
    hPreTagsLift hViewsDrained.toTableAcceptedTags
  have hTableOut : UdpSocketTableInv udp ss'.udp :=
    PollFrameInvariant.of_tableInv udp hTable
      (sync_sockets_slow_pollFrame storage.rows entries ⟨n, stable.body.sim.count⟩ returned)
  have hLogEq : l.map RetainedUdpEvent.configured ++ d.addedRetainedEvents =
      ((l ++ d.drainEvents).map RetainedUdpEvent.configured) ++ [.refresh d.lvFinal] := by
    simp [RetainedSyncSlowData.addedRetainedEvents, List.map_append, List.append_assoc]
  have hQuietOut : ss'.udp.udp.send_error = none := hErrOut.trans ref.checkedQuiet
  refine ⟨d, uPreOut, ref, presOut, hPreTagsOut,
    { run := by rw [hLogEq]; exact presOut.run
      kept := by rw [hLogEq]; exact presOut.kept
      body := .refreshed (cfgWithLive c₀ d.qDrained.live) d.lvFinal uPreOut
        ((l ++ d.drainEvents).map RetainedUdpEvent.configured) d.qDrained
        hDrainedCfgOk.1 hCntPreOut hPreTagsOut hLogEq rfl presOut hQuietOut hDefOut
      accepted := hAccOut
      slotSound := ref.slotSound },
    hTableOut, hQuietOut, hDefOut, ref.survivors⟩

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
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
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
    (hQuiet₁ : ss.udp.udp.send_error = none)
    (hTable : UdpSocketTableInv udp ss.udp)
    (hFitsNew : AllFrontsFitBelow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows
      s.stack.sizes.1 s.stack.sizes.2 n)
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
      ss'.udp.udp.send_error = none ∧
      ss'.udp.udp.deferred_at = core.num.U64.MAX := by
  intro lv₂
  have hRowsOk := udpRowsOkOfLawful storage.rows
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor returned
  have hPreEq : uPre = { ss.udp.udp with
      source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } := by
    cases hpd : steps.preDrain with
    | done _ => rfl
    | step hSome _ _ => rw [hQuiet₁] at hSome; cases hSome
  have hDropOut := (set_sizes_exact udp.fictionet_layer_udpmemoryMemoryInst
    (by rw [hPreEq]; exact pres₁.receipt.count) steps.setSizes).1 (by rw [hPreEq]; exact hQuiet₁)
  have hSizedEq : uSized = { uPre with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 } := by
    cases hDropOut with
    | none _ hEq => exact hEq
    | dropped at_ sock m _ _ _ hLt _ hUnf _ _ _ _ =>
      have hF := hFitsNew at_ sock m hLt (by have hR := hUnf.row; rw [hPreEq] at hR; exact hR) hUnf.notFailed hUnf.front
      cases Library.ok_inj (hF.symm.trans hUnf.unfit)
  have hDrainedEq : uDrained = uSized := by
    cases hpd : steps.postDrain with
    | done _ => rfl
    | step hSome _ _ => rw [hSizedEq, hPreEq, hQuiet₁] at hSome; cases hSome
  have hReads := addresses _ _ _ steps.setAddresses
  have hOk₂ : CfgOk (cfgWithLive c₀ (some lv₂)) := by
    have hT := sources.targetCfgOk (live := c₀) (hCap0 ▸ hOkOld.min_receive_buffer)
    exact ⟨hT.min_receive_buffer, hT.s4_not_group, hT.s6_not_group,
      hT.addrs4, hT.addrs6_not_group⟩
  have hOkOld' : CfgOk { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } :=
    ⟨hOkOld.min_receive_buffer, hOkOld.s4_not_group, hOkOld.s6_not_group,
     hOkOld.addrs4, hOkOld.addrs6_not_group⟩
  have hRec₂ := pres₁.receipt.recheck_again (UdpLayerRfc.Lawful.of_chain storage.metas) storage.rows hRowsOk
    hPreTags₁ hOkOld hOk₂ hCap0.symm hEph0.symm hSlots0.symm hBoot0.symm
    (by rw [hDrainedEq, hSizedEq, hPreEq]) (by rw [hDrainedEq, hSizedEq, hPreEq])
    (by rw [hDrainedEq, hSizedEq, hPreEq]) (by rw [hDrainedEq, hSizedEq, hPreEq])
    (by rw [hDrainedEq, hSizedEq, hPreEq]) (by rw [hDrainedEq, hSizedEq, hPreEq])
    (by rw [hDrainedEq, hSizedEq, hPreEq]) (by rw [hDrainedEq, hSizedEq, hPreEq])
    (by rw [hDrainedEq, hSizedEq, hPreEq]) (by rw [hDrainedEq, hSizedEq, hPreEq])
    (by rw [hDrainedEq, hSizedEq, hPreEq]; rfl) (by rw [hDrainedEq, hSizedEq, hPreEq]; rfl)
    (by rw [hDrainedEq, hSizedEq]; rfl) (by rw [hDrainedEq, hSizedEq]; rfl)
    (by rw [hDrainedEq, hSizedEq, hPreEq]; exact hReads) steps.checkSources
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
  have hChkQuiet : uChecked.send_error = none := by
    rw [hRec₂.sendErrorEq, ← pres₁.receipt.sendErrorEq, hQuiet₁]
  have hQuietOut : ss'.udp.udp.send_error = none := hErrOut.trans hChkQuiet
  have hSendAcc₁ : RetainedSendingAccepted (cfgWithLive c₀ (some lv₁)) qPre.res.udp.sending :=
    hStable.accepted.toSendingAccepted pres₁.receipt.perm pres₁.receipt.tagPresent
  have hSendAccOld : RetainedSendingAccepted { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
      qPre.res.udp.sending := hSendAcc₁.mono fun _ hp => hp
  have hAccChecked := retainedTableAccepted_of_checkSourcesReceipt hRec₂ hOkOld' hSendAccOld hPreTags₁
  have hAccOut := retainedTableAccepted_after_unblocked hRowsOk hRec₂.count hAccChecked hUdpUnb
  have hTableOut : UdpSocketTableInv udp ss'.udp :=
    PollFrameInvariant.of_tableInv udp hTable
      (sync_sockets_slow_pollFrame storage.rows entries ⟨n, pres₁.receipt.count⟩ returned)
  exact ⟨uPre₂, presOut, hPreTags₂,
    { run := presOut.run, kept := presOut.kept
      body := .refreshed { cOld with z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } lv₂ uPre₂
        (lPre ++ [.refresh lv₁]) { res := qPre.res, live := some lv₁ }
        hOkOld' hCntPre₂ hPreTags₂ rfl rfl presOut hQuietOut hDefOut
      accepted := hAccOut, slotSound := hStable.slotSound },
    hTableOut, hQuietOut, hDefOut⟩

/-- Recover `UdpConfiguredStableRel` and `udpConfiguredForm` history projections
from `RetainedSyncSlowRefresh` whenever drift and ordinary source loss are
excluded (`NoDriftOrLostOnReceipt`). -/
theorem RetainedUdpStable.toConfiguredStable_of_noDriftOrLost
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d)
    (hNo : NoDriftOrLostOnReceipt ref.pres.receipt) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ d.drainEvents ++ [.configure d.lvFinal])
      (h ++ pullHistoryOfReports d.reports) ∧
    ss'.udp.udp.send_error = none :=
  ref.toConfiguredStable_of_noDriftOrLost storage hNo

/-- Unchanged-source recovery: whenever target `(s4, s6, addrs)` match the
pre-check live configuration, `RetainedSyncSlowRefresh` recovers exact
`UdpConfiguredStableRel` and `udpConfiguredForm` history projections. -/
theorem RetainedUdpStable.toConfiguredStable_of_same_sources
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d)
    (hS4 : d.lvFinal.s4 = (cfgWithLive c₀ d.qDrained.live).s4)
    (hS6 : d.lvFinal.s6 = (cfgWithLive c₀ d.qDrained.live).s6)
    (hAddrs : d.lvFinal.addrs = (cfgWithLive c₀ d.qDrained.live).addrs) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ d.drainEvents ++ [.configure d.lvFinal])
      (h ++ pullHistoryOfReports d.reports) ∧
    ss'.udp.udp.send_error = none :=
  ref.toConfiguredStable_of_same_sources storage hS4 hS6 hAddrs

end RetainedUdpStableRelation

#print axioms RetainedUdpStable.of_configured
#print axioms retainedUdpStable_of_new
#print axioms retainedTableAccepted_of_configuredStable
#print axioms RetainedUdpStable.send_public_enqueue
#print axioms retainedUdpStable_of_sync_sockets_slow
#print axioms retainedUdpStable_of_retained_sync_sockets_slow
#print axioms RetainedUdpStable.toConfiguredStable_of_noDriftOrLost
#print axioms RetainedUdpStable.toConfiguredStable_of_same_sources

end StackGlue.Poll
