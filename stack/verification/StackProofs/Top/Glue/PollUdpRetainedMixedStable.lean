import StackProofs.Top.Glue.PollUdpRetainedMixedRecheck
import StackProofs.Top.Glue.PollUdpConfiguredCalls
import StackProofs.Top.Glue.PollUdpConfiguredMeets
import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedBatch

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
#print axioms RetainedUdpStable.toConfiguredStable_of_noDriftOrLost
#print axioms RetainedUdpStable.toConfiguredStable_of_same_sources

end StackGlue.Poll
