import StackProofs.Top.Glue.PollUdpRetainedBundleSync
import StackProofs.Top.Glue.PollUdpRetainedSourceNative

/-! What `Udp.check_sources` reads and writes in one `InterfaceOf.sync_sockets_slow`, from the retained
state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- A retained send is a queued one. -/
theorem RetainedSendOf.toQueued {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend} (send : RetainedSendOf c ports boots pay m ps) :
    QueuedSendOf c pay m ps.taken := by
  have named : (toAddress m.local).zero = false → namedSource m.local = true := by
    intro notZero
    rcases send.accepted.origin with ⟨_, _, _, _, zero⟩ | ⟨_, _, tag, _⟩
    · rw [notZero] at zero; cases zero
    · exact tag.2.1
  obtain ⟨o, entry, src_port, tos, ttl, df, kind⟩ := send.outbound
  refine ⟨⟨o, entry, src_port, tos, ttl, df, ?_⟩, send.destination, send.dst_port, send.data,
    send.no_options, send.reported, fun a asked => ?_, send.fits, send.ended⟩
  · rcases kind with active | revoked | ⟨held, _, notZero, _⟩ | ⟨withdrawn, notZero, _⟩
    · exact .inr (.inl active)
    · exact .inr (.inr revoked)
    · exact .inl ⟨held ▸ nofun, held ▸ nofun, send.sameFamily, notZero, named notZero⟩
    · exact .inl ⟨withdrawn ▸ nofun, withdrawn ▸ nofun, send.sameFamily, notZero, named notZero⟩
  · obtain ⟨_, _, _, ⟨src, _, _, _, _, _, _, _, _, picked, told, _⟩, _⟩ := send.accepted.accepted
    have asked : ps.request.source = some a := asked
    simp only [Udp.Host.sendSource, asked, Option.some.injEq] at picked
    exact picked.trans (told _ rfl).symm

/-- The retained state is what `Udp.check_sources` finds. -/
theorem RetainedUdpNormalBody.toQueued {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    QueuedUdpBody mem c s q ups n tagged :=
  { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral, count := b.count
    slots := b.slots, ports := b.ports, nodup := b.nodup, apart := b.apart, heldPorts := b.heldPorts
    errs := b.errs, sentBound := b.sentBound, perm := b.perm, far := b.far, boot := b.boot
    agrees := b.agrees, queueMap := b.queueMap, heads := b.heads, emptyRow := b.emptyRow
    fifo := fun i sock inside at_ =>
      let row := b.fifo i sock inside at_
      let ⟨es, met, pay, tx⟩ := row.tx
      ⟨row.handle, row.rx, es, met, pay, tx.view, tx.cap, tx.sends.imp fun _ _ send => send.toQueued⟩
    tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

/-- What `InterfaceOf.sync_sockets_slow` hands `Udp.check_sources`, and what the check answers. The
queue, its tags and an owed refusal stay. -/
theorem sync_sockets_slow_retained_check_sources_readback
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {addrs' : Addr} {uChecked : Udp UM U P Rows Addr} {tMtu : fictionet_layer_tcp.Tcp TM B G C O}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {l : List RetainedUdpEvent}
    {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {targetAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (st : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q tagged)
    (hReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs' targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs })
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu) :
    RetainedCheckSourcesReceipt udp.fictionet_layer_udpmemoryMemoryInst
      (cfgWithLive c₀ (some (udpSizedLive c₀ q.live s.stack)))
      (cfgWithLive c₀ (some (udpSyncedLive s.stack targetAddrs)))
      (syncedUdp s ss.udp.udp addrs') uChecked q.res (ups (projectUdpHistory h)) n tagged ∧
    uChecked.send_error = ss.udp.udp.send_error := by
  obtain ⟨told, pending⟩ := st.toSyncRel.set_sources_pending st.body hReads hOk
  obtain ⟨p, raw4, raw6, target, body⟩ :=
    (told.set_sizes_step s.stack.sizes.1 s.stack.sizes.2).2 _ _ _ pending
  have receipt := body.toQueued.check_sources storage.metas storage.rows p steps.checkSources
  simp only [raw4, raw6, target] at receipt
  exact ⟨receipt, receipt.sendErrorEq⟩

#print axioms RetainedSendOf.toQueued
#print axioms sync_sockets_slow_retained_check_sources_readback

end StackGlue.Poll
