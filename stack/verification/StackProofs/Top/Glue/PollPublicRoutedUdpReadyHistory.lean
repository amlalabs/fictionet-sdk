import StackProofs.Top.Glue.PollPublicRoutedUdpReadySend

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A packet's existing acceptance supplies its encoding, while the native
configuration supplies the actual source, source check and current fit. -/
theorem RetainedSendOf.current_ordinary_acceptance
    {cfg : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {packet : Udp.Host.PendingSend}
    (queued : RetainedSendOf cfg ports boots pay m packet)
    (nonzero : (toAddress m.local).zero = false)
    (localAddress : toAddress m.local ∈ hostAddressesOf cfg)
    (source : Udp.Host.sendSource (sendFactsOf cfg ports boots packet.request) packet.request =
      some (toAddress m.local))
    (fits : Udp.Host.SendFits (sendFactsOf cfg ports boots packet.request) packet.request) :
    packet.ended = false ∧ ∃ out,
      Udp.Host.SendAllowed (sendFactsOf cfg ports boots packet.request)
        packet.request (.sent out packet.reportedSource) := by
  obtain ⟨acceptedFacts, _, accepted, _, sameWire⟩ := queued.accepted.accepted
  obtain ⟨group, fresh⟩ : (toAddress m.local).groupAddress = false ∧ packet.taken.ended = false := by
    rcases accepted.originSpec with ⟨_, _, zero, _⟩ | ⟨_, group, fresh⟩
    · rw [nonzero] at zero
      cases zero
    · exact ⟨group, fresh⟩
  obtain ⟨out, allowed, _⟩ :=
    current_rfc_replay_ordinaryCurrent_send accepted sameWire nonzero group fresh localAddress source rfl fits
  exact ⟨fresh, out, by rw [show packet.reportedSource = some (toAddress m.local) from queued.reported]; exact allowed⟩

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Record the native public send and its exact abstract take on the same
returned queue. The abstract boundary retains the full requested DF mode. -/
theorem public_udp_send_slice_ready_observation
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {cfg : Cfg} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf cfg)
    {q : RunWithConfig} {n slot : Usize} {up : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {row : Socket U P} {entry : sockets.UdpEntry} {loc : addresses.Address} {sc : SourceCheck}
    (body : RetainedUdpNormalBody (udpMemOf udp) (cfgWithLive cfg q.live) us.udp q.res up n tagged)
    (table : UdpSocketTableInv udp us) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (read : UdpReadySendInput udp us st handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      row to_ entry loc sc data packet)
    (requested : packet.request.source = to_.local.map toAddress)
    (nonzero : (toAddress loc).zero = false)
    (localAddress : toAddress loc ∈ hostAddressesOf (cfgWithLive cfg q.live))
    (source : Udp.Host.sendSource
      (sendFactsOf (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request = some (toAddress loc))
    (fits : Udp.Host.SendFits
      (sendFactsOf (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request)
    (native : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ next,
      UdpSocketTableInv udp us' ∧
      RetainedUdpNormalBody (udpMemOf udp) (cfgWithLive cfg q.live) us'.udp next.res up n
        (tagged ++ [(slot, packet)]) ∧
      RetainedUdpEvent.step facts cfg q (nativeReadyTake facts cfg q packet) next ∧
      packet.request.source = to_.local.map toAddress ∧
      packet.reportedSource = some (toAddress loc) ∧
      packet.request.dfMode = Udp.Host.udpDfMode entry.df_mode ∧
      (retainedUdpForm facts cfg).above (nativeReadyTake facts cfg q packet) = [.inl (.send packet.request)] ∧
      (retainedUdpForm facts cfg).up (nativeReadyTake facts cfg q packet) =
        [.inl (.taken packet.request packet.reportedSource)] := by
  obtain ⟨fresh, allowed⟩ :=
    ready.sendOf.current_ordinary_acceptance nonzero localAddress source fits
  have atCurrent : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts cfg q.live).sendFacts
      q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request (.sent out packet.reportedSource) := by
    rw [effectiveConfigFacts_sendFacts q.live sendFacts]
    exact allowed
  obtain ⟨table', body'⟩ := body.send_slice_ready_queued storage entries table tag read ready native
  obtain ⟨queuedEntry, outbound, _, _, _, df, _⟩ := ready.sendOf.outbound
  have dfExact : queuedEntry.df = entry.df_mode := by
    exact (Entry.Outbound.inj outbound).2.2.2.2.symm
  exact ⟨_, table', body', nativeReadyTake_step body.agrees ready.resolution fresh atCurrent,
    requested, ready.sendOf.reported, df.symm.trans (congrArg Udp.Host.udpDfMode dfExact), rfl, rfl⟩

#print axioms RetainedSendOf.current_ordinary_acceptance
#print axioms public_udp_send_slice_ready_observation

end StackGlue.Poll
