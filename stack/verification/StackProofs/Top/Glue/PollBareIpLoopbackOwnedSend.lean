import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Top.Glue.PollStandardOwnedUdpReceive
import AddressOctets

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- The IPv4 destination passed to the public send on the bare-IP fixture. -/
def bareIpLoopbackOctets : Array U8 4#usize := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

/-- Starting at the public constructors and configuration, two named owned
sockets can bind, enqueue a nonempty datagram, and run the actual socket
synchronization. The synchronized queue still contains the exact datagram,
and receive on either socket before poll delivery would block. -/
theorem bare_ip_loopback_owned_send_and_sync
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (fresh s : iface.InterfaceOf 7172#usize 6000#usize) (ss s₁ s₂ s₃ s₄ queued synced : AppVecSockets)
      (a b : sockets.UdpHandle) (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay read : Slice U8),
      iface.InterfaceOf.new 7172#usize 6000#usize bareIpLoopbackDevice none sources ports ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.configure fresh bareIpLoopbackAddressing = ok (true, s) ∧
      s.cx.addressing = bareIpLoopbackAddressing ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      s.stack.sources = (bareIpLoopbackCidr.address, 0#u128) ∧
      s.stack.sizes = (1480#usize, 1460#usize) ∧ s.stack.link.medium = .Ip ∧
      StandardOwnedSocketStart id tcpKey udpKey 1500#u32 ss ∧ StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      ownedUdpSend s₄ a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued) ∧
      (∀ out, ownedUdpRecv queued a out = ok (.Err .WouldBlock, queued, out) ∧
        ownedUdpRecv queued b out = ok (.Err .WouldBlock, queued, out)) ∧
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s queued = ok synced ∧
      synced.udp.udp.rows.slice.val = [rowA, rowB] ∧
      synced.udp.udp.source4 = bareIpLoopbackCidr.address ∧
      synced.udp.udp.source6 = 0#u128 ∧ synced.udp.udp.addresses = s.stack.addresses ∧
      synced.udp.udp.size4_max = 1480#usize ∧ synced.udp.udp.size6_max = 1460#usize ∧
      synced.udp.entries = s₂.udp.entries ∧
      sockets.udp.UdpSockets.row_of udpMemory synced.udp a = ok (.Ok 0#usize) ∧
      sockets.udp.UdpSockets.row_of udpMemory synced.udp b = ok (.Ok 1#usize) ∧
      rowA.port = portA ∧ rowB.port = portB ∧
      rowA.rx.len = 0#usize ∧ rowB.rx.len = 0#usize ∧ rowB.tx.len = 0#usize ∧
      m.local = .V4 (Array.repeat 4#usize 0#u8) ∧ m.remote = .V4 bareIpLoopbackOctets ∧
      m.port = portB ∧ m.len = data.len ∧
      (∃ hopLimit df, m.entry = .Outbound portA .Held 0#u8 hopLimit df) ∧
      UdpQueue.View metaRead payloadRead rowA.tx [m] met pay ∧
      Queue.front_run metaRead metaWrite payloadRead payloadWrite rowA.tx = ok read ∧
      read.val = data.val ∧ read.val ≠ [] ∧
      queued.config_gen = 0#u64 ∧ s.now = stamp ∧ s.changed = false ∧
      (∃ raw : U64, s.stack.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64) ∧
      synced.config_gen = s.stack.config_gen ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
        (do
          let (udpQuiet, next, sockets) ← iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory s synced
          iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
            next stamp ⟨[], none⟩ sockets false udpQuiet) := by
  obtain ⟨fresh, s, makeIface, configure, addressing, mtu, source, medium, _, _, _, limits,
    now, unchanged, ⟨raw, generation⟩⟩ :=
    bare_ip_loopback_interface_configure sources ports stamp
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor id tcpKey udpKey
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  have destination : core.num.U32.from_be_bytes bareIpLoopbackOctets ≠ 0#u32 := by
    unfold bareIpLoopbackOctets
    rw [AddressOctets.u32_from_to]
    unfold bareIpLoopbackCidr
    decide
  obtain ⟨s₃, s₄, queued, aRow, bRow, m, met, pay, original, bindA, bindB, send,
      rows, atA, atB, view, loc, remote, toPort, _, frontRead, octets, bytes, emptyA, emptyB,
      emptySendB, entries, lookupA, lookupB, wildA, wildB, ⟨hopLimit, df, outbound⟩, len, idle⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB differentPorts
      bareIpLoopbackOctets destination data nonempty fits
  have bootOff : facade.has_aux_flag queued.config_gen = ok false := by
    rw [idle.generation]
    simp [facade.has_aux_flag, aux_gen_bit_ok, lift]
  have length : m.len.val ≤ 1472 := by
    rw [len]
    change data.length ≤ 1472
    omega
  obtain ⟨synced, rowA, rowB, met', sync, syncedRows, source4, _, _, kept, _, _, rxA, rxB,
      txB, _, syncedView, frameA, frameB, native, auxFlag, genCall⟩ :=
    bare_ip_loopback_sync_sockets_slow s queued aRow bRow m met pay source limits rows idle.udpError
      idle.tcpDeferred idle.udpDeferred bootOff wildA wildB emptySendB view portA 0#u8 hopLimit df
      outbound loc bareIpLoopbackOctets remote length
  have readA : queued.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some aRow := by rw [rows]; rfl
  have readB : queued.udp.udp.rows.slice.val[(1#usize : Usize).val]? = some bRow := by rw [rows]; rfl
  have missingPoll (out : Slice U8) :
      ownedUdpRecv queued a out = ok (.Err .WouldBlock, queued, out) ∧
      ownedUdpRecv queued b out = ok (.Err .WouldBlock, queued, out) :=
    ⟨owned_udp_recv_empty queued a 0#usize aRow out lookupA readA emptyA,
      owned_udp_recv_empty queued b 1#usize bRow out lookupB readB emptyB⟩
  have syncedLookup (h : sockets.UdpHandle) :
      sockets.udp.UdpSockets.row_of udpMemory synced.udp h =
        sockets.udp.UdpSockets.row_of udpMemory queued.udp h := by
    unfold sockets.udp.UdpSockets.row_of
    rw [kept]
  let held := { m with entry := .Outbound portA .Held 0#u8 hopLimit df }
  obtain ⟨read, heldRead, heldOctets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite syncedView
  have sameOctets : read.val = original.val := by
    obtain ⟨firstRead, firstCall, firstOctets⟩ :=
      UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite view
    have first := Result.ok_injective (firstCall.symm.trans frontRead)
    exact heldOctets.trans (firstOctets.symm.trans (congrArg Slice.val first))
  have cleanGen : facade.has_aux_flag s.stack.config_gen = ok false := by
    rw [generation]
    exact has_aux_flag_mask_aux _
  have syncedGen : synced.config_gen = s.stack.config_gen :=
    (config_gen_eq_iff cleanGen).2 ⟨needs_config_sync_aux_gen_self false cleanGen genCall, auxFlag⟩
  refine ⟨fresh, s, ss, s₁, s₂, s₃, s₄, queued, synced, a, b, rowA, rowB, held, met', pay, read,
    makeIface, configure, addressing, mtu, source, limits, medium, start, pair, bindA, bindB, send,
    missingPoll, sync, syncedRows, source4, ?_, ?_, ?_, ?_, kept.trans entries,
    (syncedLookup a).trans lookupA, (syncedLookup b).trans lookupB, ?_, ?_, ?_, ?_, ?_,
    loc, remote, toPort, len, ⟨hopLimit, df, rfl⟩, syncedView, heldRead, sameOctets.trans octets,
    sameOctets ▸ bytes, idle.generation, now, unchanged, ⟨raw, generation⟩, syncedGen,
    bare_ip_loopback_first_poll s queued synced stamp now unchanged medium idle.generation
      ⟨raw, generation⟩ sync⟩
  · exact congrArg Udp.source6 native
  · exact congrArg Udp.addresses native
  · exact congrArg Udp.size4_max native
  · exact congrArg Udp.size6_max native
  · exact (congrArg Socket.port frameA).trans atA
  · exact (congrArg Socket.port frameB).trans atB
  · rw [rxA, emptyA]
  · rw [rxB, emptyB]
  · rw [txB, emptySendB]

#print axioms bareIpLoopbackOctets
#print axioms bare_ip_loopback_owned_send_and_sync

end StackGlue.Poll
