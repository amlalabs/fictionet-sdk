import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync
import StackProofs.Top.Glue.PollStandardOwnedUdpSend
import StackProofs.Top.Glue.PollToldSockets
import AddressOctets

/-! # A datagram queued after the sockets are told of the loopback's address

Two owned sockets are bound. Then the interface takes its one address and tells the sockets, and the first
socket sends. `LoopbackSent` says what the socket set then is, and `bare_ip_loopback_told_send` that the calls
run so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

/-- The IPv4 destination passed to the public send on the bare-IP fixture. -/
def bareIpLoopbackOctets : Array U8 4#usize := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

/-- `queued` is the set `bound` of two bound sockets, told of the interface `s`, with `data` queued on the first
socket for the second. -/
structure LoopbackSent {im : IpMemory} (s : ifaceOn! lm im) (bound told queued : AppVecSockets)
    (a b : sockets.UdpHandle) (portA portB : U16) (data : Slice U8) (rowA rowB : Row) (m : Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop where
  idle : OwnedSocketIdle bound
  tells : TellsFirst vecTcpSocketsMemory udpMemory s bound told
  send : ∀ (im : IpMemory) (i : ifaceOn! lm im), i.stack.ip.host.v4_len.val ≤ 4 →
    UdpSourceFor i.stack (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) →
    Stack.reaches lm.mem im.mem i.stack (.V4 bareIpLoopbackOctets) (.V4 bareIpLoopbackOctets) = ok true → data.length ≤ (udpLimits i.stack).1.val →
    ownedUdpSend told i a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)
  tcp : queued.tcp = { bound.tcp with
    now := s.stack.last_now, host := { bound.tcp.host with device_mtu := s.cx.device_ip_mtu, micros := s.clockMicros }
    due_at := 0#u64, input := true, touched := true }
  udp : queued.udp.udp = { bound.udp.udp with
    rows := queued.udp.udp.rows, source4 := bareIpLoopbackCidr.address, source6 := 0#u128
    addresses := s.stack.addresses, size4_max := 1480#usize, size6_max := 1460#usize }
  count : queued.udp.count = 2#usize
  leaving : queued.udp.leaving = 0#usize
  generation : queued.config_gen = s.stack.config_gen
  entries : queued.udp.entries = bound.udp.entries
  lookupA : sockets.udp.UdpSockets.row_of udpMemory queued.udp a = ok (.Ok 0#usize)
  lookupB : sockets.udp.UdpSockets.row_of udpMemory queued.udp b = ok (.Ok 1#usize)
  rows : queued.udp.udp.rows.slice.val = [rowA, rowB]
  atA : rowA.port = portA
  atB : rowB.port = portB
  wildA : rowA.address = none
  wildB : rowB.address = none
  remoteA : rowA.remote = none
  emptyA : rowA.rx.len = 0#usize
  emptyB : rowB.rx.len = 0#usize
  idleB : rowB.tx.len = 0#usize
  free : rowA.waiting = 0#usize
  spaceB : OwnedUdpReceiveSpace rowB
  view : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    rowA.tx [m] met pay
  loc : m.local = .V4 bareIpLoopbackOctets
  remote : m.remote = .V4 bareIpLoopbackOctets
  toPort : m.port = portB
  entry : m.entry = .Outbound portA .Held 0#u8 none .Want
  len : m.len = data.len
  octets : UdpQueue.octetsOf pay.val m = data.val

/-- The binds, the word of the address and the send run, for any two ports and any data that fits. -/
theorem bare_ip_loopback_told_send {im : IpMemory} {s : ifaceOn! lm im}
    (sources : s.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (sizes : s.stack.sizes = (1480#usize, 1460#usize)) (marked : StackConfigGenMarked s.stack.config_gen)
    (noNotices : s.stack.link.owed_up_len = 0#usize) (linkLater : s.stack.last_now < s.stack.link_due)
    (sixCurrent : s.stack.ip.host.six.changes = s.stack.generation) {id : U32} {tcpKey udpKey : Array U8 32#usize} {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss) (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (differentPorts : portA ≠ portB)
    (data : Slice U8) (fits : data.length ≤ 1452) :
    ∃ (s₃ s₄ told queued : AppVecSockets) (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8),
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧ ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      LoopbackSent s s₄ told queued a b portA portB data rowA rowB m met pay := by
  obtain ⟨s₃, s₄, rowA, rowB, bindA, bindB, rows, atA, atB, _, emptyA, emptyB, idleA, idleB, wildA, _, txStart, txTail,
    metaSize, paySize, entries, lookupA, wildB, idle, count, remoteA, spaceB, _, free, _⟩ :=
    standard_owned_udp_pair_bind start pair portA portB nonzeroA nonzeroB differentPorts
  have destination : remoteGiven (.V4 bareIpLoopbackOctets) := by
    simp only [remoteGiven, bareIpLoopbackOctets, AddressOctets.u32_from_to]
    decide
  obtain ⟨checked, generation, sync, checkedRows, -⟩ := bare_ip_loopback_sync_pair s
    (clockedSockets s₄ s.stack.last_now s.clockMicros) rowA rowB _ _ sources sizes rows idle.tcpDeferred idle.udpDeferred
    (by simp [idle.generation, facade.has_aux_flag, aux_gen_bit_ok, lift])
    (bare_ip_loopback_check_empty_send rowA _ wildA idleA) (bare_ip_loopback_check_empty_send rowB _ wildB idleB)
  have current := (first_sync_current (ss := clockedSockets s₄ s.stack.last_now s.clockMicros) idle.generation marked sync).1
  have pull := bare_ip_loopback_pull_after_receive s
    (loopbackTold s (clockedSockets s₄ s.stack.last_now s.clockMicros) checked generation) _ _ checkedRows idleA idleB
    idle.udpError idle.tcpReports idle.tcpDeferred noNotices linkLater sixCurrent
  obtain ⟨queued, q, m, met, pay, _, send, frame, sentRows, view, loc, remote, toPort, len, entry, reads, octets⟩ :=
    owned_udp_first_send (ss := loopbackAddressed s s₄ checked generation) (a := a) checkedRows
      (by change s₄.udp.entries.slice.val[0]? = _; rw [entries, pair.entries]; rfl) lookupA rfl (atA ▸ nonzeroA) idleA txStart
      txTail metaSize paySize bareIpLoopbackOctets bareIpLoopbackOctets destination portB nonzeroB data fits
      (ite_eq_left (UdpLayerRfc.from_to_u32 _)) (by simp)
  obtain ⟨_, _, -, lookupB⟩ := standard_owned_udp_pair_lookup pair
  obtain ⟨_, reads', whole⟩ := UdpQueue.front_run_view _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  obtain rfl := Library.ok_inj (reads.symm.trans reads')
  have kept : queued.udp.entries = s₄.udp.entries := (congrArg (fun s : AppVecSockets => s.udp.entries) frame).trans rfl
  have names (h : sockets.UdpHandle) {t : AppVecSockets} (same_ : s₄.udp.entries = t.udp.entries) :
      sockets.udp.UdpSockets.row_of udpMemory queued.udp h = sockets.udp.UdpSockets.row_of udpMemory t.udp h := by
    unfold sockets.udp.UdpSockets.row_of
    rw [kept, same_]
  exact ⟨s₃, s₄, _, queued, _, _, m, met, pay, bindA, bindB,
    { idle, tells := ⟨_, _, sync, pull⟩, send
      tcp := congrArg sockets.SocketSet.tcp frame
      udp := congrArg (fun s : AppVecSockets => s.udp.udp) frame
      count := (congrArg (fun s : AppVecSockets => s.udp.count) frame).trans count
      leaving := (congrArg (fun s : AppVecSockets => s.udp.leaving) frame).trans idle.udpLeaving
      generation := (congrArg sockets.SocketSet.config_gen frame).trans current
      entries := kept, lookupA := (names a rfl).trans lookupA, lookupB := (names b entries).trans lookupB
      rows := sentRows, atA, atB, wildA := rfl, wildB := rfl, remoteA, emptyA, emptyB, idleB, free
      spaceB := { spaceB with }, view, loc, remote, toPort, entry := atA ▸ entry, len, octets := whole.symm.trans octets }⟩

#print axioms bare_ip_loopback_told_send

end StackGlue.Poll
