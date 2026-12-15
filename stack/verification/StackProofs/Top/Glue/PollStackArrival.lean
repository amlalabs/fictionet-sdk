import StackProofs.Lemmas.HeadlineJoinCore
import StackProofs.Top.Glue.PollStackReach

/-! A control frame exposes a difference between the two chain shapes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (linkTakes networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-- Read the same four layer states in the stack's own chain shape.
That shape has its own reservations. -/
private def pollStackView (joined : Layers) (linkPending : layer.Pending (Frame U32))
    (ipPending : layer.Pending (IpSend U32 Unit)) :
    layer.Chain StackDriven.LinkState
      (layer.Chain (StackDriven.IpState R MB) (TransportPair TM UM B G C O U P Rows Addr)
        (layer.Either layer.NoUnit layer.NoUnit) (IpSend U32 Unit) SendRefusal)
      (layer.Either layer.NoUnit layer.NoUnit) (Frame U32) SendRefusal :=
  ⟨joined.lower.lower, ⟨joined.lower.upper, joined.upper, ipPending⟩, linkPending⟩

/-- When Link consumes a frame itself, the interface also unblocks IP.
The stack nesting unblocks its upper chain, which only unblocks the transports. -/
theorem poll_arrive_link_done_differs_from_stack
    {joined next : Layers} {now : U64} {frame : fictionet_interface_frames.Wire (Slice U8)}
    {nextLink : StackDriven.LinkState}
    {linkPending nextLinkPending ipPending nextIpPending}
    (taken : linkTakes.arrive joined.lower.lower now frame = ok (.Done, nextLink))
    (deferred : joined.lower.upper.deferred_at ≠ core.num.U64.MAX)
    (arrived : (pollTakes tcp udp R MB).arrive joined now frame = ok (.Done, next))
    (stackArrived : (StackHeadlineJoin.stackShapeT ipMem Tcp Udp).arrive
      (pollStackView joined linkPending ipPending) now frame =
      ok (.Done, pollStackView next nextLinkPending nextIpPending)) : False := by
  let ip := { joined.lower.upper with deferred_at := core.num.U64.MAX, retry := none }
  have lower : (networkTakes R MB).arrive joined.lower now frame =
      ok (.Done, { joined.lower with lower := nextLink, upper := ip }) := by
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
    rw [taken]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, ip,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked]
  change StackGlue.ifaceArrive Tcp Udp R MB joined now frame = _ at arrived
  unfold StackGlue.ifaceArrive layer.Chain.Insts.Fictionet_coreLayerTakes.arrive
    layer.arrive_through at arrived
  rw [lower] at arrived
  simp only [Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc] at arrived
  obtain ⟨_, _, arrived⟩ := Library.bind_ok_inv arrived
  have ifaceIp : ip = next.lower.upper :=
    congrArg (fun j : Layers => j.lower.upper) (Library.ok_pair_inj arrived).2
  unfold StackHeadlineJoin.stackShapeT at stackArrived
  dsimp only [Machines.Calls.chainT, layer.Chain.Insts.Fictionet_coreLayerTakes] at stackArrived
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through at stackArrived
  simp only [pollStackView] at stackArrived
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    StackHeadlineJoin.arrayLinkMem joined.lower.lower now frame = ok (.Done, nextLink) at taken
  rw [taken] at stackArrived
  simp only [Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc,
    layer.Chain.Insts.Fictionet_coreLayerLayer.unblocked] at stackArrived
  obtain ⟨_, _, stackArrived⟩ := Library.bind_ok_inv stackArrived
  have stackIp : joined.lower.upper = next.lower.upper :=
    congrArg (fun j => j.upper.lower) (Library.ok_pair_inj stackArrived).2
  exact deferred (congrArg (fun ip : StackDriven.IpState R MB => ip.deferred_at)
    (stackIp.trans ifaceIp.symm))

#print axioms poll_arrive_link_done_differs_from_stack

end StackGlue.Poll
