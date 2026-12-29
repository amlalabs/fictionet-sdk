import StackProofs.Acceptance.OnMemory
import LayerRfc.Calls
import LayerJoin.Pair.Merge
import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollLowerRun
import TcpLayer.Top.Calls.QuietPrepare
import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.PollWake
import StackProofs.Top.Glue.PollPublicRun

/-! Connect completed poll calls to the reachability used by the composed RFC theorem. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls
open fictionet_core
open StackDriven.Prepare (chainPrepare transportsTakes transportsLearns networkTakes networkTold)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined lm R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- The joined layer reached by native poll, with the caller's socket API. -/
abbrev pollTakes
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (lm : _root_.Link.Calls.LinkMemory) (R MB : Usize) :=
  let t := tcp.fictionet_layer_tcpmemoryMemoryInst
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  layer.Chain.Insts.Fictionet_coreLayerTakes
    (transportsTakes t u) (transportsTakes t u).LayerInst
    (networkTakes lm R MB) (networkTold lm R MB) (transportsLearns t u)

/-- The staged transport emitter supplies the room and assembled packet for
a scheduled send, including padding in the transmitted frame. -/
theorem scheduled_upper_send_of_iface_emit
    {before : Layers} {tick : U64} {total : Usize}
    {upperPrepared upperWritten : TransportPair TM UM B G C O U P Rows Addr}
    {lowerPrepared lowerWritten : Network lm R MB}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device}
    {input frame : Slice U8}
    (prepared : (transportsTakes Tcp Udp).LayerInst.prepare before.upper tick =
      ok (some unit, upperPrepared))
    (header : (networkTakes lm R MB).LayerInst.header before.lower unit.requested =
      ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val)
    (inputLen : input.length = max total.val outer.least.val)
    (emitLength : ∀ {room payload state},
      room.length = unit.len.val →
      (transportsTakes Tcp Udp).LayerInst.emit upperPrepared tick room = ok (state, payload) →
      payload.length = room.length)
    (wrapLength : ∀ {assembled wrapped state},
      assembled.length = total.val →
      (networkTakes lm R MB).LayerInst.wrap lowerPrepared tick unit.requested assembled = ok (state, wrapped) →
      wrapped.length = assembled.length)
    (emitted : StackDriven.Prepare.ifaceEmit Tcp Udp lm R MB
      ⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩ tick input =
        ok (⟨lowerWritten, upperWritten, .Nothing⟩, frame)) :
    ∃ room assembled,
      scheduledUpperSend (networkTakes lm R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
        before tick room assembled = ok (some (⟨lowerWritten, upperWritten, .Nothing⟩, frame.val)) := by
  unfold StackDriven.Prepare.ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit at emitted
  obtain ⟨⟨lower, upper, pending, bytes⟩, ran, result⟩ := Library.bind_ok_inv emitted
  have equal := Library.ok_inj result
  have chain := congrArg Prod.fst equal
  have frameEq := congrArg Prod.snd equal
  have lowerEq := congrArg (fun s : Layers => s.lower) chain
  have upperEq := congrArg (fun s : Layers => s.upper) chain
  have pendingEq := congrArg (fun s : Layers => s.pending) chain
  dsimp only at lowerEq upperEq pendingEq frameEq
  rw [lowerEq, upperEq, pendingEq, frameEq] at ran
  exact scheduledUpperSend.of_emit_through prepared header totalLen inputLen emitLength wrapLength ran

#print axioms scheduled_upper_send_of_iface_emit

end StackGlue.Poll
