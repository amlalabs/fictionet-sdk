import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Accept.ResetFrame
import StackProofs.Top.Accept.TcpFrame
import TcpLayer.Top.Calls.SegmentBrought

/-! # An intact frame brings TCP its segment

`intact_brought`: the delivery of an `Intact` packet of a flow that Link hands up gives TCP the segment in it, for the two
sockets of the flow. `header_segmentOf`: what the header of the segment says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open StackGlue StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- TCP has the MTU of the model, so its state is the one the relation is about. -/
theorem tcp_synced (reached : PublicReached p state m) (synced : PublicSynced p state m) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu state.sockets.tcp.host m.tcpLog m.tcpEvents := by
  have rel := reached.tcp.1
  rwa [show tcpAtMtu state.sockets.tcp.host m.base.mtu = state.sockets.tcp.host by rw [← synced.1]] at rel

theorem header_segmentOf (frame : List U8) :
    let header := TcpProtoSpec.parseHeader (segmentOf frame)
    header.flags = TcpProtoSpec.Flags.ofNat (octet frame 33) ∧ header.seq = UInt32.ofNat (long frame 24) ∧
      header.ack = UInt32.ofNat (long frame 28) ∧ header.window = UInt16.ofNat (word frame 34) := by
  simp [TcpProtoSpec.parseHeader, byteAt_segmentOf, be32At_segmentOf, be16At_segmentOf]

/-- The number after `n`, as the wire has it. -/
theorem ofNat_next (n : Nat) : UInt32.ofNat ((n + 1) % 2 ^ 32) = UInt32.ofNat n + 1 := UInt32.toNat_inj.mp (by simp)

theorem intact_brought (reached : PublicReached p state m)
    {frame packet : Slice U8} (up : LinkHands state.ifaceState.stack frame packet) {whole : List U8}
    (cut : whole <+: packet.val)
    (plain : TakenPacket (netsOf (ipAdmissionView state.ifaceState.stack.ip.host).addresses4) whole) {flow : Flow}
    (intact : Intact flow whole) (header : octet whole 32 = 0x50)
    (away : valueOf flow.remote.address / 2 ^ 24 ≠ 0) {stack : stackOn! p.link p.R p.MB} {mid set : p.Sockets}
    (first : FrameTold (socketUpper p.tcp p.udp) state.ifaceState.stack frame state.sockets mid)
    (run : Stack.deliver_frame p.link.mem (socketUpper p.tcp p.udp) state.ifaceState.stack state.sockets frame = ok (stack, set)) :
    ∃ x, TcpTop.Brought p.tcp.fictionet_layer_tcpmemoryMemoryInst m.base.mtu mid.tcp.host set.tcp.host
      flow.pair x ∧ x.bytes = segmentOf whole := by
  obtain ⟨pad, is⟩ := cut
  have least := plain.long
  have same {i : Nat} (inside : i < 20) : octet packet.val i = octet whole i := by
    rw [← is, octet_append pad (by omega)]
  have words {i : Nat} (inside : i < 17) : wordAt packet.val i = wordAt whole i := by
    simp (disch := omega) only [wordAt, long, word, same]
  obtain ⟨b, a, x, takes, evidence, bytes, alone, valid, source, reads⟩ :=
    frame_to_tcp reached up (is ▸ plain.padded pad) ((same (by decide)).trans intact.2.2.2.2.2.2.2.1) first run
  rw [show word packet.val 2 = whole.length by rw [word, same (by decide), same (by decide)]; exact intact.2.2.2.1,
    ← is, List.take_left] at bytes
  rw [words (by decide)] at source
  simp only [words (i := 12) (by decide), words (i := 16) (by decide)] at reads
  obtain ⟨none_, accept⟩ := intact_received intact header
  have known : TcpProtoSpec.unspecifiedSource (.v4 (wordAt whole 12).bv) = false := by
    have value : (wordAt whole 12).bv.toNat = valueOf flow.remote.address :=
      (wordAt_val ..).trans (long_of_address intact.2.1 intact.2.2.2.2.2.2.2.2.2.1)
    simp only [TcpProtoSpec.unspecifiedSource, AddressesRoutes.thisNetwork4, value]
    exact beq_eq_false_iff_ne.mpr away
  refine ⟨x, ⟨⟨_, b, a, _, _, _, _, evidence _, takes, reads, by rw [bytes]; exact intact_pair intact,
    by rw [bytes]; rfl, bytes ▸ accept, fun e _ there good from_ => ?_⟩, bytes ▸ none_⟩, bytes⟩
  rw [source, known, or_self] at from_
  simp [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast, TcpProtoSpec.discardsSyn, there, alone,
    good, valid, from_]

end StackAccept
