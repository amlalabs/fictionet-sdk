import StackProofs.Acceptance.WrongReads

/-! # A reset hidden behind an ACK that came inside the host

The remote address of a dial was the host's own for a time, and a socket there sent the dial an ACK, inside the host. It is no
SYN, so the dial is in SYN-SENT still: "if neither of the SYN or RST bits is set, then drop the segment and return" (RFC 9293
3.10.7.3). Then the reset of the other end comes in a frame. A stack whose SEND says after it that it took octets is refused
(`hidden_behind_ack_refuted`), and `ack_came_inside` is such a record: a packet of the other end came inside, and none with a SYN.
`Met/Tcp.lean` has a program that read the reset after this record.

This is on what the program knows and on a record of IP with one event, not on a whole run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

/-- An ACK of the other end with these numbers. -/
def acknowledges (seq ack : Nat) : List U8 := fromPeer seq ack 0x10#u8 []

theorem acknowledges_back (seq ack : Nat) : ComesBack (acknowledges seq ack) flow ∧
    octet (segmentIn (isV6 flow.remote.address) (acknowledges seq ack)) 13 / 2 % 2 = 0 := by
  refine ⟨⟨⟨?_, rfl, rfl⟩, ?_, ?_⟩, ?_⟩ <;>
    simp [acknowledges, fromPeer, ipHead, segment, two, four, bothEnds, octet, word, segmentIn, isV6, oct_val]

/-- **The ACK came inside the host after the dial**, and it was no SYN. -/
theorem ack_came_inside {s : Settings} {d : Dial} (flows : d.toFlow = flow) {now seq ack : Nat} (late : msOf d.now ≤ now)
    {f : StackBoundary.Frame} (is : f.bytes = RfcFormIpReading.ipWire (acknowledges seq ack)) (taken : TakenAddress) :
    let r : Records := { ipLog := [.inHost now (.out now f) taken] }
    WentInside s r d (ComesBack · d.toFlow) ∧
      ¬ WentInside s r d fun packet => ComesBack packet d.toFlow ∧ octet (segmentIn (isV6 d.remote.address) packet) 13 / 2 % 2 =
          1 := by
  have remote : d.remote = flow.remote := congrArg Flow.remote flows
  refine ⟨⟨_, List.mem_singleton_self _, now, _, taken, f, _, rfl, late, rfl, is, flows ▸ (acknowledges_back seq ack).1⟩, ?_⟩
  rintro ⟨_, inside, _, _, _, _, packet, rfl, _, down, wire, _, syn⟩
  cases List.mem_singleton.mp inside
  cases (show [FictionetSpec.Ip.Host.Whole.Down.frame f] = _ from down)
  rw [ipWire_inj (wire.symm.trans is), remote, (acknowledges_back seq ack).2] at syn
  cases syn

/-- **After the reset no SEND may say that it took octets**, whatever came inside the host, when it was no SYN. -/
theorem hidden_behind_ack_refuted {o : Offsets} {s : Settings} {h : sockets.TcpHandle} {g told : Program} {step next : Step}
    {d : Dial}
    {seq n : Nat} {r r' more : Records} {calls : List UserCall} {data : List U8} {taken : Usize}
    (read : Read s withReset h g step d seq) (noSyn : ¬ WentInside s r d fun packet => ComesBack packet d.toFlow ∧
      octet (segmentIn (isV6 d.remote.address) packet) 13 / 2 % 2 = 1) :
    ¬ TellsTcp o s r' next calls (g.after o s step r more n) told (.tcpSend h data (.Ok taken)) := by
  intro tells
  have open_ := tells.1
  rw [read.reset noSyn] at open_
  cases open_

end StackAccept

#print axioms StackAccept.ack_came_inside
#print axioms StackAccept.hidden_behind_ack_refuted
