import StackProofs.Top.Accept.FramesTell
import StackProofs.Top.Accept.MessagesAt
import StackProofs.Top.Accept.MessagesCount
import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Accept.OwedDrained

/-! # The answers IP owes when a poll starts to write are the ICMPv4 packets it writes

This is of a state inside a poll on bare IP, where the egress loop starts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip IpLayerTop IpLayerWire LinkLayerForm StackGlue.Poll
open fictionet_layer_ip IpLayerHost
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

private theorem Answers4.returns {packet f : List U8} (answers : Answers4 packet f) (whole : 20 ≤ packet.length) :
    Returns4 packet f ∧ 20 ≤ f.length := by
  unfold Answers4 at answers
  split at answers
  · obtain ⟨returns, -, length, -⟩ := answers
    exact ⟨returns, length ▸ whole⟩
  · obtain ⟨returns, -, -, -, -, -, quoted, -⟩ := answers
    exact ⟨returns, by omega⟩

/-- An answer to a neighbour goes to a neighbour. -/
private theorem PlainPacket.goes_back {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) {most : Nat}
    {packet b : List U8} {f : StackBoundary.Frame}
    (plain : PlainPacket (netsOf (ipAdmissionView state.ifaceState.stack.ip.host).addresses4) most packet)
    (answers : Returns4 packet b ∧ 20 ≤ b.length) (bytes : f.bytes = ipWire b) : ToNeighbour state.ifaceState.stack.ip.host f := by
  obtain ⟨⟨version, -, -, -, -, -, -, back, -⟩, whole⟩ := answers
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, other, ⟨_, held, shares⟩, -⟩ := plain
  obtain ⟨c, member, rfl⟩ := List.mem_map.mp held
  obtain ⟨_, _, _, _, _, _, ip⟩ := reached.ipRel.1
  have size : c.«prefix».val ≤ 32 := Nat.le_of_not_lt fun long =>
    (addr4Ok_iff _ _).mp (ip.inv.cfgOk.addrs4_ok c (ip.inv.reading.2.2.1 ▸ member)) (.inl long)
  refine ⟨wordAt packet 12, ?_, fun ⟨e, there, same⟩ => other ?_, List.any_eq_true.mpr ⟨c, member, decide_eq_true ?_⟩⟩
  · rw [wordAt_val, ← back, ← (addresses_wire whole).2, ← bytes]
    exact aimOf_four (octets := f.bytes) (by rw [bytes, byteAt_ipWire, version])
  · exact List.mem_map.mpr ⟨_, List.mem_map_of_mem there, same.trans (wordAt_val _ _)⟩
  · exact (same_network4_iff _ _ _ size).mpr (shares.symm.trans (congrArg (· / _) (wordAt_val packet 12).symm))

/-- **The egress loop on bare IP** writes the answers IP owed when it started, in order, and owes those it did not write. -/
theorem AnsweringAt.written {g : Program} {clock : Int} {held : List (Nat × Nat)} {most : Nat} {past : List (List U8)}
    {owed : List StackBoundary.Frame} {own : Bool} {mid out : p.State} {m : PublicModel p} {now : fictionet_core.Time}
    {udpEmpty before changed : Bool} (at_ : AnsweringAt g clock held most past owed own mid m)
    (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty mid out before changed) (rests : LinkAtRest mid)
    (tells : FramesTell past mid.ifaceState.stack.ip) (whole : ∀ f ∈ past, word f 6 % 16384 = 0)
    (answers : ∀ f ∈ owed, ∃ packet, PlainPacket held most packet ∧ OwedFor packet f) :
    ∃ entries calls, PublicDeviceOrder p.driver mid.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp true udpEmpty (mid.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      ∃ left, SendsOwed owed calls left ∧ BareOwes left out.ifaceState.stack ∧ (left = [] ∨ refusedIn calls ≠ []) ∧
        (TransportsRest mid → RefusedNext calls left) ∧
        (left = [] ∨ ∀ past, InTurns own past → InTurns out.ifaceState.stack.own_last (past ++ wroteIn calls)) := by
  obtain ⟨-, waits⟩ := tells whole
  obtain ⟨_, _, _, _, _, _, ip⟩ := at_.reached.lower.lower.ip
  have closed := PublicReached.closed4 at_.reached at_.bare at_.came whole ip
  have gathers : GathersSix mid.ifaceState.stack.ip := fun j inside ⟨slot, ⟨slots, read, at_⟩, busy, version⟩ => by
    obtain ⟨_, reasm⟩ := ip.inv.reasm
    obtain ⟨_, _, rows⟩ := reasm.wf.memSlices
    cases Library.ok_inj (rows.slots_ref.symm.trans read)
    obtain ⟨long, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have active : slots.val[j].phase.isActive = true := by
      cases phase : slots.val[j].phase with
      | Free => exact (busy phase).elim
      | Held => exact absurd ((rows.held_iff j inside).mp phase) (ip.inv.holdNone ▸ inside.ne)
      | _ => rfl
    obtain ⟨_, held, -⟩ := (reasm.matchSlices _ _ read rows.memory_ref).2.1 j inside long active
    exact (closed _ _ held ⟨_, _, _, _, by unfold IpLayerReassemble.keyOf; rw [version]⟩).elim
  have back {f} (here : f ∈ owed) : ∃ packet, PlainPacket held most packet ∧
      (Returns4 packet (toWire f.bytes) ∧ 20 ≤ (toWire f.bytes).length) ∧ f.nextHop.length = 4 := by
    obtain ⟨packet, plain, answer, hop⟩ := answers f here
    exact ⟨packet, plain, (answer _ (ipWire_toWire _).symm).returns plain.2.2.2.1, hop⟩
  rw [← at_.own]
  refine owed_loop run at_.reached at_.synced at_.applied rests
    (.of_reached at_.reached at_.medium at_.silent gathers waits at_.answering.quiet
      ⟨_, at_.answering.owes, [], (List.append_nil _).symm, nofun⟩ fun f here => ?_)
    fun f here => ?_
  · obtain ⟨_, -, ⟨⟨version, -, -, -, protocol, -⟩, -⟩, hop⟩ := back here
    rw [← ipWire_toWire f.bytes, byteAt_ipWire, byteAt_ipWire, version, protocol]
    exact ⟨rfl, rfl, hop⟩
  · obtain ⟨_, plain, returns, -⟩ := back here
    exact PlainPacket.goes_back at_.reached (at_.answering.nets.symm ▸ plain) returns (ipWire_toWire _).symm

#print axioms AnsweringAt.written

end StackAccept
