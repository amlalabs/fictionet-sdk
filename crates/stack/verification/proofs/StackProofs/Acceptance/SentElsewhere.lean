import IpLayer.Top.Inside.SentOctets4
import IpLayer.Top.Runs.Octets4
import StackProofs.Acceptance.AskedOfIp
import StackProofs.Acceptance.DatagramsElsewhere
import StackProofs.Acceptance.OpensElsewhere
import StackProofs.Acceptance.PacketsRead
import StackProofs.Lemmas.ArrivedInside
import StackProofs.Top.Accept.CrossedUpper
import StackProofs.Top.Accept.TcpSource

/-! # A program that sends to other hosts alone sends nothing inside its own

Such a program leaves nothing for the host itself (`Replay.none_sent_inside`). So no poll of its run stops at the most packets that
one has to send there (`InsideFull`), and no segment comes back inside (`Replay.none_went_inside`).

What goes inside is for 192.0.2.1 (`Replay.inside_step`), so it is a segment that TCP sent there, and none of its connections is
with that address. What TCP hears from there came inside, for no other host sends from it (`Replay.from_elsewhere`), and so went
there before (`Replay.back_inside`). Then there is no first such segment (`nothing_to_undialled`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire ipAddrOf)
open TcpProtoSpec.HostCalls (tcpToAddr)
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}

/-- **What IP takes from Link has another source than 192.0.2.1.** -/
private theorem Replay.from_elsewhere (replay : Replay o s steps g r) (plain : PlainHost s)
    (each : ∀ step ∈ steps, Outward s.medium step)
    {e : IpNativeRoutedEv} {p : List UInt8} {link : StackBoundary.LinkCast} (logged : e ∈ r.ipLog)
    (took : .input (.ipv4 p link) ∈ ipNativeRoutedBelow s.ip e) : source4 p ≠ natBytes 4 3221225985 := by
  have crossed : Crossed o s r := by cases replay <;> [cases logged; exact RecordsHold.crossed ‹_›]
  obtain ⟨x, came, _, is⟩ | ⟨_, no | no | no⟩ := mem_tookBelow (crossed.lower.upper.below ▸ List.mem_flatMap_of_mem logged took)
  · rcases x with ((⟨packet, _⟩ | _ | _) | _ | _ | _) | _ <;> cases is
    obtain ⟨step, inside, frame, read, same⟩ := replay.packet_read plain (StackJoinParts.handed_up_of_came crossed.lower.linked
        came)
    obtain ⟨typed, -, source⟩ := (each step inside).2 frame read
    rw [same typed]
    have own : ipWire [192#u8, 0#u8, 2#u8, 1#u8] = natBytes 4 3221225985 := by decide
    exact fun is => source (ipWire_inj (by simpa [source4, slice, own] using is))
  all_goals cases no

private theorem address_of_wire {a : addresses.Address} (is : ipAddrOf a = natBytes 4 3221225985) : tcpToAddr a = .v4
    3221225985#32 := by
  cases a with
  | V4 octets =>
    have same := IpLayerWire.natBytes4_inj _ _ (core.num.U32.from_be_bytes octets).hBounds (by decide)
      ((IpLayerWire.u32_from_be_bytes_wire octets).trans is)
    exact congrArg AddressesRoutes.Address.v4 (BitVec.eq_of_toNat_eq same)
  | V6 octets => simpa [ipAddrOf] using congrArg List.length is

/-- A SEND for 192.0.2.1 is a segment of TCP. -/
private theorem Replay.sent_by_tcp (replay : Replay o s steps g r) (each : ∀ step ∈ steps, Outward s.medium step)
    {e : IpNativeRoutedEv}
    (logged : e ∈ r.ipLog) {req : Send} (asked : .send req ∈ ipNativeRoutedAbove s.ip e)
        (to_ : req.destination = natBytes 4 3221225985) :
    TcpLayerTopJoin.GoesTo (project r.tcpLog) (.v4 3221225985#32) req.payload := by
  have crossed : Crossed o s r := by cases replay <;> [cases logged; exact RecordsHold.crossed ‹_›]
  obtain ⟨a, is, goes⟩ | ⟨d, taken, is⟩ := crossed.asked (List.mem_flatMap_of_mem logged asked)
  · exact address_of_wire (is.symm.trans to_) ▸ goes
  · exact ((replay.datagrams_elsewhere each d taken).away (address_of_wire (is.symm.trans to_))).elim

/-- **Each octet that TCP hears from 192.0.2.1 it sent there**, at the same place of a segment. -/
private theorem Replay.back_inside (replay : Replay o s steps g r) (plain : PlainHost s)
    (each : ∀ step ∈ steps, Outward s.medium step)
    (crossed : Crossed o s r) {dst : AddressesRoutes.Address} {heard : TcpProtoSpec.SegmentIn}
    (came : .host (.segment (.v4 3221225985#32) dst heard) ∈ (project r.tcpLog).flatMap TcpProtoSpec.HostCalls.CallsEv.below)
    {i : Nat} {b : UInt8} (at_ : heard.bytes[i]? = some b) :
    ∃ bytes, TcpLayerTopJoin.GoesTo (project r.tcpLog) (.v4 3221225985#32) bytes ∧ bytes[i]? = some b := by
  rw [← TcpLayerTopJoin.base_below (config := s.tcp) (deviceMtu := s.mtu) (key := s.tcpKey) (cookieKey := none)] at came
  obtain ⟨x, came, _, is⟩ | ⟨_, no | no | no⟩ := mem_tookBelow (crossed.tcp.below ▸ came : _ ∈ tookBelow _ _ r.tcpEvents)
  rotate_left
  · cases no
  · cases no
  · cases no
  rcases x with ((⟨protocol, dg⟩ | _) | _) | why
  rotate_left
  · cases is
  · cases is
  · cases why <;> cases is
  injection is with is
  injection is with source _ is
  have arrived : .Upward (.Transport protocol dg) ∈ arrivals r.tcpEvents := by
    obtain ⟨e, inside, same⟩ := List.mem_filterMap.mp came
    cases e <;> cases same <;> exact List.mem_filterMap.mpr ⟨_, inside, rfl⟩
  obtain ⟨_, linked, merged, -⟩ := crossed.upper
  rw [byProtocol_eq, ← StackGlue.Poll.tcp_protocol_number, ← StackGlue.Poll.udp_protocol_number] at merged
  obtain ⟨rfl, d, made, reads⟩ := transport_received linked merged crossed.lower.upper.up arrived
  have from_ : d.source = natBytes 4 3221225985 := by
    rw [received_source reads]
    cases ends : dg.endpoints with
    | V4 =>
      rw [ends] at source
      injection source with same
      exact congrArg (natBytes 4) (congrArg BitVec.toNat same).symm
    | V6 => rw [ends] at source; cases source
  have octet : d.bytes[i]? = some b := by
    have bytes : d.bytes = slice (ipWire dg.packet.val) dg.start.val (dg.end.val - dg.start.val) := by
      rcases reads.2 with reads | reads <;> exact reads.2.2.2.1
    rw [is] at at_
    dsimp only at at_
    split at at_ <;> [skip; cases at_]
    rw [bytes, ← at_, tcpOcts_eq]
    simp [List.slice, slice]
  obtain ⟨_, _, runs⟩ := crossed.lower.upper.allowed
  obtain ⟨p, ⟨link, came⟩, sent, tcp, octet⟩ := ipNativeRoutedRuns_octets4 (ipNativeRoutedRfcIds4_allowed runs) made (by decide)
    (from_ ▸ IpLayerWire.length_natBytes 4 _) i b octet
  obtain ⟨e, logged, takes⟩ := List.mem_flatMap.mp came
  cases e with
  | inHost =>
    obtain ⟨_, _, _, f, there, down, is⟩ := crossed.inside.1.sent_of_came logged takes
    obtain rfl : p = f.bytes := by unfold arrivalOf at is; split at is <;> cases is; rfl
    obtain ⟨_, _, step, owed, off, none_, self⟩ := replay.inside_step plain.off each there
    obtain ⟨req, asked, to_, -, -, octets⟩ := tcp_inside_octets step owed off none_ down tcp
    exact ⟨_, replay.sent_by_tcp each there asked (self _ to_), octets i b octet⟩
  | _ => exact (replay.from_elsewhere plain each logged takes (sent.trans from_)).elim

/-- TCP sends nothing to 192.0.2.1. -/
private theorem Replay.nothing_inside (replay : Replay o s steps g r) (plain : PlainHost s)
    (each : ∀ step ∈ steps, Outward s.medium step)
    (crossed : Crossed o s r) (bytes : List UInt8) : ¬ TcpLayerTopJoin.GoesTo (project r.tcpLog) (.v4 3221225985#32) bytes := by
  obtain ⟨⟨⟨⟨_, reads, -⟩, ⟨_, owed⟩, -⟩, -⟩, -⟩ := crossed.tcp.allowed
  exact TcpLayerTopJoin.nothing_to_undialled reads owed (replay.undialled each)
    (fun _ _ came _ _ at_ => replay.back_inside plain each crossed came at_) bytes

/-- What goes inside is of a SEND for 192.0.2.1. -/
private theorem Replay.asked_inside (replay : Replay o s steps g r) (plain : PlainHost s)
    (each : ∀ step ∈ steps, Outward s.medium step)
    {e : IpNativeRoutedEv} (logged : e ∈ r.ipLog) (sent : SentInside e) :
    ∃ req, .send req ∈ ipNativeRoutedAbove s.ip e ∧ req.destination = natBytes 4 3221225985 := by
  unfold SentInside at sent
  split at sent
  · obtain ⟨_, _, step, _, _, _, self⟩ := replay.inside_step plain.off each logged
    exact ⟨_, List.mem_singleton_self _, self _ (step.to_self rfl)⟩
  · obtain ⟨_, _, step, _, _, _, self⟩ := replay.inside_step plain.off each logged
    exact ⟨_, List.mem_singleton_self _, self _ (step.to_self rfl)⟩
  · exact sent.elim

/-- **No packet of a transport goes inside the host.** -/
theorem Replay.none_sent_inside (replay : Replay o s steps g r) (plain : PlainHost s)
    (each : ∀ step ∈ steps, Outward s.medium step) :
    ∀ e ∈ r.ipLog, ¬ SentInside e := by
  intro e logged sent
  have crossed : Crossed o s r := by cases replay <;> [cases logged; exact RecordsHold.crossed ‹_›]
  obtain ⟨_, asked, to_⟩ := replay.asked_inside plain each logged sent
  exact replay.nothing_inside plain each crossed _ (replay.sent_by_tcp each logged asked to_)

/-- Such a poll does not stop before all has gone. -/
theorem not_full {before more : Records} (none_ : ∀ e ∈ (before.and more).ipLog, ¬ SentInside e) : ¬ InsideFull more := by
  classical
  unfold InsideFull
  rw [List.countP_eq_zero.mpr fun e inside => by simpa using none_ e (List.mem_append_right _ inside)]
  decide

open Classical in
/-- **No segment of another host comes back inside, and no SYN for one goes there.** So the SYNs of a dial are the frames that carry
one. -/
theorem Replay.none_went_inside {d : Dial} (replay : Replay o s steps g r) (plain : PlainHost s)
    (each : ∀ step ∈ steps, Outward s.medium step) (four : isV6 d.remote.address = false) :
    ¬ WentInside s r d (ComesBack · d.toFlow) ∧ (∀ seq, ¬ SynInside s r d seq) ∧ ∀ g : Program, synTimes s r g d =
      ((g.sent.drop d.sent).filter fun sent => ∃ seq, CarriesSyn s.medium sent.2 d.toFlow seq).map Prod.fst := by
  have none_ {carries : List U8 → Prop} (tcp : ∀ packet, carries packet → octet packet 9 = 6) : ¬ WentInside s r d carries :=
      fun went =>
    have ⟨e, inside, sent⟩ := replay.tcp_sent_inside plain.off each tcp went
    replay.none_sent_inside plain each e inside sent
  have syn {packet : List U8} {seq : Nat} (syn : CarriesSyn .Ip packet d.toFlow seq) : octet packet 9 = 6 := by
    unfold CarriesSyn at syn
    rw [show isV6 d.toFlow.remote.address = false from four] at syn
    exact syn.1.2.2.1
  refine ⟨none_ fun packet back => ?_, fun _ => none_ fun _ => syn, fun g => ?_⟩
  · unfold ComesBack at back
    rw [show isV6 d.toFlow.remote.address = false from four] at back
    exact back.1.1
  · unfold synTimes
    simpa using fun _ e inside sends => (none_ (fun _ ⟨_, there⟩ => syn there) ⟨e, inside, sends⟩).elim

end StackAccept

#print axioms StackAccept.Replay.none_sent_inside
#print axioms StackAccept.Replay.none_went_inside
