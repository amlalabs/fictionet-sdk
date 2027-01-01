import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.RecordedSyns

/-! # The wire time of a dial's last recorded SYN -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {last : Int} {x : Tx}

open Classical in
/-- A SYN of the dial in a frame counts, at the time of the frame. -/
private theorem mem_synTimes_of_frame {frame : Int × List U8} (wrote : frame ∈ g.sent.drop d.sent) {seq : Nat}
    (carries : CarriesSyn s.medium frame.2 d.toFlow seq) : frame.1 ∈ synTimes s r g d :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨wrote, decide_eq_true ⟨seq, carries⟩⟩))

open Classical in
/-- So does one that went inside the host, at the time of its event. -/
private theorem mem_synTimes_of_inside {now : Nat} {event : IpNativeRoutedEv} (among : event ∈ r.ipLog)
    (time : ipNativeRoutedTime s.ip event = some now)
    (went : SendsInside s d (fun packet => ∃ seq, CarriesSyn .Ip packet d.toFlow seq) event) :
    1000 * (now : Int) ∈ synTimes s r g d := by
  unfold synTimes
  refine List.mem_append_right _ (List.mem_map_of_mem ?_)
  simpa using ⟨event, among, went, time⟩

/-- **The last recorded SYN went at its time**, no later than the last one that counts. -/
theorem last_recorded_syn (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (went : (synTimes s r g d).max? = some last)
    (recorded : ConnectionNow codeOffsets s r d.nm fun _ log => (recordedSyns log).getLast? = some x)
    (notHeld : ¬ Withheld (tcpNameId d.nm) d.toFlow.pair x r.tcpLog) : ∃ at_ ≤ last, msOf at_ = x.t := by
  have most := (List.max?_eq_some_iff.mp went).2
  obtain ⟨cs, conn, log, named, reads, now, _, is⟩ := recorded
  obtain ⟨sent, syn⟩ := List.mem_filter.mp (List.mem_of_getLast? is)
  obtain ⟨event, entry, more, sentBy⟩ := stood.dial_sent dialled named reads now sent
  have went := stood.frameClocks.sent d dialled event entry x more sentBy
  have entry := Uniq.mem_subLog entry
  obtain ⟨_, net, pair, encodes, source, destination⟩ := TcpLayerTopJoin.sent_between reads entry sentBy
  obtain rfl := Option.some.inj (pair.symm.trans (stood.sent_pair dialled entry sentBy))
  rcases went with ⟨frame, wrote, _, _, unit, carries, clock⟩ |
    ⟨clock, _, _, packet, ⟨_, ev, _, among, is⟩, unit, carries, at_, late⟩ | held
  · exact ⟨_, most _ (mem_synTimes_of_frame wrote (carries.shows_syn unit encodes source destination syn)), clock.symm⟩
  · obtain ⟨_, bytes, down⟩ : ∃ f : StackBoundary.Frame, f.bytes = RfcFormIpReading.ipWire packet ∧
        ipEvolvedDown s.ip (.normal ev) = [.frame f] := by rcases is with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
    refine ⟨_, most _ (mem_synTimes_of_inside among rfl ⟨_, _, _, _, packet, rfl, at_ ▸ late, down, bytes, _,
      carries.shows_syn unit encodes source destination syn⟩), ?_⟩
    rw [at_]; unfold msOf Machines.callTime; omega
  · exact (notHeld held).elim

#print axioms last_recorded_syn

end StackAccept
