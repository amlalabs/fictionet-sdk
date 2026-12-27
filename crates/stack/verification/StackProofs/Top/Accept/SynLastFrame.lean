import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.RecordedSyns

/-! # The wire time of a dial's last recorded SYN -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open Classical in
/-- The time of each frame carrying a SYN of the dial, with the frames still in ledger order. -/
private theorem mem_synTimes_of_frame {medium : fictionet_layer_link.Medium} {g : Program} {d : Dial}
    {frame : Int × List U8} (wrote : frame ∈ g.sent.drop d.sent)
    {seq : Nat} (carries : CarriesSyn medium frame.2 d.toFlow seq) : frame.1 ∈ synTimes g medium d :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨wrote, decide_eq_true ⟨seq, carries⟩⟩)

open Classical in
private theorem synTimes_ordered {medium : fictionet_layer_link.Medium} {g : Program} {d : Dial}
    (ordered : g.sent.Pairwise fun a b => a.1 ≤ b.1) : (synTimes g medium d).Pairwise (· ≤ ·) := by
  unfold synTimes
  rw [List.pairwise_map]
  exact (ordered.sublist (List.drop_sublist ..)).sublist (List.filter_sublist ..)

private theorem time_le_last {times : List Int} (ordered : times.Pairwise (· ≤ ·))
    {last t : Int} (end_ : times.getLast? = some last) (inside : t ∈ times) : t ≤ last := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp end_
  rcases List.mem_append.mp inside with before | same
  · exact (List.pairwise_append.mp ordered).2.2 t before last List.mem_cons_self
  · obtain rfl := List.mem_singleton.mp same
    exact le_rfl

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {last : Int} {x : Tx}

/-- When the last recorded SYN went, its frame has its time, and is no later than the last SYN frame. -/
theorem last_recorded_syn_frame (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (went : (synTimes g s.medium d).getLast? = some last)
    (recorded : ConnectionNow codeOffsets s r d.nm fun _ log => (recordedSyns log).getLast? = some x)
    (notHeld : ¬ Withheld (tcpNameId d.nm) d.toFlow.pair x r.tcpLog) :
    ∃ frame ∈ g.sent.drop d.sent, CarriesSyn s.medium frame.2 d.toFlow x.seg.header.seq.toNat ∧
      msOf frame.1 = x.t ∧ frame.1 ≤ last := by
  obtain ⟨cs, conn, log, named, reads, now, _, is⟩ := recorded
  obtain ⟨sent, syn⟩ := List.mem_filter.mp (List.mem_of_getLast? is)
  obtain ⟨event, entry, more, sentBy⟩ := stood.dial_sent dialled named reads now sent
  rcases stood.frameClocks.sent d dialled event entry x more sentBy with
    ⟨frame, wrote, _, _, unit, carries, clock⟩ | held
  · have entry := Uniq.mem_subLog entry
    obtain ⟨_, net, pair, encodes, source, destination⟩ := TcpLayerTopJoin.sent_between reads entry sentBy
    obtain rfl := Option.some.inj (pair.symm.trans (stood.sent_pair dialled entry sentBy))
    have frameSyn := carries.shows_syn unit encodes source destination syn
    exact ⟨frame, wrote, frameSyn, clock.symm,
      time_le_last (synTimes_ordered stood.frameClocks.ordered) went (mem_synTimes_of_frame wrote frameSyn)⟩
  · exact (notHeld held).elim

#print axioms last_recorded_syn_frame

end StackAccept
