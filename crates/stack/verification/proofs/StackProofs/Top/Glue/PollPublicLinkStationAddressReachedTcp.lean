import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.tx_EthPlan
import StackProofs.Effect.Stack.SyncLinkDue
import LinkLayer.Top.Written
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedOctets

/-! # The stack's own writer of a TCP frame on Ethernet

The stack writes this header itself, without a call of the Link for an IPv4 hop. It reads the same
address. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerArp LinkLayerState LinkLayerTop StackGlue.Poll.StationOctets

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

private theorem source_of_twelve {a b : Slice U8} (same : a.val.take 12 = b.val.take 12) :
    frameSource a = frameSource b := by
  have cut : ∀ s : List U8, (s.drop 6).take 6 = (s.take 12).drop 6 := fun s => by rw [List.drop_take]
  unfold frameSource
  rw [cut a.val, cut b.val, same]

/-- Six octets written at octet 6 are the source. -/
private theorem source_written {a : Slice U8} {s t : List U8} (written : a.val = s.setSlice! 6 t)
    (six : t.length = 6) (long : 12 ≤ s.length) : frameSource a = t := by
  have all : t.take (s.length - 6) = t := List.take_of_length_le (by omega)
  have front : (s.take 6).length = 6 := by simp; omega
  unfold frameSource
  rw [written, setSlice_def, all, List.append_assoc, List.drop_append_of_le_length (by omega),
    List.drop_of_length_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

/-- A whole front part put back has its own source. -/
private theorem source_front {a t : Slice U8} {s : List U8} (written : a.val = s.setSlice! 0 t.val)
    (long : 14 ≤ t.length) (fits : t.length ≤ s.length) : frameSource a = frameSource t := by
  have all : t.val.take (s.length - 0) = t.val := List.take_of_length_le (by simpa using fits)
  apply source_of_take
  rw [written, setSlice_def, all, List.take_zero, List.nil_append, List.take_append_of_le_length long]

/-- The stack's own writer of a TCP frame on Ethernet reads the same address. -/
theorem emit_tcp_eth_station {M B G C O : Type} (memory : fictionet_layer_tcp.memory.Memory M B G C O)
    {before after : stackOn! lm im} {tcp tcp' : fictionet_layer_tcp.Tcp M B G C O} {plan : tx.EthPlan}
    {buffer octets : Slice U8} (ethernet : before.link.medium = .Ethernet)
    (ran : tx.Stack.emit_tcp_eth lm.mem im.mem memory before tcp plan buffer = ok (after, tcp', octets)) :
    StationLater before.link after.link ∧
      (octets.val = buffer.val ∨ frameSource octets = before.link.address.val) := by
  unfold tx.Stack.emit_tcp_eth at ran
  dsimp only at ran
  split at ran
  swap
  · obtain ⟨rfl, _, rfl⟩ := (by simpa using Library.ok_inj ran :
      _ = after ∧ tcp = tcp' ∧ buffer = octets)
    exact ⟨.refl _, .inl rfl⟩
  rename_i fits
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨header, inner⟩, whole⟩, room⟩ := fits
  have fourteen : 14 ≤ plan.hdr_len.val := by rw [← header_value]; exact header
  have inner' : plan.hdr_len.val ≤ plan.total.val := inner
  have whole' : plan.total.val ≤ plan.frame_len.val := whole
  obtain ⟨⟨out1, back⟩, h0, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, back1⟩, h1, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, s1⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, back2⟩, h2, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨ip, s3⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨self1, out3⟩, hop, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨big, size1, _, put⟩ := to_back h0
  have size2 : (back2 s3).length = plan.frame_len.val :=
    ((Counted.len_index_mut_range h2).2.2 s3).trans (((Counted.len_index_mut_range h1).2.2 s1).trans size1)
  have third : StationLater before.link self1.link ∧ out3.length = plan.frame_len.val ∧
      frameSource out3 = before.link.address.val := by
    cases next : plan.link_request.next_hop with
    | V4 _ =>
      simp only [next] at hop
      obtain ⟨⟨_, back3⟩, h3, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨_, _, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨s6, _, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨⟨s7, back4⟩, h4, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨s8, own, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨s9, copied, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨⟨_, back5⟩, h5, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨_, _, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨s12, _, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hop
      have size3 := ((Counted.len_index_mut_range h3).2.2 s6).trans size2
      have size4 := ((Counted.len_index_mut_range h4).2.2 s9).trans size3
      refine ⟨.refl _, ((Counted.len_index_mut_range h5).2.2 s12).trans size4, ?_⟩
      obtain ⟨_, _, _, put5⟩ := range_back h5
      obtain ⟨_, _, seven, put4⟩ := range_back h4
      have last : frameSource (back5 s12) = frameSource (back4 s9) := by
        apply source_of_twelve
        have twelve : (12#usize : Usize).val = 12 := rfl
        rw [put5, twelve, take_setSlice (Nat.le_refl _) (by change 12 ≤ (back4 s9).length; omega)]
      have value : s9.val = before.link.address.val := by
        have same := (Counted.len_copy_from_slice copied).2
        obtain ⟨_, again, rfl⟩ := Library.ok_of_spec
          (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 same.symm)
        cases Library.ok_inj (again.symm.trans copied)
        rw [← Library.ok_inj own, Std.Array.val_to_slice]
      rw [last, source_written (put4 s9) (by rw [value]; exact before.link.address.property)
        (by change 12 ≤ (back3 s6).length; omega), value]
    | V6 _ =>
      simp only [next] at hop
      obtain ⟨⟨s4, back3⟩, h3, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨⟨link, s5⟩, wrapped, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨self2, sync, hop⟩ := Library.bind_ok_inv hop
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hop
      obtain ⟨_, size4, _, put3⟩ := to_back h3
      have size5 : s5.length = plan.total.val := (LinkLayerTop.Written.wrap_resolved wrapped).length.trans size4
      refine ⟨?_, ((Counted.len_index_mut_range_to h3).2.2 s5).trans size2, ?_⟩
      · have moved := StationLater.wrap_resolved wrapped
        rw [StackEffect.sync_link_due_eq] at sync
        split at sync <;> (rw [← Library.ok_inj sync]; exact moved)
      · rw [source_front (put3 s5) (by omega) (by change s5.length ≤ (back2 s3).length; omega)]
        exact (Written.resolved_ethernet ethernet wrapped).2
  have done : ∀ t : Slice U8, t.length = plan.frame_len.val → frameSource t = before.link.address.val →
      frameSource (back t) = before.link.address.val := fun t size source => by
    rw [source_front (put t) (by omega) (by change t.length ≤ buffer.length; omega), source]
  split at ran
  · obtain ⟨⟨_, back3⟩, h3, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨s5, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    obtain ⟨_, _, put3⟩ := from_back h3
    refine ⟨third.1, .inr (done _ (((Counted.len_index_mut_range_from h3).2 s5).trans third.2.1) ?_)⟩
    rw [← third.2.2]
    apply source_of_take
    rw [put3, take_setSlice (by omega) (by change 14 ≤ out3.length; have := third.2.1; omega)]
  · cases Library.ok_inj ran
    exact ⟨third.1, .inr (done _ third.2.1 third.2.2)⟩

#print axioms emit_tcp_eth_station

end StackGlue.Poll
