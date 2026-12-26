import CoreProofs.Lemmas.CountedLength
import LinkLayer.Effect.Discovery.EmitRs
import LinkLayer.Lemmas.StationSend.Lookup

/-! # What a Router Solicitation leaves, for the link's users

`discovery::Link::emit_rs` writes one frame and changes four values of the link. The frame is 14 octets of
Ethernet header, then the packet; what the packet does not reach of the buffer stays. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkSolicited

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The buffer `out'` that a Router Solicitation leaves in place of `out`. -/
structure Frame (s : Link M A N O N6 R6 D6 Ow OU) (out out' : Slice U8) (message : ndwire.NdOut) : Prop where
  source : nd.Nd.assigned_source mem s.nd = ok message.source
  asks : message.header = .RouterSolicitation ∧ message.destination = nd.ALL_ROUTERS ∧
    message.option = if message.source = 0#u128 then .Nothing else .Source
  station : nd.group_link nd.ALL_ROUTERS = ok message.to
  length : out'.length = out.length
  header : out'.val.take 14 = message.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val
  packet : ∃ body packet : Slice U8, body.val = out.val.drop 14 ∧
    ndwire.write message s.address body = ok packet ∧
    out'.val.drop 14 = (out.val.drop 14).setSlice! 0 packet.val

/-- The link `s'` that a Router Solicitation at `now` leaves. The next one is planned unless this was the
last or an advertisement came in this very millisecond. -/
structure Counted (s s' : Link M A N O N6 R6 D6 Ow OU) (now : U64) (sent : U8) (next due : U64) : Prop where
  count : sent.val = s.nd.solicitations.val + 1
  planned : s.nd.last_rs ≠ .At now → sent < nd.MAX_RTR_SOLICITATIONS →
    discovery.active_at (core.num.U64.saturating_add now nd.RTR_SOLICITATION_INTERVAL_MS) = ok next
  last : s.nd.last_rs = .At now ∨ ¬ sent < nd.MAX_RTR_SOLICITATIONS → next = core.num.U64.MAX
  link : s' = { s with
    nd := { s.nd with solicitations := sent, solicit_at := next, last_rs := .At now }
    due := due }

private theorem setSlice_behind (head rest packet : List U8) :
    (head ++ rest).setSlice! head.length packet = head ++ rest.setSlice! 0 packet := by
  simp only [List.setSlice!, List.take_left, List.length_append, Nat.add_sub_cancel_left, List.take_zero,
    List.nil_append, Nat.sub_zero, Nat.zero_add, List.drop_append, List.append_assoc]
  rw [List.drop_of_length_le (by omega), List.nil_append]

variable {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {out out' : Slice U8}

/-- **What `emit_rs` returns**: the frame, and the link with the solicitation counted. -/
theorem emit_rs (run : discovery.Link.emit_rs mem s now out = ok (s', out')) :
    (∃ message, Frame mem s out out' message) ∧ ∃ sent next due, Counted s s' now sent next due := by
  obtain ⟨message, framed, body, packet, back, sent, next, due, ran⟩ := LinkEffect.emit_rs_effect mem run
  have long := LinkEffect.write_header_fits ran.header
  obtain ⟨framed', again, octets⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec out message.to s.address IPV6 long)
  obtain rfl := Library.ok_inj (again.symm.trans ran.header)
  have to_len : message.to.val.length = 6 := message.to.property
  have from_len : s.address.val.length = 6 := s.address.property
  have kind_len : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
  have head_len : (message.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).length = 14 := by
    simp [to_len, from_len, kind_len]
  have room : 14 ≤ out.val.length := long
  have framed_len : framed'.val.length = out.val.length := by
    rw [octets, List.length_append, head_len, List.length_drop]; omega
  have start : HEADER.val = 14 := by simp [HEADER]
  have fits : HEADER.val ≤ framed'.length := by
    change HEADER.val ≤ framed'.val.length; omega
  obtain ⟨⟨body', back'⟩, taken, part, -, put⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } framed' fits)
  have behind := ran.behind
  rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, taken, ok.injEq, Prod.mk.injEq] at behind
  obtain ⟨rfl, rfl⟩ := behind
  have whole : out'.val = (message.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val) ++
      (out.val.drop 14).setSlice! 0 packet.val := by
    rw [← setSlice_behind, head_len, ← octets, ran.frame, ← start]; exact put packet
  refine ⟨⟨message, ran.source, ran.asks, ran.station, ?_, ?_, body', packet, ?_, ran.written, ?_⟩,
    sent, next, due, ?_, ran.planned, ran.last, ran.link⟩
  · change out'.val.length = out.val.length
    rw [whole, List.length_append, head_len, List.length_setSlice!, List.length_drop]; omega
  · rw [whole, List.take_left' head_len]
  · rw [part, start, octets, List.drop_left' head_len]
  · rw [whole, List.drop_left' head_len]
  · have added := _root_.Counted.uscalar_add_ok ran.counted
    simpa using added

/-- The frame is as long as the buffer. -/
theorem emit_rs_length (run : discovery.Link.emit_rs mem s now out = ok (s', out')) : out'.length = out.length :=
  let ⟨_, frame⟩ := (emit_rs mem run).1
  frame.length

/-- The frame's source, octets 6 to 11, is the link's own address. -/
theorem emit_rs_source (run : discovery.Link.emit_rs mem s now out = ok (s', out')) :
    (out'.val.drop 6).take 6 = s.address.val := by
  obtain ⟨message, frame⟩ := (emit_rs mem run).1
  have to_len : message.to.val.length = 6 := message.to.property
  have from_len : s.address.val.length = 6 := s.address.property
  have cut : (out'.val.drop 6).take 6 = ((out'.val.take 14).drop 6).take 6 := by
    rw [List.drop_take, List.take_take]; rfl
  rw [cut, frame.header, List.append_assoc, List.drop_append_of_le_length (by omega),
    List.drop_of_length_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

end LinkSolicited
