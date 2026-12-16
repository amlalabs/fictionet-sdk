import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import StackProofs.Top.Glue.PollDeviceGrantLengths
import LinkLayer.Lemmas.StationSend.Lookup
import IpLayer.Lemmas.WireMut

/-! # The first fourteen octets of a frame, read off the writers

A writer of a frame takes parts of the buffer, writes them and puts them back. What it puts back at
or after octet 14 leaves the Ethernet header as it was. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll.StationOctets

/-- A part taken from `start` to `stop`, and how it is put back. -/
theorem range_back {out part : Slice U8} {back : Slice U8 → Slice U8} {start stop : Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start, «end» := stop } = ok (part, back)) :
    start.val ≤ stop.val ∧ stop.val ≤ out.length ∧ part.length = stop.val - start.val ∧
      ∀ t, (back t).val = out.val.setSlice! start.val t.val := by
  by_cases inside : start.val ≤ stop.val ∧ stop.val ≤ out.length
  · obtain ⟨part', back', taken, post⟩ :=
      IpLayerWire.slice_range_mut_ok out { start, «end» := stop } inside.1 inside.2
    cases Library.ok_inj (taken.symm.trans run)
    exact ⟨inside.1, inside.2, post.length_eq, post.back_eq⟩
  · rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at run
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at run
    split at run
    · rename_i fits; exact absurd fits inside
    · simp at run

theorem from_back {out part : Slice U8} {back : Slice U8 → Slice U8} {start : Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out
      { start } = ok (part, back)) :
    start.val ≤ out.length ∧ part.length = out.length - start.val ∧
      ∀ t, (back t).val = out.val.setSlice! start.val t.val := by
  rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at run
  by_cases inside : start.val ≤ out.length
  · obtain ⟨part', back', taken, post⟩ := IpLayerWire.range_from_index_mut_ok out { start } inside
    cases Library.ok_inj (taken.symm.trans run)
    exact ⟨inside, post.length_eq, post.back_eq⟩
  · unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at run
    split at run
    · rename_i fits; exact absurd fits inside
    · simp at run

theorem to_back {out part : Slice U8} {back : Slice U8 → Slice U8} {stop : Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
      { «end» := stop } = ok (part, back)) :
    stop.val ≤ out.length ∧ part.length = stop.val ∧ part.val = out.val.take stop.val ∧
      ∀ t, (back t).val = out.val.setSlice! 0 t.val := by
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at run
  by_cases inside : stop.val ≤ out.length
  · obtain ⟨part', back', taken, post⟩ := IpLayerWire.range_to_index_mut_ok out { «end» := stop } inside
    cases Library.ok_inj (taken.symm.trans run)
    exact ⟨inside, post.length_eq, by rw [post.val_eq]; simp [List.slice], post.back_eq⟩
  · unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at run
    split at run
    · rename_i fits; exact absurd fits inside
    · simp at run

theorem setSlice_def (s t : List U8) (i : Nat) : s.setSlice! i t =
    s.take i ++ t.take (s.length - i) ++ s.drop (i + min t.length (s.length - i)) := by
  simp only [List.setSlice!]
  congr 2
  rw [List.take_eq_take_iff]; omega

/-- Writing at or after octet 14 keeps the header. -/
theorem take_setSlice {s t : List U8} {i n : Nat} (after : n ≤ i) (long : n ≤ s.length) :
    (s.setSlice! i t).take n = s.take n := by
  rw [setSlice_def, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
    Nat.min_eq_left after]

/-- Two frames with the same first fourteen octets have the same source. -/
theorem source_of_take {a b : Slice U8} (same : a.val.take 14 = b.val.take 14) :
    frameSource a = frameSource b := by
  have cut : ∀ s : List U8, (s.drop 6).take 6 = ((s.take 14).drop 6).take 6 := fun s => by
    rw [List.drop_take, List.take_take]; rfl
  unfold frameSource
  rw [cut a.val, cut b.val, same]

/-- `write_header`'s octets, whenever it returns. -/
theorem header_octets {out out' : Slice U8} {dst src : Std.Array U8 6#usize} {kind : U16}
    (run : fictionet_layer_link.write_header out dst src kind = ok out') :
    14 ≤ out.length ∧ out'.length = out.length ∧
      out'.val = dst.val ++ src.val ++ (core.num.U16.to_be_bytes kind).val ++ out.val.drop 14 := by
  have same := link_write_header_length run
  have long : 14 ≤ out.length := by
    have again := run
    unfold fictionet_layer_link.write_header at again
    obtain ⟨⟨_, _⟩, h0, again⟩ := Library.bind_ok_inv again
    obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
    obtain ⟨s2, _, again⟩ := Library.bind_ok_inv again
    obtain ⟨⟨_, _⟩, h1, again⟩ := Library.bind_ok_inv again
    obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
    obtain ⟨s5, _, again⟩ := Library.bind_ok_inv again
    obtain ⟨⟨_, _⟩, h2, again⟩ := Library.bind_ok_inv again
    have fits := (range_back h2).2.1
    rw [(Counted.len_index_mut_range h1).2.2 s5, (Counted.len_index_mut_range h0).2.2 s2] at fits
    exact fits
  obtain ⟨o, ran, octets⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec out dst src kind long)
  cases Library.ok_inj (ran.symm.trans run)
  exact ⟨long, same, octets⟩

theorem header_source {out out' : Slice U8} {dst src : Std.Array U8 6#usize} {kind : U16}
    (run : fictionet_layer_link.write_header out dst src kind = ok out') : frameSource out' = src.val := by
  have d : dst.val.length = 6 := dst.property
  have s : src.val.length = 6 := src.property
  unfold frameSource
  rw [(header_octets run).2.2, List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega),
    List.drop_of_length_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

/-- A header, then a write at or after octet 14. -/
theorem header_then {out mid final : Slice U8} {dst src : Std.Array U8 6#usize} {kind : U16}
    (run : fictionet_layer_link.write_header out dst src kind = ok mid)
    (kept : final.val.take 14 = mid.val.take 14) : frameSource final = src.val :=
  (source_of_take kept).trans (header_source run)

theorem header_value : fictionet_layer_link.HEADER.val = 14 := by
  simp [fictionet_layer_link.HEADER]

/-- A write from octet 14 on, put back. -/
theorem from_header_keeps {mid part : Slice U8} {back : Slice U8 → Slice U8}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) mid
      { start := fictionet_layer_link.HEADER } = ok (part, back)) (t : Slice U8) :
    (back t).val.take 14 = mid.val.take 14 := by
  obtain ⟨fits, _, put⟩ := from_back run
  rw [header_value] at fits put
  rw [put, take_setSlice (Nat.le_refl _) fits]

private theorem update_length {s s' : Slice U8} {k : Usize} {v : U8}
    (run : Slice.update s k v = ok s') : s'.length = s.length := by
  unfold Slice.update at run
  split at run
  · simp at run
  · cases Library.ok_inj run
    simp [Slice.length]

/-- A Neighbor Discovery body keeps the length of its buffer. -/
theorem nd_body_length {message : fictionet_layer_link.ndwire.NdOut} {address : Std.Array U8 6#usize}
    {body part : Slice U8} (run : fictionet_layer_link.ndwire.write message address body = ok part) :
    part.length = body.length := by
  unfold fictionet_layer_link.ndwire.write at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨made, _, run⟩ := Library.bind_ok_inv run
  cases made with
  | Err _ => exact slice_fill_zero_length run
  | Ok _ =>
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, h0, run⟩ := Library.bind_ok_inv run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨s3, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, h1, run⟩ := Library.bind_ok_inv run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨s6, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, u1, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, u2, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, h2, run⟩ := Library.bind_ok_inv run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨s9, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, h3, run⟩ := Library.bind_ok_inv run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨s12, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, h4, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, s14⟩, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ((Counted.len_index_mut_range_from h4).2 s14).trans
      (((Counted.len_index_mut_range h3).2.2 s12).trans (((Counted.len_index_mut_range h2).2.2 s9).trans
        ((update_length u2).trans ((update_length u1).trans
          (((Counted.len_index_mut_range h1).2.2 s6).trans ((Counted.len_index_mut_range h0).2.2 s3))))))

/-- A whole body put back behind the header. -/
theorem body_octets {mid body part : Slice U8} {back : Slice U8 → Slice U8}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) mid
      { start := fictionet_layer_link.HEADER } = ok (body, back)) (whole : part.length = body.length) :
    (back part).val = mid.val.take 14 ++ part.val := by
  obtain ⟨fits, length, put⟩ := from_back run
  rw [header_value] at fits length put
  have size : part.val.length = mid.val.length - 14 := whole.trans length
  have all : part.val.take (mid.val.length - 14) = part.val := List.take_of_length_le (by omega)
  have none_ : mid.val.drop (14 + min part.val.length (mid.val.length - 14)) = [] :=
    List.drop_of_length_le (by omega)
  rw [put, setSlice_def, all, none_, List.append_nil]

end StackGlue.Poll.StationOctets
