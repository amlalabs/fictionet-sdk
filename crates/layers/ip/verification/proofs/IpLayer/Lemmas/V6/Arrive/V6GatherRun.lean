import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop

/-! What a run of `v6.keep` is on a fragment that can be read: a drop before it ends any reassembly, or the expiry before
the fragment and then its place in a slot, where `v6.join` joins it to the others. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open fictionet_core.layer (Arrival)
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `v6.gather` reads of a fragment: its header `f`, the first octet `start` of its data in the datagram, the
octet `from_` of the packet where the data starts, and the `data`. -/
structure GatherReads (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (f : fictionet_proto_ip.ipv6.Fragment) (start from_ : Usize) (data : Slice U8) : Prop where
  fragment : fictionet_proto_ip.ipv6.fragment_at p at_f = ok (some f)
  start : UScalar.cast .Usize f.offset * 8#usize = ok start
  data_at : at_f + 8#usize = ok from_
  data : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
    { start := from_, «end» := h.end } = ok data

/-- The key of the datagram that the fragment is of. -/
abbrev gatherKey (h : fictionet_proto_ip.ipv6.Packet) (f : fictionet_proto_ip.ipv6.Fragment) : reasm.Key :=
  { source := h.source, destination := h.destination, id := f.identification, version := .V6, protocol := 0#u8 }

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
  {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data : Slice U8}

private theorem head_val : (reasm.HEAD : Usize).val = 128 := by simp [reasm.HEAD]

private theorem clock_run {now x eff : U64} (clock : (if now > x then now else x) = eff) :
    (if now > x then ok now else ok x) = (ok eff : Result U64) := by
  rw [← clock]; split_ifs <;> rfl

/-- One with no data, with its header past octet 128, or with data past what a slot holds, is not kept. -/
theorem fragment_of_none {room : Usize} (reads : GatherReads p h at_f f start from_ data)
    (why : data.length = 0 ∨ 128 < at_f.val ∨ room.val < start.val + data.length) :
    v6.fragment_of p h at_f room = ok none := by
  obtain ⟨empty, empty_run, empty_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
  unfold v6.fragment_of
  refine v6_step_bind reads.fragment ?_; simp only [lift, bind_ok]
  refine v6_step_bind reads.start (v6_step_bind reads.data_at (v6_step_bind reads.data (v6_step_bind empty_run ?_)))
  by_cases none_ : empty = true
  · exact ite_eq_left none_
  rw [ite_eq_right none_]
  have some_ : data.length ≠ 0 := fun no => none_ (empty_iff.mpr no)
  by_cases far : at_f > reasm.HEAD
  · exact ite_eq_left far
  rw [ite_eq_right far]
  have near : ¬ 128 < at_f.val := fun more => far (by show (reasm.HEAD : Usize).val < at_f.val; rw [head_val]; exact more)
  by_cases long : Slice.len data > room
  · exact ite_eq_left long
  rw [ite_eq_right long]
  obtain ⟨rest, rest_run, rest_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := room) (y := Slice.len data) (by scalar_tac))
  refine v6_step_bind rest_run ?_
  have size := Slice.len_val data
  exact ite_eq_left (show rest.val < start.val by omega)

/-- Any other is, under the key of its datagram. -/
theorem fragment_of_some {room : Usize} (reads : GatherReads p h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (fits : start.val + data.length ≤ room.val) :
    v6.fragment_of p h at_f room = ok (some (f, gatherKey h f)) := by
  obtain ⟨empty, empty_run, empty_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
  have empty_ : empty = false := Bool.eq_false_iff.mpr fun yes => by have := empty_iff.mp yes; omega
  have far : ¬ at_f > reasm.HEAD := fun more => by
    have : (reasm.HEAD : Usize).val < at_f.val := more
    rw [head_val] at this; omega
  have long : ¬ Slice.len data > room := by scalar_tac
  obtain ⟨rest, rest_run, rest_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := room) (y := Slice.len data) (by scalar_tac))
  rw [Slice.len_val] at rest_val
  have past : ¬ start > rest := fun more => by have : rest.val < start.val := more; omega
  unfold v6.fragment_of
  refine v6_step_bind reads.fragment ?_; simp only [lift, bind_ok]
  refine v6_step_bind reads.start (v6_step_bind reads.data_at (v6_step_bind reads.data (v6_step_bind empty_run ?_)))
  simp only [empty_, Bool.false_eq_true, ↓reduceIte, far, long]
  exact v6_step_bind rest_run (ite_eq_right past)

/-- A fragment that is not kept changes nothing. -/
theorem v6_gather_dropped (now : U64) (reads : GatherReads p h at_f f start from_ data)
    (why : data.length = 0 ∨ 128 < at_f.val ∨ s.reasm.data_max.val < start.val + data.length) :
    v6.gather mem s now cast p h at_f = ok (Arrival.Done, s) := by
  unfold v6.gather v6.keep
  simp only [fragment_of_none reads why, bind_ok, Std.uncurry_apply_pair]

/-- The headers of a fragment up to the end of its Fragment header, and what `v6.join` reads of them. -/
structure HeadReads (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f from_ : Usize) (data head : Slice U8) :
    Prop where
  run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := from_ } = ok head
  size : Slice.len head = from_
  len : h.end - Slice.len head = ok (Slice.len data)
  at_ : Slice.len head - 8#usize = ok at_f
  ecn : fictionet_proto_ip.ipv6.ecn head = fictionet_proto_ip.ipv6.ecn p
  before : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) head { «end» := at_f } =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f }
  field : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) head { start := at_f } =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := at_f, «end» := from_ }

private theorem index_to {s : Slice U8} {last : Usize} (within : last.val ≤ s.length) :
    ∃ part, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := last } = ok part ∧
      part.val = s.val.slice 0 last.val ∧ part.length = last.val :=
  ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := last } s within)

private theorem index_from {s : Slice U8} {first : Usize} (within : first.val ≤ s.length) :
    ∃ part, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := first } = ok part ∧
      part.val = s.val.drop first.val :=
  have ⟨part, run, value, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := first } s within)
  ⟨part, run, value⟩

/-- The data lies behind the Fragment header and within the packet. -/
theorem GatherReads.within (reads : GatherReads p h at_f f start from_ data) :
    from_.val ≤ h.end.val ∧ h.end.val ≤ p.length ∧ data.val = p.val.slice from_.val h.end.val ∧
      data.length = h.end.val - from_.val := by
  obtain ⟨ordered, within⟩ : from_.val ≤ h.end.val ∧ h.end.val ≤ p.length := by
    have run := reads.data
    rw [Slice.index_SliceIndexRangeUsizeSliceInst] at run
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index, UScalar.le_equiv] at run
    split at run
    · assumption
    · exact absurd run fail_not_ok
  obtain ⟨part, part_run, value, size⟩ := IpLayerReassemble.slice_range_index_ok p from_ h.end ordered within
  rw [Library.ok_inj (reads.data.symm.trans part_run)]
  exact ⟨ordered, within, value, size⟩

/-- Every fragment with data has them. -/
theorem GatherReads.head (reads : GatherReads p h at_f f start from_ data) :
    ∃ head, HeadReads p h at_f from_ data head := by
  have eight : (8#usize : Usize).val = 8 := rfl
  have from_val : from_.val = at_f.val + 8 := by
    have sum := UScalar.add_equiv at_f 8#usize
    rw [reads.data_at] at sum
    exact sum.2.1
  obtain ⟨ordered, within, _, size⟩ := reads.within
  obtain ⟨head, head_run, head_eq, head_len⟩ := index_to (s := p) (last := from_) (by omega)
  have len_val : (Slice.len head).val = from_.val := head_len
  have data_val : (Slice.len data).val = data.length := rfl
  have octet : ∀ i < from_.val, head.val[i]? = p.val[i]? := fun i below => by
    rw [head_eq, List.getElem?_slice 0 from_.val i p.val ⟨by simp only [Slice.length] at within; omega, by omega⟩]
    simp only [Nat.zero_add]
  refine ⟨head, ⟨head_run, UScalar.eq_of_val_eq len_val, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨z, run, value, _⟩ := ok_of_spec (UScalar.sub_spec (x := h.end) (y := Slice.len head) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  · obtain ⟨z, run, value, _⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len head) (y := 8#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  · have read : ∀ i : Usize, i.val < 8 → Slice.index_usize head i = Slice.index_usize p i := fun i below => by
      obtain ⟨x, x_run, x_val⟩ := ok_of_spec (Slice.index_usize_spec head i (by omega))
      obtain ⟨y, y_run, y_val⟩ := ok_of_spec (Slice.index_usize_spec p i (by omega))
      rw [x_run, y_run]
      have same := octet i.val (by omega)
      rw [List.getElem?_eq_getElem (by simp only [Slice.length] at head_len; omega),
        List.getElem?_eq_getElem (by simp only [Slice.length] at within; omega)] at same
      rw [x_val, y_val, Option.some.inj same]
    unfold fictionet_proto_ip.ipv6.ecn
    simp only [read 1#usize (by decide)]
  · obtain ⟨x, x_run, x_val, _⟩ := index_to (s := head) (last := at_f) (by omega)
    obtain ⟨y, y_run, y_val, _⟩ := index_to (s := p) (last := at_f) (by omega)
    rw [x_run, y_run]
    refine congrArg ok (Slice.ext _ _ ?_)
    rw [x_val, y_val, head_eq]
    simp only [List.slice, List.drop_zero, List.take_take, Nat.sub_zero]
    congr 1; omega
  · obtain ⟨x, x_run, x_val⟩ := index_from (s := head) (first := at_f) (by omega)
    obtain ⟨y, y_run, y_val, _⟩ := IpLayerReassemble.slice_range_index_ok p at_f from_ (by omega) (by omega)
    rw [x_run, y_run]
    refine congrArg ok (Slice.ext _ _ ?_)
    rw [x_val, y_val, head_eq]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.drop_take]

/-- What `v6.keep` does with a fragment that can be read, once the expiry before it and `slot_for` have run: its data
into the slot, and the slot's record joined. -/
theorem v6_keep_run {now eff : U64} (reads : GatherReads p h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then now else s.host.now) = eff)
    (expired : Ip.expire_key mem s (gatherKey h f) eff = ok s1)
    (placed : Ip.unplaced mem s1 (gatherKey h f) = ok false) {slot : Usize}
    {r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (found : v4.slot_for mem s1.reasm (gatherKey h f) eff v6.REASSEMBLY_MS = ok (slot, r0))
    {head : Slice U8} (heads : HeadReads p h at_f from_ data head) :
    v6.keep mem s now cast p h at_f =
      if slot = r0.count then ok (none, { s1 with host := { s1.host with now := eff }, reasm := r0 }) else (do
        let (placed, r1) ← reasm.Reassembly.place mem r0 slot start data reasm.Overlaps.Refused
        let (b, r2) ← v6.join mem r1 slot placed f h cast head
        if b then ok (some slot, { s1 with host := { s1.host with now := eff }, reasm := r2 })
        else ok (none, { s1 with host := { s1.host with now := eff }, reasm := r2 })) := by
  unfold v6.keep
  simp only [fragment_of_some reads some_ near room, bind_ok, Std.uncurry_apply_pair, clock_run clock, expired, placed,
    found, Bool.false_eq_true, ↓reduceIte, lift, reads.start, reads.data_at, reads.data, heads.run]

/-- A fragment that finds no place changes nothing after the expiry. -/
theorem v6_keep_unplaced {now eff : U64} (reads : GatherReads p h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ s.reasm.data_max.val)
    (clock : (if now > s.host.now then now else s.host.now) = eff)
    (expired : Ip.expire_key mem s (gatherKey h f) eff = ok s1)
    (unplaced : Ip.unplaced mem s1 (gatherKey h f) = ok true) :
    v6.keep mem s now cast p h at_f = ok (none, s1) := by
  unfold v6.keep
  simp only [fragment_of_some reads some_ near room, bind_ok, Std.uncurry_apply_pair, clock_run clock, expired, unplaced,
    ↓reduceIte]

section Join

variable {r r1 r2 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {slot end_ : Usize} {head : Slice U8}

/-- Data that overlaps ends the gathering: the datagram is abandoned. -/
theorem v6_join_overlap (abandoned : reasm.Reassembly.abandon mem r slot = ok r1) :
    v6.join mem r slot .Overlap f h cast head = ok (false, r1) := by
  unfold v6.join
  simp only [bind_ok, ↓reduceIte, abandoned]

/-- The slot is freed when the end of the data does not fit the other fragments. -/
theorem v6_join_past (reads : GatherReads p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (end_run : start + Slice.len data = ok end_) (ends : reasm.Reassembly.ends mem r slot end_ f.more = ok (false, r1))
    (freed : reasm.Reassembly.free mem r1 slot = ok r2) :
    v6.join mem r slot .In f h cast head = ok (false, r2) := by
  unfold v6.join
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift, reads.start, heads.len, end_run, ends, freed,
    Std.uncurry_apply_pair]

/-- So it is when the ECN codes do not fit each other. -/
theorem v6_join_mixed (reads : GatherReads p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (end_run : start + Slice.len data = ok end_) (ends : reasm.Reassembly.ends mem r slot end_ f.more = ok (true, r1))
    {code : U8} (ecn : fictionet_proto_ip.ipv6.ecn p = ok code)
    (mark : reasm.Reassembly.mark_ecn mem r1 slot code = ok (false, r2)) (freed : reasm.Reassembly.free mem r2 slot = ok r3) :
    v6.join mem r slot .In f h cast head = ok (false, r3) := by
  unfold v6.join
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift, reads.start, heads.len, end_run, ends, heads.ecn, ecn, mark,
    freed, Std.uncurry_apply_pair]

/-- The end and the ECN code of the data fit the slot of `r`; `r2` has them. -/
structure JoinFits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p : Slice U8) (f : fictionet_proto_ip.ipv6.Fragment)
    (start : Usize) (data : Slice U8) (slot : Usize) (r r2 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  runs : ∃ end_ code r1, start + Slice.len data = ok end_ ∧ reasm.Reassembly.ends mem r slot end_ f.more = ok (true, r1) ∧
    fictionet_proto_ip.ipv6.ecn p = ok code ∧ reasm.Reassembly.mark_ecn mem r1 slot code = ok (true, r2)

/-- Then the slot may be complete, unless this is the first fragment and its headers are not kept yet. -/
theorem v6_join_later (reads : GatherReads p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (fits : JoinFits mem p f start data slot r r2)
    (kept : start = 0#usize → ∃ slots own, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok slots ∧
      Slice.index_usize slots slot = ok own ∧ own.head ≠ 0#usize)
    {whole : Bool} (complete : reasm.Reassembly.complete mem r2 slot = ok whole) :
    v6.join mem r slot .In f h cast head = ok (whole, r2) := by
  obtain ⟨end_, code, r1, end_run, ends, ecn, mark⟩ := fits.runs
  unfold v6.join
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift, reads.start, heads.len, end_run, ends, heads.ecn, ecn, mark,
    Std.uncurry_apply_pair]
  by_cases first : start = 0#usize
  · obtain ⟨slots, own, slots_run, own_run, some_⟩ := kept first
    simp only [first, ↓reduceIte, slots_run, own_run, some_, complete, bind_ok]
  · simp only [first, ↓reduceIte, complete, bind_ok]

/-- The headers of the first fragment are kept with its record. -/
theorem v6_join_first (reads : GatherReads p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (fits : JoinFits mem p f start data slot r r2) (first : start = 0#usize) {slots slots' : Slice reasm.Slot}
    {own own' : reasm.Slot} (slots_run : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok slots)
    (own_run : Slice.index_usize slots slot = ok own) (none_ : own.head = 0#usize) {headers quote octets : Slice U8}
    (headers_run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f } =
      ok headers) (kept : reasm.Reassembly.keep_headers mem r2 slot headers = ok r3) {back : Slice reasm.Slot → Sl}
    (slots_mut : mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r3.slots = ok (slots', back))
    {back' : reasm.Slot → Slice reasm.Slot} (own_mut : Slice.index_mut_usize slots' slot = ok (own', back'))
    (quote_run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
      { start := at_f, «end» := from_ } = ok quote)
    (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 own'.zero_quote.to_slice quote = ok octets) {whole : Bool}
    (complete : reasm.Reassembly.complete mem { r3 with slots := back (back' { own' with
      zero := Slice.len data, cast := cast, next := f.next_header, field := h.field,
      zero_quote := Array.from_slice own'.zero_quote octets }) } slot = ok whole) :
    v6.join mem r slot .In f h cast head = ok (whole, { r3 with slots := back (back' { own' with
      zero := Slice.len data, cast := cast, next := f.next_header, field := h.field,
      zero_quote := Array.from_slice own'.zero_quote octets }) }) := by
  obtain ⟨end_, code, r1, end_run, ends, ecn, mark⟩ := fits.runs
  unfold v6.join
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift, reads.start, heads.len, end_run, ends, heads.ecn, ecn, mark,
    Std.uncurry_apply_pair]
  simp only [first, ↓reduceIte, slots_run, own_run, none_, heads.at_, heads.before, heads.field, headers_run, kept,
    slots_mut, own_mut, Array.to_slice_mut, quote_run, copy, complete, bind_ok, Std.uncurry_apply_pair]

end Join

end IpLayerV6
