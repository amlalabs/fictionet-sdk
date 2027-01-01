import Ipv4Options
import IpLayer.Effect.Options4.Stamp
import IpLayer.Lemmas.Options4.Originated

/-! # `options4::header_of`, the one place proofs read it

It lays the options into an empty header of 60 octets and answers what this host sends for them (`Originated`), or
refuses those that no datagram may carry. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerWire IpLayerOptions Ipv4Options

set_option autoImplicit false

namespace IpEffect

private theorem read_oct (header : Std.Array U8 60#usize) {i : Usize} (inside : i.val < 60) :
    ∃ x, Array.index_usize header i = ok x ∧ x.val = oct header i.val := by
  obtain ⟨x, ran, is⟩ := ok_of_spec (Array.index_usize_spec header i (by simpa using inside))
  exact ⟨x, ran, by simp [oct, inside, is]⟩

/-- `run` ends at the first Timestamp option of `items` in which nothing is recorded yet, in the step on it, or, when
there is none, with `header` as it is. -/
private def Finds (header : Std.Array U8 60#usize) (source : Std.Array U8 4#usize) (now : U64)
    (items : List (Nat × RawOption))
    (run : Result (core.result.Result (Std.Array U8 60#usize) options4.OptionsError)) : Prop :=
  (run = ok (.Ok header) ∧ ∀ p len data, (p, .tlv 68 len data) ∈ items → byteAt data 0 ≠ 5) ∨
  ∃ (before after : List (Nat × RawOption)) (pos : Usize) (len : Nat) (data : Bytes),
    items = before ++ (pos.val, .tlv 68 len data) :: after ∧ byteAt data 0 = 5 ∧ run = (do
      let (done, header1) ← options4.stamp header pos source now
      if done then ok (.Ok header1) else ok (.Err .NoRoomForTime))

private theorem Finds.behind {header : Std.Array U8 60#usize} {source : Std.Array U8 4#usize} {now : U64}
    {items : List (Nat × RawOption)} {x : Nat × RawOption}
    {run : Result (core.result.Result (Std.Array U8 60#usize) options4.OptionsError)}
    (later : Finds header source now items run) (other : ∀ len data, x.2 = .tlv 68 len data → byteAt data 0 ≠ 5) :
    Finds header source now (x :: items) run := by
  rcases later with ⟨same, none⟩ | ⟨before, after, pos, len, data, rfl, rest⟩
  · refine .inl ⟨same, fun p len data is => ?_⟩
    rcases List.mem_cons.mp is with rfl | mem
    · exact other _ _ rfl
    · exact none p len data mem
  · exact .inr ⟨x :: before, after, pos, len, data, rfl, rest⟩

private theorem loop_spec (header : Std.Array U8 60#usize) (source : Std.Array U8 4#usize) (now : U64) (length : Usize)
    (short : length.val ≤ 60) : ∀ (left : Nat) (pos : Usize) (seen : Nat), length.val - pos.val ≤ left →
      pos.val ≤ length.val → (frameIpv4Options pos.val ((hb header length.val).drop pos.val)).error = none →
      walkOk true false seen (frameIpv4Options pos.val ((hb header length.val).drop pos.val)).items = true →
      Finds header source now (frameIpv4Options pos.val ((hb header length.val).drop pos.val)).items
        (options4.header_of_loop source now header length pos) := by
  intro left
  induction left with
  | zero =>
    intro pos seen less le _ _
    rw [options4.header_of_loop, ite_eq_right (by scalar_tac), hb_drop_nil header _ _ short (by omega)]
    exact .inl ⟨rfl, by simp [frameIpv4Options]⟩
  | succ left ih =>
    intro pos seen less le framed walk
    rw [options4.header_of_loop]
    by_cases more : pos < length
    swap
    · rw [ite_eq_right more, hb_drop_nil header _ _ short (by scalar_tac)]
      exact .inl ⟨rfl, by simp [frameIpv4Options]⟩
    have more' : pos.val < length.val := more
    rw [ite_eq_left more]
    obtain ⟨x, ran, is⟩ := read_oct header (i := pos) (by omega)
    rw [ran, bind_ok]
    have head := hb_drop header length.val pos.val short more'
    have value := hb_get header length.val pos.val short more'
    generalize (hb header length.val)[pos.val]'(by rw [hb_length header _ short]; exact more') = t at head value
    rw [head] at framed walk ⊢
    have lit (y : U8) : x = y ↔ t.toNat = y.val := by
      rw [value, ← is]; exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
    by_cases t0 : t.toNat = 0
    · rw [(lit 0#u8).mpr t0, frame0 _ _ _ t0]
      exact .inl ⟨rfl, by simp⟩
    rw [ite_eq_left (bne_iff_ne.mpr fun h => t0 ((lit 0#u8).mp h))]
    by_cases t1 : t.toNat = 1
    · rw [ite_eq_left ((lit 1#u8).mpr t1)]
      obtain ⟨next, ran, at_⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have at_ : next.val = pos.val + 1 := at_
      rw [ran, bind_ok]
      rw [frame1 _ _ _ t1] at framed walk ⊢
      simp only [walkOk] at walk
      split_ifs at walk
      rw [← at_] at framed walk ⊢
      exact (ih next _ (by omega) (by omega) framed walk).behind (by simp)
    rw [ite_eq_right (fun h => t1 ((lit 1#u8).mp h))]
    obtain ⟨inside, u, tail, size, whole⟩ := decomp header length.val pos.val short t t0 t1 framed
    rw [tail, frame_tlv _ _ _ _ t0 t1 whole] at framed walk ⊢
    have fit : pos.val + u.toNat ≤ length.val := by
      rw [List.length_drop, hb_length header _ short] at whole; omega
    simp only [List.drop_drop, show pos.val + 2 + (u.toNat - 2) = pos.val + u.toNat by omega] at framed walk ⊢
    simp only [walkOk] at walk
    split_ifs at walk with _ good
    obtain ⟨i3, ran3, at3⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have at3 : i3.val = pos.val + 1 := at3
    obtain ⟨y, ranY, isY⟩ := read_oct header (i := i3) (by omega)
    have cast : (UScalar.cast .Usize y).val = u.toNat := by rw [size, ← at3, ← isY]; simp
    obtain ⟨next, ranN, atN⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := UScalar.cast .Usize y) (by scalar_tac))
    rw [cast] at atN
    simp only [ran3, ranY, ranN, bind_ok, lift]
    rw [← atN] at framed walk ⊢
    have later := ih next _ (by omega) (by omega) framed walk
    have is68 : options4.TIMESTAMP.val = 68 := by simp [options4.TIMESTAMP]
    by_cases kind : t.toNat = 68
    swap
    · rw [ite_eq_right (fun h => kind (((lit _).mp h).trans is68))]
      exact later.behind fun len data is => absurd (RawOption.tlv.inj is).1 kind
    rw [ite_eq_left ((lit _).mpr (kind.trans is68.symm))]
    have four : 4 ≤ u.toNat := timestamp_size (by simpa [kind] using good)
    obtain ⟨i2, ran2, at2⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have at2 : i2.val = pos.val + 2 := at2
    obtain ⟨z, ranZ, isZ⟩ := read_oct header (i := i2) (by omega)
    have pointer : byteAt (((hb header length.val).drop (pos.val + 2)).take (u.toNat - 2)) 0 = z.val := by
      rw [byteAt_hb header _ _ _ _ short (by omega) (by omega), isZ, at2]
    rw [ran2, bind_ok, ranZ, bind_ok]
    split
    · rename_i five
      exact .inr ⟨[], _, pos, u.toNat, _, by rw [kind]; rfl, by rw [pointer, five]; rfl, rfl⟩
    · rename_i other
      refine later.behind fun len data is five => other (UScalar.eq_of_val_eq ?_)
      rw [← (RawOption.tlv.inj is).2.2, pointer] at five
      exact five

/-- What stands in the header for the options `area`: twenty zeros, the options, and zeros again. -/
def laid (area : List U8) : List U8 := List.replicate 20 0#u8 ++ (area ++ List.replicate (40 - area.length) 0#u8)

private theorem hb_laid {header : Std.Array U8 60#usize} {area : List U8} {length : Nat} (is : header.val = laid area)
    (stop : length = 20 + area.length) : (hb header length).drop 20 = wire area := by
  show ((wire header.val).take length).drop 20 = _
  rw [← wire_take, ← wire_drop, is, stop, List.drop_take]
  simp [laid]

/-- The step on a Timestamp option of the area, at `pos`. -/
private theorem stamp_area {header : Std.Array U8 60#usize} {area : List U8} (source : Std.Array U8 4#usize) (now : U64)
    (is : header.val = laid area) (short : area.length ≤ 40) (ok : AreaOk (wire area)) {pos : Usize}
    {before after : List (Nat × RawOption)} {len : Nat} {data : Bytes}
    (items : (frameIpv4Options 20 (wire area)).items = before ++ (pos.val, .tlv 68 len data) :: after)
    (first : byteAt data 0 = 5) :
    options4.stamp header pos source now ⦃ r =>
      (r.1 = true ∧ ∃ sent : List U8, sent.length = area.length ∧ r.2.val = laid sent ∧
        Originated (core.num.U32.from_be_bytes source).bv (wire area) (wire sent)) ∨
      (r.1 = false ∧ NoRoom (wire area)) ⦄ := by
  obtain ⟨front, t, l, back, shape, place, isT, isL, size, other⟩ := frame_split before 20 _ items
  have good : optErr true pos.val (.tlv 68 len data) = false := by
    have := ok.option (pos.val, .tlv 68 len data) (by simp [items])
    simpa [optErr, SecBadOpt] using this
  have four := timestamp_size good
  obtain ⟨p, f, data, rfl⟩ : ∃ p f rest, data = p :: f :: rest := by
    match data, size with
    | p :: f :: rest, _ => exact ⟨p, f, rest, rfl⟩
    | [_], size | [], size => simp at size; omega
  simp only [wire_eq, List.cons_append, List.map_eq_append_iff, List.map_eq_cons_iff] at shape
  obtain ⟨front, _, rfl, rfl, t, _, rfl, rfl, l, _, rfl, rfl, p, _, rfl, rfl, f, _, rfl, rfl, data, back, rfl, rfl, rfl⟩ :=
    shape
  obtain rfl : t = 68#u8 := UScalar.eq_of_val_eq isT
  obtain rfl : p = 5#u8 := UScalar.eq_of_val_eq first
  have kind : f.val % 16 = 0 ∨ f.val % 16 = 1 ∨ f.val % 16 = 3 := by
    by_contra bad
    have good : optErr true pos.val (.tlv 68 len (wire (5#u8 :: f :: data))) = false := good
    simp only [optErr, ipv4OptionErrors, show ¬ len < 4 by omega,
      show byteAt (wire (5#u8 :: f :: data)) 1 = f.val from rfl, bad] at good
    simp at good
  have isL : l.val = len := isL
  simp only [List.length_append, List.length_cons, List.length_map] at short size place
  have shape : header.val = stampAt (List.replicate 20 0#u8 ++ front) l 5#u8 f data
      (back ++ List.replicate (40 - (front ++ 68#u8 :: l :: 5#u8 :: f :: (data ++ back)).length) 0#u8) := by
    simp [is, laid, stampAt]
  apply WP.spec_mono (stamp_spec source now shape (by simp; omega) (by omega) (by omega) kind)
  rintro ⟨done, header1⟩ (⟨rfl, pointer, flags, after, ts, long, shape, flag, late, step⟩ | ⟨rfl, none⟩)
  · refine .inl ⟨rfl, front ++ 68#u8 :: l :: pointer :: flags :: (after ++ back), by simp [long], ?_, ?_⟩
    · simp [shape, laid, stampAt, long]
    · have step : Stamped (core.num.U32.from_be_bytes source).bv (wire (5#u8 :: f :: data))
          (wire (pointer :: flags :: after)) := ⟨by simp [long], flag, ts, late, step⟩
      refine .stamped items first step ?_
      have := other (wire (pointer :: flags :: after)) (by simp [long])
      simpa [← wire_eq] using this
  · exact .inr ⟨rfl, _, _, _, items ▸ List.mem_append_right _ List.mem_cons_self, first, none⟩

/-- The options are laid into the empty header. -/
private theorem lay {options empty : Slice U8} {start stop : Usize} (none : empty.val = List.replicate 60 0#u8)
    (short : options.val.length ≤ 40) (at_ : start.val = 20) (end_ : stop.val = 20 + options.val.length) : ∃ area back,
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) empty { start, «end» := stop } =
        ok (some area, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 area options = ok options ∧
      (back (some options)).val = laid options.val := by
  have split60 : empty.val = List.replicate 20 0#u8 ++ List.replicate 40 0#u8 := none
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [ite_eq_left (by simp [Slice.length, none]; scalar_tac)]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [core.slice.Slice.copy_from_slice, ite_eq_left]
    refine UScalar.eq_of_val_eq ?_
    simp [List.slice, none, at_, end_]; omega
  · dsimp only
    split
    · simp only [Slice.from_val, split60]
      rw [show start.val = (List.replicate 20 0#u8).length by simp [at_],
        Ipv4Encode.setSlice_right _ _ _ (by simpa using short), List.drop_replicate]
      rfl
    · rename_i no
      exact absurd (by simp; omega) no

private theorem zeros (l : Bytes) : (∀ k, k < l.length → byteAt l k = 0) ↔ ∀ o ∈ l, o = 0 := by
  rw [List.forall_mem_iff_forall_getElem]
  refine forall₂_congr fun k lt => ?_
  simp [byteAt, List.getElem?_eq_getElem lt, ← UInt8.toNat_inj]

theorem header_of_spec (options : Slice U8) (source : Std.Array U8 4#usize) (now : U64)
    (fits : 20 + options.val.length ≤ Usize.max) :
    options4.header_of options source now ⦃ r => match r with
      | .Ok held => options.val.length ≤ 40 ∧ AreaOk (wire options.val) ∧ ∃ sent : List U8,
          sent.length = options.val.length ∧ held.val = laid sent ∧
          Originated (core.num.U32.from_be_bytes source).bv (wire options.val) (wire sent)
      | .Err .TooLong => 40 < options.val.length
      | .Err .Invalid => options.val.length ≤ 40 ∧ ¬ AreaOk (wire options.val)
      | .Err .NoRoomForTime => options.val.length ≤ 40 ∧ AreaOk (wire options.val) ∧ NoRoom (wire options.val) ⦄ := by
  unfold options4.header_of
  have twenty : v4.HEADER.val = 20 := by simp [v4.HEADER, fictionet_proto_ip.ipv4.HEADER_MIN]
  obtain ⟨length, ran, stop⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := Slice.len options)
    (by rw [twenty]; simpa using fits))
  have stop : length.val = 20 + options.val.length := by simpa [twenty] using stop
  dsimp only
  rw [ran, bind_ok]
  step as ⟨empty, whole, zero, is_whole⟩
  by_cases short : options.val.length ≤ 40
  swap
  · rw [show core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) empty
      { start := v4.HEADER, «end» := length } = ok (none, _) from ite_eq_right (by
        simp [Slice.length, zero, Array.repeat]; scalar_tac)]
    simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
    omega
  obtain ⟨area, back, got, copied, is⟩ := lay (zero.trans rfl) short twenty stop
  simp only [got, bind_ok, uncurry_apply_pair, copied]
  replace is : (whole (back (some options))).val = laid options.val := by
    rw [is_whole, Array.from_slice_val _ _ (by simp [is, laid]; omega), is]
  generalize whole (back (some options)) = header at is ⊢
  have view := hb_laid is stop
  obtain ⟨r, ran, either, framed⟩ := ok_of_spec (Ipv4Encode.opts_spec options)
  rw [ran, bind_ok]
  obtain ⟨r1, ran1, either1, walk⟩ : ∃ r1, fictionet_proto_ip.ip.check_v4_option_contents header length .Send = ok r1 ∧
      (r1 = .Ok () ∨ r1 = .Err .Option) ∧ ((frameIpv4Options 20 (wire options.val)).error = none →
        (r1 = .Ok () ↔ walkOk true false 0 (frameIpv4Options 20 (wire options.val)).items = true)) := by
    by_cases clean : (frameIpv4Options 20 (wire options.val)).error = none
    · obtain ⟨r1, ran, either, walk⟩ := ok_of_spec (Ipv4Options.loop_spec header length .Send (by omega) _ 20#usize 0#u8
        le_rfl (by simp; omega) (view.symm ▸ clean))
      exact ⟨r1, ran, either, fun _ => view ▸ walk⟩
    · obtain ⟨r1, ran, either⟩ := ok_of_spec (contents_total header length .Send (by omega))
      exact ⟨r1, ran, either, fun is => absurd is clean⟩
  rcases either with rfl | rfl
  · obtain ⟨clean, padding⟩ := framed.mp rfl
    simp only [ran1, bind_ok]
    rcases either1 with rfl | rfl
    · have ok : AreaOk (wire options.val) := ⟨clean, (zeros _).mp padding, (walk clean).mp rfl⟩
      have found := loop_spec header source now length (by omega) _ v4.HEADER 0 le_rfl (by omega)
        (by rw [twenty, view]; exact ok.framed) (by rw [twenty, view]; exact ok.walk)
      rw [twenty, view] at found
      rcases found with ⟨same, none⟩ | ⟨before, after, pos, len, data, items, first, step⟩
      · rw [same, WP.spec_ok]
        exact ⟨short, ok, _, rfl, is, .same none⟩
      · rw [step]
        apply WP.spec_bind (stamp_area source now is short ok items first)
        rintro ⟨done, sent⟩ (⟨rfl, sent⟩ | ⟨rfl, none⟩)
        · simp only [uncurry_apply_pair, ↓reduceIte, WP.spec_ok]
          exact ⟨short, ok, sent⟩
        · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨short, ok, none⟩
    · simp only [WP.spec_ok]
      exact ⟨short, fun ok => by simpa using (walk clean).mpr ok.walk⟩
  · simp only [WP.spec_ok]
    exact ⟨short, fun ok => by simpa using framed.mpr ⟨ok.framed, (zeros _).mpr ok.padding⟩⟩

end IpEffect
