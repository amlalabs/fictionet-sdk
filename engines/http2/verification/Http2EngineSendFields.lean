import Http2EngineStarts

/-! # The field list a local HEADERS stores

`Input::SendHeaders` takes a field list as an octet slice and a slice of
lengths; the spec input is `.sendHeaders id last (fieldsOf octets lengths)`
(`Http2EngineSteps.input`, `Http2EngineClassify.decode`: a length past the
end stops there). The engine stores the list in the wire's field storage
(`WireFields::push`): each field's lengths as cut (`fields::cut`), then the
octets up to where the list ends (`fields::end`). Here: those stored lengths
and octets read back (`Http2EngineView.fieldsOf`, what `Represents.wire`
relates a queued HEADERS to) are exactly the spec's list, and the two loops
compute them.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineClassify Http2EngineStarts Http2EngineArena
open Http2Spec Http2Spec.Interface

namespace Http2EngineSendFields

def pairOf (f : fictionet_engine_http2.FieldLengths) : Nat × Nat := (f.name.val, f.value.val)

/-- Where a field list whose first field starts at `s` ends, in `len`
octets: each name and value takes what is left, at most its length. -/
def stopOf (len : Nat) : Nat → List (Nat × Nat) → Nat
  | s, [] => s
  | s, (n, v) :: rest =>
    stopOf len (s + min n (len - s) + min v (len - (s + min n (len - s)))) rest

/-- The lengths each field is stored with (`fields::cut`). -/
def cutsOf (len : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | s, (n, v) :: rest =>
    (min n (len - s), min v (len - (s + min n (len - s)))) ::
      cutsOf len (s + min n (len - s) + min v (len - (s + min n (len - s)))) rest

theorem stopOf_le (len : Nat) : ∀ (ls : List (Nat × Nat)) (s : Nat), s ≤ len →
    s ≤ stopOf len s ls ∧ stopOf len s ls ≤ len
  | [], s, h => ⟨le_rfl, h⟩
  | (n, v) :: rest, s, h => by
    have := stopOf_le len rest (s + min n (len - s) + min v (len - (s + min n (len - s))))
      (by omega)
    simp only [stopOf]; omega

theorem cutsOf_length (len : Nat) : ∀ (ls : List (Nat × Nat)) (s : Nat),
    (cutsOf len s ls).length = ls.length
  | [], _ => rfl
  | _ :: rest, _ => by simp [cutsOf, cutsOf_length len rest]

/-- The stored octets are where the list ends less where it starts. -/
theorem cutsOf_octets (len : Nat) : ∀ (ls : List (Nat × Nat)) (s : Nat), s ≤ len →
    ((cutsOf len s ls).map (fun p => p.1 + p.2)).sum = stopOf len s ls - s
  | [], _, _ => by simp [cutsOf, stopOf]
  | (n, v) :: rest, s, h => by
    have ih := cutsOf_octets len rest (s + min n (len - s) + min v (len - (s + min n (len - s))))
      (by omega)
    have := stopOf_le len rest (s + min n (len - s) + min v (len - (s + min n (len - s))))
      (by omega)
    simp only [cutsOf, stopOf, List.map_cons, List.sum_cons]
    omega

/-- The stored lengths read from the octets give the spec's field list. -/
theorem decode_cuts (o : Slice U8) : ∀ (ls : List (Nat × Nat)) (s : Nat)
    (C : List fictionet_engine_http2.FieldLengths), s ≤ o.val.length →
    C.map pairOf = cutsOf o.val.length s ls →
    Http2EngineView.fieldsOf C (o.val.drop s) = decode ((o.val.map octet).drop s) ls
  | [], s, C, _, hc => by
    simp only [cutsOf, List.map_eq_nil_iff] at hc
    subst hc; rfl
  | (n, v) :: rest, s, C, hs, hc => by
    cases C with
    | nil => simp [cutsOf] at hc
    | cons f C =>
      simp only [List.map_cons, cutsOf, List.cons.injEq, pairOf, Prod.mk.injEq] at hc
      obtain ⟨⟨hn, hv⟩, hc⟩ := hc
      have hve : s + min n (o.val.length - s) + min v (o.val.length - (s + min n (o.val.length - s)))
          ≤ o.val.length := by omega
      rw [decode_at o s (s + min n (o.val.length - s))
        (s + min n (o.val.length - s) + min v (o.val.length - (s + min n (o.val.length - s))))
        n v rest rfl rfl]
      rw [← decode_cuts o rest _ C hve hc]
      simp only [Http2EngineView.fieldsOf, fieldAt, seg, List.drop_drop, hn, hv]
      have e1 : s + min n (o.val.length - s) - s = min n (o.val.length - s) := by omega
      have e2 : s + min n (o.val.length - s) + min v (o.val.length - (s + min n (o.val.length - s)))
          - (s + min n (o.val.length - s)) =
          min v (o.val.length - (s + min n (o.val.length - s))) := by omega
      have e3 : s + (min n (o.val.length - s) + min v (o.val.length - (s + min n (o.val.length - s))))
          = s + min n (o.val.length - s) + min v (o.val.length - (s + min n (o.val.length - s))) := by
        omega
      rw [e1, e2, e3]

/-- The list the engine stores, read back, is the spec input's. -/
theorem stored_fieldsOf (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (C : List fictionet_engine_http2.FieldLengths)
    (hc : C.map pairOf = cutsOf o.val.length 0 (l.val.map pairOf)) :
    Http2EngineView.fieldsOf C (o.val.take (stopOf o.val.length 0 (l.val.map pairOf))) =
      Http2EngineClassify.fieldsOf o l := by
  have hoct : fieldOctets C = stopOf o.val.length 0 (l.val.map pairOf) := by
    have := cutsOf_octets o.val.length (l.val.map pairOf) 0 (Nat.zero_le _)
    rw [← hc, List.map_map] at this
    simpa [fieldOctets, pairOf, Function.comp_def] using this
  rw [Http2EngineWire.fieldsOf_take C o.val _ (le_of_eq hoct)]
  have := decode_cuts o (l.val.map pairOf) 0 C (Nat.zero_le _) hc
  simp only [List.drop_zero] at this
  rw [this]
  rfl

theorem fieldOctets_cuts (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (C : List fictionet_engine_http2.FieldLengths)
    (hc : C.map pairOf = cutsOf o.val.length 0 (l.val.map pairOf)) :
    fieldOctets C = stopOf o.val.length 0 (l.val.map pairOf) ∧ C.length = l.val.length := by
  refine ⟨?_, ?_⟩
  · have := cutsOf_octets o.val.length (l.val.map pairOf) 0 (Nat.zero_le _)
    rw [← hc, List.map_map] at this
    simpa [fieldOctets, pairOf, Function.comp_def] using this
  · have := congrArg List.length hc
    simpa [cutsOf_length] using this

/-! ## The two loops -/

theorem cast_usize_u32 (v : Usize) (h : v.val < 2 ^ 32) : (UScalar.cast .U32 v).val = v.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; simpa [UScalarTy.numBits] using h

/-- `fields::end`: where the list ends. -/
theorem end_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∀ (k : Nat) (start i : Usize), l.val.length - i.val = k → start.val ≤ o.val.length →
      ∃ e : Usize, fictionet_engine_http2.fields.end_loop o l start i = ok e ∧
        e.val = stopOf o.val.length start.val ((l.val.map pairOf).drop i.val) := by
  intro k
  induction k with
  | zero =>
    intro start i hk hs
    rw [fictionet_engine_http2.fields.end_loop]
    have hn : ¬ i < Slice.len l := by
      intro e; have := (UScalar.lt_equiv _ _).mp e; simp at this; omega
    refine ⟨start, by simp [hn], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ k ih =>
    intro start i hk hs
    rw [fictionet_engine_http2.fields.end_loop]
    have hlt : i.val < l.val.length := by omega
    have hc : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
    obtain ⟨f, hf, hfs, hne, hve⟩ := bounds_spec o l start i hs hlt
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; simp; omega)
    replace hi1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    obtain ⟨e, hrun, hev⟩ := ih f.value_end i1 (by omega) (by rw [hve, hne]; omega)
    refine ⟨e, by simp [hc, hf, hi1, hrun], ?_⟩
    rw [hev, hi1v]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    simp only [stopOf, List.getElem_map, pairOf, hve, hne]

theorem end_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∃ e : Usize, fictionet_engine_http2.fields.end o l = ok e ∧
      e.val = stopOf o.val.length 0 (l.val.map pairOf) := by
  obtain ⟨e, hrun, hev⟩ := end_loop_spec o l _ 0#usize 0#usize rfl (by simp)
  exact ⟨e, hrun, by simpa using hev⟩

/-- `WireFields::push`'s loop: each field's lengths, as cut, join the
field ring. -/
theorem push_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∀ (k : Nat) (w : fictionet_engine_http2.WireFields) (start i : Usize)
      (fs : List fictionet_engine_http2.FieldLengths),
      l.val.length - i.val = k → start.val ≤ o.val.length → RingHolds w.fields fs →
      fs.length + (l.val.length - i.val) ≤ w.fields.slots.val.length →
      ∃ (C : List fictionet_engine_http2.FieldLengths) (r' : Fifo fictionet_engine_http2.FieldLengths),
        fictionet_engine_http2.WireFields.push_loop w o l start i = ok { w with fields := r' } ∧
        RingHolds r' (fs ++ C) ∧ r'.slots.val.length = w.fields.slots.val.length ∧
        C.map pairOf = cutsOf o.val.length start.val ((l.val.map pairOf).drop i.val) := by
  intro k
  induction k with
  | zero =>
    intro w start i fs hk hs hr hroom
    rw [fictionet_engine_http2.WireFields.push_loop]
    have hn : ¬ i < Slice.len l := by
      intro e; have := (UScalar.lt_equiv _ _).mp e; simp at this; omega
    refine ⟨[], w.fields, by simp [hn], by simpa using hr, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ k ih =>
    intro w start i fs hk hs hr hroom
    rw [fictionet_engine_http2.WireFields.push_loop]
    have hlt : i.val < l.val.length := by omega
    have hc : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
    obtain ⟨f, hf, hfs, hne, hve⟩ := bounds_spec o l start i hs hlt
    have hn32 : l.val[i.val].name.val < 2 ^ 32 := by
      have := l.val[i.val].name.hBounds; simpa [UScalarTy.numBits] using this
    have hv32 : l.val[i.val].value.val < 2 ^ 32 := by
      have := l.val[i.val].value.hBounds; simpa [UScalarTy.numBits] using this
    obtain ⟨d1, hd1, hd1v⟩ := usize_sub f.name_end f.start (by rw [hfs, hne]; omega)
    obtain ⟨d2, hd2, hd2v⟩ := usize_sub f.value_end f.name_end (by rw [hve]; omega)
    have hd1' : d1.val = min l.val[i.val].name.val (o.val.length - start.val) := by
      rw [hd1v, hne, hfs]; omega
    have hd2' : d2.val = min l.val[i.val].value.val (o.val.length - f.name_end.val) := by
      rw [hd2v, hve]; omega
    have hc1 := cast_usize_u32 d1 (by rw [hd1']; omega)
    have hc2 := cast_usize_u32 d2 (by rw [hd2']; omega)
    let cut : fictionet_engine_http2.FieldLengths := ⟨UScalar.cast .U32 d1, UScalar.cast .U32 d2⟩
    have hcut : fictionet_engine_http2.fields.cut o l start i =
        ok { lengths := cut, «end» := f.value_end } := by
      simp [fictionet_engine_http2.fields.cut, hf, hd1, hd2, lift, cut]
    obtain ⟨r1, hr1, hr1h, hr1l, -⟩ := push_spec w.fields fs cut hr (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; simp; omega)
    replace hi1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    obtain ⟨C, r', hrun, hr', hrl, hC⟩ := ih { w with fields := r1 } f.value_end i1 (fs ++ [cut])
      (by omega) (by rw [hve]; omega) hr1h
      (by rw [List.length_append, List.length_singleton, hr1l]; omega)
    refine ⟨cut :: C, r', ?_, by simpa using hr', by rw [hrl, hr1l], ?_⟩
    · simp only [hc, ↓reduceIte, hcut, hr1, hi1, bind_ok]
      simpa using hrun
    · rw [hi1v] at hC
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp only [List.map_cons, cutsOf, List.getElem_map, pairOf, cut, hc1, hc2, hd1', hd2',
        hne]
      simp only [hC, hve, hne]
      rfl

/-- `WireFields::push` with room for the list: the field ring gains each
field's lengths as cut (`cutsOf`), and the octet ring gains the octets up
to where the list ends (`end`, which `fields::end` computes: `end_spec`).
Read back, those are the spec input's list (`stored_fieldsOf`). Both
storages keep their sizes. -/
theorem wire_fields_push_spec (w : fictionet_engine_http2.WireFields) (o : Slice U8)
    (l : Slice fictionet_engine_http2.FieldLengths) (e : Usize)
    (he : e.val = stopOf o.val.length 0 (l.val.map pairOf))
    (os : List U8) (fs : List fictionet_engine_http2.FieldLengths)
    (ho : OctetsHold w.octets os) (hf : RingHolds w.fields fs)
    (hroomF : fs.length + l.val.length ≤ w.fields.slots.val.length)
    (hroomO : os.length + e.val ≤ w.octets.bytes.val.length) :
    ∃ (C : List fictionet_engine_http2.FieldLengths) (w' : fictionet_engine_http2.WireFields),
      fictionet_engine_http2.WireFields.push w o l e = ok w' ∧
      OctetsHold w'.octets (os ++ o.val.take e.val) ∧ RingHolds w'.fields (fs ++ C) ∧
      C.map pairOf = cutsOf o.val.length 0 (l.val.map pairOf) ∧
      w'.octets.bytes.val.length = w.octets.bytes.val.length ∧
      w'.fields.slots.val.length = w.fields.slots.val.length := by
  obtain ⟨C, r', hrun, hr', hrl, hC⟩ := push_loop_spec o l _ w 0#usize 0#usize fs rfl (by simp) hf
    (by simpa using hroomF)
  have hel : e.val ≤ o.val.length := by
    rw [he]; exact (stopOf_le o.val.length _ 0 (Nat.zero_le _)).2
  obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e } o (by simpa using hel))
  dsimp only at hsv hsl
  have hsv' : s.val = o.val.take e.val := by rw [hsv]; simp [List.slice]
  obtain ⟨br, hbr, hbrh, hbrl, -⟩ := byte_push_spec w.octets os ho s
    (by rw [hsv', List.length_take]; omega)
  refine ⟨C, { octets := br, fields := r' }, ?_, by rw [← hsv']; exact hbrh, hr', by simpa using hC,
    hbrl, hrl⟩
  simp only [fictionet_engine_http2.WireFields.push, hrun, bind_ok,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hs]
  simp [hbr]


/-! ## The list's size: `fieldBytes`, as the engine counts it -/

theorem drop_congr (o : List UInt8) (a b : Nat) (h : min a o.length = min b o.length) :
    o.drop a = o.drop b := by
  by_cases hab : a = b
  · rw [hab]
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-- The size of the list `decode` reads from `o` at `s`: its octets, which
end where `stopOf` says, and 32 per field (RFC 7541 section 4.1). -/
theorem fieldBytes_decode (o : List UInt8) : ∀ (ls : List (Nat × Nat)) (s : Nat), s ≤ o.length →
    fieldBytes (decode (o.drop s) ls) + s = stopOf o.length s ls + 32 * ls.length
  | [], s, _ => by simp [decode, fieldBytes, stopOf]
  | (n, v) :: rest, s, hs => by
    have ih := fieldBytes_decode o rest
      (s + min n (o.length - s) + min v (o.length - (s + min n (o.length - s)))) (by omega)
    have hd : ((o.drop s).drop n).drop v =
        o.drop (s + min n (o.length - s) + min v (o.length - (s + min n (o.length - s)))) := by
      rw [List.drop_drop, List.drop_drop]
      exact drop_congr o _ _ (by omega)
    have hcons : ∀ (f : Field) (fs : List Field),
        fieldBytes (f :: fs) = f.name.length + f.value.length + 32 + fieldBytes fs := by
      intro f fs; simp [fieldBytes]
    simp only [decode]
    rw [hcons, hd]
    simp only [stopOf, List.length_take, List.length_drop, List.length_cons]
    omega

/-- The spec input's `fieldBytes` is where the list ends plus 32 per field:
what `send_headers` computes before anything else. -/
theorem fieldBytes_fieldsOf_input (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    fieldBytes (Http2EngineClassify.fieldsOf o l) =
      stopOf o.val.length 0 (l.val.map pairOf) + 32 * l.val.length := by
  have := fieldBytes_decode (o.val.map octet) (l.val.map pairOf) 0 (Nat.zero_le _)
  simp only [List.drop_zero, List.length_map, Nat.add_zero] at this
  rw [Http2EngineClassify.fieldsOf]
  exact this

#print axioms Http2EngineStarts.byte_push_spec
#print axioms stored_fieldsOf
#print axioms wire_fields_push_spec
#print axioms fieldBytes_fieldsOf_input

end Http2EngineSendFields
