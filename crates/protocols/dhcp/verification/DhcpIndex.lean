import DhcpDecode

/-! # The option index, and values read through it

`crates/protocols/dhcp/src/dhcp.rs` indexes a payload's options in one pass
(`Index::build`) and reads a value through the index (`locate`): in place
when one instance holds it, gathered by `option` when several do (RFC 3396
§7). This file proves both against the spec:

* `build_spec`: after `build`, each code's entry counts its instances in
  the order of interpretation (`instsR`, RFC 2131 §4.1, RFC 3396 §5) up to
  two, and points at the first one's value;
* `locate_spec`: `locate` through such an index gives the spec's joined
  value (`collect`), exactly as `option_spec` does for `option`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dhcp CodecInputProofs DhcpArea DhcpSpecFacts DhcpRead
  DhcpValues DhcpDecode

namespace DhcpIndex

/-! ## Lists and arrays -/

theorem get_set_self {α : Type} [Inhabited α] (l : List α) (i : Nat) (x : α)
    (h : i < l.length) : (l.set i x)[i]! = x := by
  simp [h]

theorem get_set_other {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α)
    (h : i ≠ j) : (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]

theorem index_get {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize)
    (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec v i (by simpa using h))
  rw [hx, hxv, getElem!_pos v.val i.val h]

theorem update_set {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : i.val < v.val.length) : ∃ w : Array α n, v.update i x = ok w ∧ w.val = v.val.set i.val x := by
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Array.update_spec v i x (by simpa using h))
  exact ⟨w, hw, by rw [hwv]; simp⟩

theorem len256 {α : Type} (a : Array α 256#usize) : a.val.length = 256 := by
  simp [a.property]

theorem u8_val_inj (a b : U8) (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

/-! ## What an index says -/

/-- The instances of `code` in `insts`, in order. -/
def ofCode (insts : List (UInt8 × Dhcp.Bytes)) (code : U8) : List (UInt8 × Dhcp.Bytes) :=
  insts.filter fun p => p.1 == ofW code

/-- The entry of `code`: its instances in `insts` counted up to two, and,
when there is one, the first one's value as the octets of `l` its entry
points at. -/
structure Entry (idx : dhcp.Index) (l : List U8) (insts : List (UInt8 × Dhcp.Bytes))
    (code : U8) : Prop where
  count : (idx.count.val[code.val]!).val = min (ofCode insts code).length 2
  first : ∀ x rest, ofCode insts code = x :: rest →
    (idx.at.val[code.val]!).val + (idx.len.val[code.val]!).val ≤ l.length ∧
    x.2 = area l (idx.at.val[code.val]!).val
      ((idx.at.val[code.val]!).val + (idx.len.val[code.val]!).val)

/-- `idx` indexes the instances `insts`, whose values are octets of `l`. -/
def Indexes (idx : dhcp.Index) (l : List U8) (insts : List (UInt8 × Dhcp.Bytes)) : Prop :=
  ∀ code : U8, Entry idx l insts code

theorem ofCode_append_same (insts : List (UInt8 × Dhcp.Bytes)) (code : U8) (v : Dhcp.Bytes) :
    ofCode (insts ++ [(ofW code, v)]) code = ofCode insts code ++ [(ofW code, v)] := by
  simp [ofCode, List.filter_append]

theorem ofCode_append_other (insts : List (UInt8 × Dhcp.Bytes)) (code other : U8)
    (v : Dhcp.Bytes) (h : other ≠ code) :
    ofCode (insts ++ [(ofW code, v)]) other = ofCode insts other := by
  have hw : ¬ ofW code = ofW other := fun e => h ((ofW_inj _ _).mp e).symm
  simp [ofCode, List.filter_append, hw]

theorem empty_indexes (idx : dhcp.Index) (l : List U8)
    (h : idx.count.val = List.replicate 256 0#u8) : Indexes idx l [] := by
  intro code
  refine ⟨?_, fun x rest hx => by simp [ofCode] at hx⟩
  rw [h, List.getElem!_replicate _ (u8_lt code)]
  simp [ofCode]

/-! ## One instance -/

/-- `note` adds one instance, the `n` octets of `l` from `pos`, to its
code's entry. -/
theorem note_spec (idx : dhcp.Index) (l : List U8) (insts : List (UInt8 × Dhcp.Bytes))
    (h : Indexes idx l insts) (code : U8) (pos n : Usize)
    (hpos : pos.val + n.val ≤ l.length) (hl : l.length ≤ 65535) (hn : n.val < 256) :
    ∃ idx', dhcp.Index.note idx code pos n = ok idx' ∧
      Indexes idx' l (insts ++ [(ofW code, area l pos.val (pos.val + n.val))]) := by
  have hc := u8_lt code
  have hi : (UScalar.cast .Usize code : Usize).val = code.val := cast_val code
  unfold dhcp.Index.note
  simp only [lift, bind_ok]
  rw [index_get idx.count _ (by rw [hi, len256]; exact hc)]
  simp only [bind_ok, hi]
  have hcode := h code
  by_cases h0 : idx.count.val[code.val]! = 0#u8
  · simp only [h0, ↓reduceIte]
    obtain ⟨a, ha, hav⟩ := update_set idx.count (UScalar.cast .Usize code) 1#u8
      (by rw [hi, len256]; exact hc)
    have hat : (UScalar.cast .U16 pos : U16).val = pos.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hlen : (UScalar.cast .U8 n : U8).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    obtain ⟨a1, ha1, ha1v⟩ := update_set idx.at (UScalar.cast .Usize code) (UScalar.cast .U16 pos)
      (by rw [hi, len256]; exact hc)
    obtain ⟨a2, ha2, ha2v⟩ := update_set idx.len (UScalar.cast .Usize code) (UScalar.cast .U8 n)
      (by rw [hi, len256]; exact hc)
    simp only [hi] at hav ha1v ha2v
    refine ⟨{ count := a, «at» := a1, len := a2 }, by simp only [ha, ha1, ha2, bind_ok], ?_⟩
    have hnone : ofCode insts code = [] := by
      have := hcode.count
      rw [h0] at this
      cases hoc : ofCode insts code with
      | nil => rfl
      | cons x r => rw [hoc] at this; simp at this
    intro other
    by_cases ho : other = code
    · subst ho
      refine ⟨?_, fun x rest hx => ?_⟩
      · rw [ofCode_append_same, hnone]
        simp only [hav, get_set_self idx.count.val _ _ (by rw [len256]; exact hc)]
        rfl
      · rw [ofCode_append_same, hnone] at hx
        simp only [List.nil_append, List.cons.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        simp only [ha1v, ha2v, get_set_self idx.at.val _ _ (by rw [len256]; exact hc),
          get_set_self idx.len.val _ _ (by rw [len256]; exact hc), hat, hlen]
        exact ⟨hpos, trivial⟩
    · have hne : code.val ≠ other.val := fun e => ho (u8_val_inj _ _ e.symm)
      have ho' := h other
      refine ⟨?_, fun x rest hx => ?_⟩
      · rw [ofCode_append_other _ _ _ _ ho]
        simp only [hav, get_set_other _ _ _ _ hne]
        exact ho'.count
      · rw [ofCode_append_other _ _ _ _ ho] at hx
        simp only [ha1v, ha2v, get_set_other _ _ _ _ hne]
        exact ho'.first x rest hx
  · simp only [h0, ↓reduceIte]
    obtain ⟨a, ha, hav⟩ := update_set idx.count (UScalar.cast .Usize code) 2#u8
      (by rw [hi, len256]; exact hc)
    simp only [hi] at hav
    refine ⟨{ idx with count := a }, by simp only [ha, bind_ok], ?_⟩
    obtain ⟨x0, rest0, hsome⟩ : ∃ x rest, ofCode insts code = x :: rest := by
      cases hoc : ofCode insts code with
      | nil =>
        have := hcode.count
        rw [hoc] at this
        exact absurd (UScalar.eq_of_val_eq (by simpa using this)) h0
      | cons x rest => exact ⟨x, rest, rfl⟩
    intro other
    by_cases ho : other = code
    · subst ho
      refine ⟨?_, fun x rest hx => ?_⟩
      · rw [ofCode_append_same, hsome]
        simp only [hav, get_set_self idx.count.val _ _ (by rw [len256]; exact hc)]
        simp
      · rw [ofCode_append_same, hsome] at hx
        simp only [List.cons_append, List.cons.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        exact hcode.first x0 rest0 hsome
    · have hne : code.val ≠ other.val := fun e => ho (u8_val_inj _ _ e.symm)
      have ho' := h other
      refine ⟨?_, fun x rest hx => ?_⟩
      · rw [ofCode_append_other _ _ _ _ ho]
        simp only [hav, get_set_other _ _ _ _ hne]
        exact ho'.count
      · rw [ofCode_append_other _ _ _ _ ho] at hx
        exact ho'.first x rest hx


#print axioms note_spec

/-! ## One area -/

/-- The loop of `area` from `pos` adds every instance of the area from
`pos` to `stop`, in order. -/
theorem area_loop_spec (bytes : Slice U8) (stop : Usize) (hstop : stop.val ≤ bytes.val.length)
    (hl : bytes.val.length ≤ 65535) :
    ∀ (k : Nat) (pos : Usize) (idx : dhcp.Index) (insts : List (UInt8 × Dhcp.Bytes)),
      stop.val - pos.val ≤ k → pos.val ≤ stop.val → Indexes idx bytes.val insts →
      ∃ idx', dhcp.Index.area_loop idx bytes stop pos true = ok idx' ∧
        Indexes idx' bytes.val
          (insts ++ (Dhcp.scan (area bytes.val pos.val stop.val)).insts) := by
  intro k
  induction k with
  | zero =>
    intro pos idx insts hk hle h
    obtain ⟨r, hr, hv⟩ := next_spec bytes pos stop hstop
    have hnil : (Dhcp.scan (area bytes.val pos.val stop.val)).insts = [] := by
      rw [area_nil _ _ _ (by omega), scan_nil]
    rw [dhcp.Index.area_loop]
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | Stop =>
      simp only
      rw [dhcp.Index.area_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by rw [hnil, List.append_nil]; exact h⟩
    | Pad => exact absurd hv.1 (by omega)
    | Instance c v n => exact absurd hv.2.1 (by omega)
  | succ k ih =>
    intro pos idx insts hk hle h
    have hb := bytes.property
    obtain ⟨r, hr, hv⟩ := next_spec bytes pos stop hstop
    rw [dhcp.Index.area_loop]
    simp only [↓reduceIte, hr, bind_ok]
    cases r with
    | Stop =>
      simp only
      rw [dhcp.Index.area_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hv' : (Dhcp.scan (area bytes.val pos.val stop.val)).insts = [] := hv
      exact ⟨_, rfl, by rw [hv', List.append_nil]; exact h⟩
    | Pad =>
      obtain ⟨hlt, hsame⟩ := hv
      simp only
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have hp1v' : p1.val = pos.val + 1 := by scalar_tac
      simp only [hp1, bind_ok]
      rw [hsame, ← hp1v']
      exact ih p1 idx insts (by omega) (by omega) h
    | Instance c v n =>
      obtain ⟨hvv, hvn, hn, hinsts⟩ := hv
      simp only
      obtain ⟨idx1, hnote, h1⟩ := note_spec idx bytes.val insts h c v n (by omega) hl hn
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := v) (y := n) (by scalar_tac))
      have hp1v' : p1.val = v.val + n.val := by omega
      obtain ⟨idx2, hrun, h2⟩ := ih p1 idx1 _ (by omega) (by omega) h1
      refine ⟨idx2, by simpa [hnote, hp1] using hrun, ?_⟩
      rw [hinsts]
      rw [hp1v'] at h2
      simpa using h2

#print axioms area_loop_spec

theorem area_spec (bytes : Slice U8) (start stop : Usize) (hle : start.val ≤ stop.val)
    (hstop : stop.val ≤ bytes.val.length) (hl : bytes.val.length ≤ 65535)
    (idx : dhcp.Index) (insts : List (UInt8 × Dhcp.Bytes)) (h : Indexes idx bytes.val insts) :
    ∃ idx', dhcp.Index.area idx bytes start stop = ok idx' ∧
      Indexes idx' bytes.val
        (insts ++ (Dhcp.scan (area bytes.val start.val stop.val)).insts) :=
  area_loop_spec bytes stop hstop hl _ start idx insts (le_refl _) hle h

/-- `area` of an overloaded field when it is used, else nothing. -/
theorem field_spec (bytes : Slice U8) (used : Bool) (start stop : Usize)
    (hle : start.val ≤ stop.val) (hstop : stop.val ≤ bytes.val.length)
    (hl : bytes.val.length ≤ 65535)
    (idx : dhcp.Index) (insts : List (UInt8 × Dhcp.Bytes)) (h : Indexes idx bytes.val insts) :
    ∃ idx', (if used then dhcp.Index.area idx bytes start stop else ok idx) = ok idx' ∧
      Indexes idx' bytes.val (insts ++ fieldInsts used bytes.val start.val stop.val) := by
  cases used
  · exact ⟨idx, by simp, by simpa [fieldInsts] using h⟩
  · simpa [fieldInsts] using area_spec bytes start stop hle hstop hl idx insts h

/-! ## The payload -/

/-- `build` on a payload of a message's size indexes every instance in
the order of interpretation (RFC 2131 §4.1, RFC 3396 §5). -/
theorem build_spec (idx : dhcp.Index) (sl : Slice U8) (ov : dhcp.Overload)
    (hl : 240 ≤ sl.val.length) (hm : sl.val.length ≤ 65507) :
    ∃ idx', dhcp.Index.build idx sl ov = ok idx' ∧
      Indexes idx' sl.val (instsR (wire sl) (ovOf ov)) := by
  unfold dhcp.Index.build
  have hlen : (Slice.len sl).val = sl.val.length := by simp
  have hshort : ¬ Slice.len sl < dhcp.MIN_MESSAGE := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    rw [DhcpRead.min_val, hlen] at this
    omega
  have hlong : ¬ Slice.len sl > dhcp.MAX_MESSAGE := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    rw [DhcpRead.max_val, hlen] at this
    omega
  simp only [hshort, hlong, ↓reduceIte]
  have h0 : Indexes { idx with count := Array.repeat 256#usize 0#u8 } sl.val [] :=
    empty_indexes _ _ (by simp)
  obtain ⟨i1, h1, hi1⟩ := area_spec sl dhcp.MIN_MESSAGE (Slice.len sl)
    (by rw [DhcpRead.min_val, hlen]; omega) (by rw [hlen]) (by omega) _ [] h0
  rw [DhcpRead.min_val, hlen, List.nil_append] at hi1
  obtain ⟨i2, h2, hi2⟩ := field_spec sl (Dhcp.usesFile (ovOf ov)) dhcp.FILE_AT dhcp.OPTIONS_AT
    (by rw [DhcpRead.file_val, DhcpRead.options_val]; omega) (by rw [DhcpRead.options_val]; omega)
    (by omega) i1 _ hi1
  obtain ⟨i3, h3, hi3⟩ := field_spec sl (Dhcp.usesSname (ovOf ov)) dhcp.SNAME_AT dhcp.FILE_AT
    (by rw [DhcpRead.sname_val, DhcpRead.file_val]; omega) (by rw [DhcpRead.file_val]; omega)
    (by omega) i2 _ hi2
  rw [DhcpRead.file_val, DhcpRead.options_val, DhcpRead.sname_val, ← instsR_areas] at hi3
  refine ⟨i3, ?_, hi3⟩
  simp only [h1, bind_ok, file_spec, h2, sname_spec, h3]

#print axioms build_spec

/-! ## A value, located -/

/-- The joined value of a code with exactly one instance is that
instance's value. -/
theorem collect_one (insts : List (UInt8 × Dhcp.Bytes)) (code : U8) (x : UInt8 × Dhcp.Bytes)
    (h : ofCode insts code = [x]) : Dhcp.collect insts (ofW code) = some x.2 := by
  unfold Dhcp.collect
  have : insts.filter (fun p => p.1 == ofW code) = [x] := h
  rw [this]
  simp

theorem collect_none (insts : List (UInt8 × Dhcp.Bytes)) (code : U8)
    (h : ofCode insts code = []) : Dhcp.collect insts (ofW code) = none := by
  unfold Dhcp.collect
  have : insts.filter (fun p => p.1 == ofW code) = [] := h
  rw [this]

/-- `locate` through an index of the payload gives the spec's joined value
of the code over every option area (`collect`, RFC 3396 §7): absent, the
octets the index points at, or the value gathered to the front of `out`. -/
theorem locate_spec (sl : Slice U8) (ov : dhcp.Overload) (idx : dhcp.Index) (code : U8)
    (out : Slice U8) (hl : 240 ≤ sl.val.length) (hroom : sl.val.length ≤ out.val.length)
    (h : Indexes idx sl.val (instsR (wire sl) (ovOf ov))) :
    ∃ r out', dhcp.locate sl ov idx code out = ok (r, out') ∧ out'.val.length = out.val.length ∧
      match r with
      | .Absent => Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) = none
      | .At pos n => pos.val + n.val ≤ sl.val.length ∧
          Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) =
            some (area sl.val pos.val (pos.val + n.val))
      | .Held n => n.val ≤ out'.val.length ∧ Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) =
          some ((out'.val.take n.val).map ofW)
      | .NoRoom => False := by
  have hc := u8_lt code
  have hi : (UScalar.cast .Usize code : Usize).val = code.val := cast_val code
  have he := h code
  have hcount := he.count
  unfold dhcp.locate
  simp only [lift, bind_ok]
  rw [index_get idx.count _ (by rw [hi, len256]; exact hc)]
  simp only [bind_ok, hi]
  by_cases z : idx.count.val[code.val]! = 0#u8
  · simp only [z, ↓reduceIte]
    rw [z] at hcount
    refine ⟨_, _, rfl, rfl, collect_none _ _ ?_⟩
    cases hoc : ofCode (instsR (wire sl) (ovOf ov)) code with
    | nil => rfl
    | cons x r => rw [hoc] at hcount; simp at hcount
  simp only [z, ↓reduceIte]
  by_cases o : idx.count.val[code.val]! = 1#u8
  · simp only [o, ↓reduceIte]
    rw [o] at hcount
    obtain ⟨x, hx⟩ : ∃ x, ofCode (instsR (wire sl) (ovOf ov)) code = [x] := by
      cases hoc : ofCode (instsR (wire sl) (ovOf ov)) code with
      | nil => rw [hoc] at hcount; simp at hcount
      | cons x rest =>
        cases rest with
        | nil => exact ⟨x, rfl⟩
        | cons y t => rw [hoc] at hcount; simp at hcount
    obtain ⟨hfit, hval⟩ := he.first x [] hx
    rw [index_get idx.at _ (by rw [hi, len256]; exact hc),
      index_get idx.len _ (by rw [hi, len256]; exact hc)]
    simp only [bind_ok, hi]
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [U16.cast_Usize_val_eq, cast_val]
    exact ⟨hfit, by rw [collect_one _ _ x hx, hval]⟩
  simp only [o, ↓reduceIte]
  obtain ⟨v, out', hopt, hlo, hv⟩ := option_spec sl ov code out hl hroom
  rw [hopt]
  simp only [bind_ok]
  cases v with
  | Absent => exact ⟨_, _, rfl, hlo, hv⟩
  | Held n => exact ⟨_, _, rfl, hlo, hv⟩
  | NoRoom => exact absurd hv id

#print axioms locate_spec

/-- `has` reads the code's count: whether the index holds an instance. -/
theorem has_spec (idx : dhcp.Index) (code : U8) :
    dhcp.Index.has idx code = ok (idx.count.val[code.val]! != 0#u8) := by
  have hc := u8_lt code
  have hi : (UScalar.cast .Usize code : Usize).val = code.val := cast_val code
  unfold dhcp.Index.has
  simp only [lift, bind_ok]
  rw [index_get idx.count _ (by rw [hi, len256]; exact hc)]
  simp only [bind_ok, hi]

/-- Through an index of the payload, a code `has` finds no instance of has
no joined value (`collect`, RFC 3396 §7): `locate` would find it absent. -/
theorem has_false (sl : Slice U8) (ov : dhcp.Overload) (idx : dhcp.Index) (code : U8)
    (h : Indexes idx sl.val (instsR (wire sl) (ovOf ov)))
    (hz : dhcp.Index.has idx code = ok false) :
    Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) = none := by
  rw [has_spec] at hz
  have z : idx.count.val[code.val]! = 0#u8 := by
    simpa using hz
  have hcount := (h code).count
  rw [z] at hcount
  apply collect_none
  cases hoc : ofCode (instsR (wire sl) (ovOf ov)) code with
  | nil => rfl
  | cons x r => rw [hoc] at hcount; simp at hcount

#print axioms has_spec
#print axioms has_false

end DhcpIndex
