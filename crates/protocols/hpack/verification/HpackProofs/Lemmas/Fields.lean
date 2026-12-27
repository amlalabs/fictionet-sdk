module

public import HpackProofs.Lemmas.Integer

@[expose] public section

set_option autoImplicit false

/-! # The decoded fields' arena

Pure definitions and properties of `decoder::Fields`: `fieldsOf f` reads
the fields from the rows and the octets; `Arena f done cur` says `f` holds
the fields `done` and, after them, the octets `cur` of the field being
written; `FieldsHolds f` says it holds `fieldsOf f` and possibly some
octets after them. Effect lemmas live in `HpackProofs.Effect.Fields`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/-- The fields' octets, one after another. -/
def flat (done : List Hpack.Decoded) : List UInt8 :=
  done.flatMap fun d => d.field.name ++ d.field.value

/-- The octets written to the arena so far. -/
def written (f : decoder.Fields) : List UInt8 := octs (f.octets.val.take f.used.val)

/-- The fields' sizes summed (RFC 7541 section 4.1), as `Exceeds` charges them. -/
abbrev charge (done : List Hpack.Decoded) : Nat := Hpack.tableSize (done.map (·.field))

/-- The field a row describes, read from the arena's octets. -/
def rowField (f : decoder.Fields) (r : decoder.FieldRow) : Hpack.Decoded :=
  ⟨⟨octs ((f.octets.val.drop r.start.val).take r.name.val),
    octs ((f.octets.val.drop (r.start.val + r.name.val)).take r.value.val)⟩, r.never⟩

/-- The decoded fields, read from the rows and the octets. -/
def fieldsOf (f : decoder.Fields) : List Hpack.Decoded :=
  (f.rows.val.take f.count.val).map (rowField f)

/-- Named characterization of the `i`th row of an arena. -/
structure RowAt (f : decoder.Fields) (done : List Hpack.Decoded) (i : Nat)
    (hi : i < done.length) where
  row : decoder.FieldRow
  get : f.rows.val[i]? = some row
  start_eq : row.start.val = (flat (done.take i)).length
  name_eq : row.name.val = done[i].field.name.length
  value_eq : row.value.val = done[i].field.value.length
  never_eq : row.never = done[i].neverIndexed

/-- `f` holds the fields `done`, then the octets `cur` of the field being
written. -/
structure Arena (f : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8) : Prop where
  octets : f.octets.val.length = f.budget.val
  rows : f.rows.val.length = f.budget.val / 32
  count : f.count.val = done.length
  charged : f.charged.val = charge done
  within : charge done ≤ f.budget.val
  used : f.used.val = (flat done).length + cur.length
  room : f.used.val ≤ f.budget.val
  content : written f = flat done ++ cur
  row : ∀ i (hi : i < done.length), Nonempty (RowAt f done i hi)

/-- The arena invariant: the arena holds the fields it describes, and
possibly octets of an unfinished field after them. -/
def FieldsHolds (f : decoder.Fields) : Prop := ∃ cur, Arena f (fieldsOf f) cur

theorem flat_nil : flat [] = [] := rfl

theorem flat_append (a b : List Hpack.Decoded) : flat (a ++ b) = flat a ++ flat b := by
  simp [flat]

theorem flat_singleton (d : Hpack.Decoded) : flat [d] = d.field.name ++ d.field.value := by
  simp [flat]

theorem charge_nil : charge [] = 0 := rfl

theorem charge_append (a b : List Hpack.Decoded) : charge (a ++ b) = charge a + charge b := by
  simp [charge, Hpack.tableSize]

theorem charge_singleton (d : Hpack.Decoded) : charge [d] = Hpack.entrySize d.field := by
  simp [charge, Hpack.tableSize]

/-- Each field costs its octets plus 32. -/
theorem flat_length_add (done : List Hpack.Decoded) :
    (flat done).length + 32 * done.length = charge done := by
  induction done with
  | nil => rfl
  | cons d rest ih =>
    have e1 : flat (d :: rest) = flat [d] ++ flat rest := flat_append [d] rest
    have e2 : charge (d :: rest) = charge [d] + charge rest := charge_append [d] rest
    rw [e1, e2, charge_singleton, flat_singleton]
    simp only [List.length_append, List.length_cons, Hpack.entrySize]
    omega

/-- The octets at `[s, s + n)` of a list, read through a prefix holding them. -/
theorem octs_window (l : List U8) (u s n : Nat) (h : s + n ≤ u) :
    octs ((l.drop s).take n) = ((octs (l.take u)).drop s).take n := by
  simp only [octs, List.map_take, List.map_drop]
  rw [List.drop_take, List.take_take]
  congr 1
  omega

/-- The octets of the fields before and after the `i`th. -/
theorem flat_split (done : List Hpack.Decoded) (i : Nat) (hi : i < done.length) :
    flat done = flat (done.take i) ++ (done[i].field.name ++ done[i].field.value) ++
      flat (done.drop (i + 1)) := by
  have e : done.drop i = done[i] :: done.drop (i + 1) := List.drop_eq_getElem_cons hi
  calc flat done = flat (done.take i) ++ flat (done.drop i) := by
        rw [← flat_append, List.take_append_drop]
    _ = _ := by rw [e]; simp only [flat, List.flatMap_cons, List.append_assoc]

theorem window {α : Type} (A B C : List α) : ((A ++ B ++ C).drop A.length).take B.length = B := by
  simp

theorem Arena.length_le {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : done.length ≤ f.rows.val.length := by
  rw [h.rows]
  have := flat_length_add done
  have := h.within
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  omega

/-- The arena's rows describe exactly the fields it holds. -/
theorem Arena.fieldsOf_eq {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : fieldsOf f = done := by
  have hle := h.length_le
  apply List.ext_getElem
  · simp [fieldsOf, h.count, hle]
  · intro i h1 h2
    obtain ⟨ra⟩ := h.row i h2
    have hri : i < f.rows.val.length := by omega
    have hr' : f.rows.val[i] = ra.row := by
      have hr := ra.get
      rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
    simp only [fieldsOf, List.getElem_map, List.getElem_take, hr']
    have hsplit := flat_split done i h2
    have hcont := h.content
    unfold written at hcont
    have hlen : (flat (done.take i)).length + done[i].field.name.length +
        done[i].field.value.length ≤ f.used.val := by
      rw [h.used, hsplit]; simp only [List.length_append]; omega
    have hname : flat done ++ cur = flat (done.take i) ++ done[i].field.name ++
        (done[i].field.value ++ flat (done.drop (i + 1)) ++ cur) := by
      rw [hsplit]; simp only [List.append_assoc]
    have hval : flat done ++ cur = (flat (done.take i) ++ done[i].field.name) ++
        done[i].field.value ++ (flat (done.drop (i + 1)) ++ cur) := by
      rw [hsplit]; simp only [List.append_assoc]
    unfold rowField
    have := ra.start_eq; have := ra.name_eq; have := ra.value_eq
    rw [octs_window _ f.used.val _ _ (by omega), octs_window _ f.used.val _ _ (by omega), hcont,
      ra.start_eq, ra.name_eq, ra.value_eq, ra.never_eq]
    have e1 := window (flat (done.take i)) done[i].field.name
      (done[i].field.value ++ flat (done.drop (i + 1)) ++ cur)
    have e2 := window (flat (done.take i) ++ done[i].field.name) done[i].field.value
      (flat (done.drop (i + 1)) ++ cur)
    rw [← hname] at e1
    rw [← hval, List.length_append] at e2
    rw [e1, e2]

theorem Arena.holds {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : FieldsHolds f :=
  ⟨cur, h.fieldsOf_eq ▸ h⟩

theorem FieldsHolds.arena {f : decoder.Fields} (h : FieldsHolds f) :
    ∃ cur, Arena f (fieldsOf f) cur := h

theorem written_set (l : List U8) (u : Nat) (b : U8) (h : u < l.length) :
    octs ((l.set u b).take (u + 1)) = octs (l.take u) ++ [oct b] := by
  simp only [octs]
  rw [List.take_add_one, List.getElem?_set_self h]
  simp [List.take_set_of_le (Nat.le_refl _)]

theorem written_setSlice (l s : List U8) (u : Nat) (h : u + s.length ≤ l.length) :
    octs ((l.setSlice! u s).take (u + s.length)) = octs (l.take u) ++ octs s := by
  have hm : min s.length (l.length - u) = s.length := by omega
  simp only [List.setSlice!]
  rw [hm, List.take_of_length_le (Nat.le_refl _), List.take_left' (by simp; omega)]
  simp [octs]

/-- The field whose octets `cur` the arena holds after its fields, its first
`n` octets the name. -/
def pending (cur : List UInt8) (n : Nat) (never : Bool) : Hpack.Decoded :=
  ⟨⟨cur.take n, cur.drop n⟩, never⟩

theorem entrySize_pending (cur : List UInt8) (n : Nat) (never : Bool) (h : n ≤ cur.length) :
    Hpack.entrySize (pending cur n never).field = cur.length + 32 := by
  simp only [pending, Hpack.entrySize, List.length_take, List.length_drop]
  omega

/-- An arena with its write position moved back to the end of its fields. -/
theorem Arena.reset {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (u : Usize) (hu : u.val = (flat done).length) :
    Arena { f with used := u } done [] := by
  have hc := h.content
  unfold written at hc
  exact {
    octets := h.octets
    rows := h.rows
    count := h.count
    charged := h.charged
    within := h.within
    used := by simp [hu]
    room := by show u.val ≤ f.budget.val; have := h.room; have := h.used; omega
    content := by
      show octs (f.octets.val.take u.val) = flat done ++ []
      have hul : u.val ≤ f.used.val := by have := h.used; omega
      have := congrArg (List.take u.val) hc
      simp only [octs, List.map_take, List.take_take, Nat.min_eq_left hul] at this ⊢
      rw [this, List.append_nil, hu, List.take_left' rfl]
    row := fun i hi => by
      obtain ⟨ra⟩ := h.row i hi
      exact ⟨{
        row := ra.row
        get := ra.get
        start_eq := ra.start_eq
        name_eq := ra.name_eq
        value_eq := ra.value_eq
        never_eq := ra.never_eq
      }⟩
  }

end HpackRefines
