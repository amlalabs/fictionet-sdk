import Http1Engine.Effect.Core.Queue

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok uadd_ok)

set_option autoImplicit false

namespace Http1EnginePortRoom

theorem checked_sum {a b n : Usize} (read : Usize.checked_add a b = some n) :
    n.val = a.val + b.val := by
  have spec := Usize.checked_add_bv_spec a b
  rw [read] at spec
  exact spec.2.1

/-- A checked addition of a positive suffix rules out saturation in its prefix. -/
theorem checked_after_saturating {a b c d next : Usize}
    (positive : 0 < d.val)
    (read : Usize.checked_add
      (core.num.Usize.saturating_add (core.num.Usize.saturating_add a b) c) d = some next) :
    next.val = a.val + b.val + c.val + d.val := by
  have count := checked_sum read
  rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq] at count
  have bound : next.val ≤ UScalar.max .Usize := by scalar_tac
  omega

/-- The two spans read for one field. -/
structure FieldRead {H : Type} (api : fields.Head H) (head : H) (octets : Slice U8)
    (i : Usize) where
  field : fictionet_proto_http1.http1.decoder.Field
  nameView : Slice U8
  valueView : Slice U8
  found : api.field head i = ok (some field)
  nameRead : fields.part octets field.name.start field.name.end = ok nameView
  valueRead : fields.part octets field.value.start field.value.end = ok valueView

/-- The count for a field includes colon, space and CRLF. -/
structure FieldWidth {H : Type} (api : fields.Head H) (head : H) (octets : Slice U8)
    (i : Usize) (width : Option Nat) extends FieldRead api head octets i where
  size : width = some (nameView.length + 2 + valueView.length + 2)

/-- The field reads and their total, including the final empty line. -/
structure FieldsRoomCount {H : Type} (api : fields.Head H) (head : H) (out : Usize) where
  octets : Slice U8
  count : Usize
  lengths : List Nat
  octetsRead : api.octets head = ok octets
  countRead : api.fields head = ok count
  lengthCount : lengths.length = count.val
  fields : ∀ i : Usize, i.val < count.val →
    Nonempty (FieldWidth api head octets i lengths[i.val]?)
  total : out.val = lengths.sum + 2

private structure RoomAdvance {H : Type} (api : fields.Head H) (head : H)
    (count : Usize) (octets : Slice U8) (i start out : Usize) where
  line : FieldRead api head octets i
  next : Usize
  at_ : Usize
  sum : Usize.checked_add
    (core.num.Usize.saturating_add
      (core.num.Usize.saturating_add start (Slice.len line.nameView)) (Slice.len line.valueView))
    4#usize = some next
  inc : i + 1#usize = ok at_
  run : rules.fields_room_loop api head count octets (some next) at_ = ok (some out)

/-- The preflight adds the serialized length of each remaining field line. -/
private theorem fields_room_suffix {H : Type} (api : fields.Head H) (head : H)
    (count : Usize) (octets : Slice U8) {i start out : Usize} (within : i.val ≤ count.val)
    (read : rules.fields_room_loop api head count octets (some start) i = ok (some out)) :
    ∃ (lengths : List Nat), lengths.length = count.val - i.val ∧
      (∀ j < lengths.length, ∃ at_ : Usize, at_.val = i.val + j ∧
        Nonempty (FieldWidth api head octets at_ lengths[j]?)) ∧
      out.val = start.val + lengths.sum := by
  by_cases inside : i < count
  · have insideNat : i.val < count.val := inside
    obtain ⟨advance⟩ : Nonempty (RoomAdvance api head count octets i start out) := by
      rw [rules.fields_room_loop.eq_1] at read
      simp only [core.option.Option.is_some, inside, ↓reduceIte] at read
      have noCount (at_ : Usize) :
          rules.fields_room_loop api head count octets none at_ = ok none := by
        rw [rules.fields_room_loop.eq_1]
        rfl
      obtain ⟨foundField, found, read⟩ := bind_eq_ok.mp read
      cases foundField with
      | none =>
        obtain ⟨at_, _, run⟩ := bind_eq_ok.mp (by simpa only [bind_ok] using read)
        rw [noCount] at run
        simp at run
      | some field =>
        obtain ⟨sum, counted, read⟩ := bind_eq_ok.mp read
        obtain ⟨nameView, nameRead, counted⟩ := bind_eq_ok.mp counted
        obtain ⟨valueView, valueRead, counted⟩ := bind_eq_ok.mp counted
        have sumEq := ok_eq_ok.mp (by simpa only [lift, bind_ok] using counted)
        change Usize.checked_add
          (core.num.Usize.saturating_add
            (core.num.Usize.saturating_add start (Slice.len nameView)) (Slice.len valueView))
          4#usize = sum at sumEq
        subst sum
        obtain ⟨at_, inc, run⟩ := bind_eq_ok.mp read
        cases added : Usize.checked_add
            (core.num.Usize.saturating_add
              (core.num.Usize.saturating_add start (Slice.len nameView)) (Slice.len valueView))
            4#usize with
        | none =>
          rw [added, noCount] at run
          simp at run
        | some next =>
          exact ⟨{
            line := { field, nameView, valueView, found, nameRead, valueRead }
            next := next
            at_ := at_
            sum := added
            inc := inc
            run := by simpa only [added] using run }⟩
    have advanced : advance.at_.val = i.val + 1 := uadd_ok advance.inc
    obtain ⟨lengths, len, lines, total⟩ :=
      fields_room_suffix api head count octets (i := advance.at_) (by omega) advance.run
    let first := advance.line.nameView.length + 2 + advance.line.valueView.length + 2
    refine ⟨first :: lengths, by simp [len]; omega, ?_, ?_⟩
    · intro j jIn
      cases j with
      | zero => exact ⟨i, by simp, ⟨{ toFieldRead := advance.line, size := rfl }⟩⟩
      | succ j =>
        obtain ⟨at_, place, ⟨line⟩⟩ := lines j (by simpa using jIn)
        exact ⟨at_, by omega, ⟨{ toFieldRead := line.toFieldRead, size := line.size }⟩⟩
    · have step := checked_after_saturating (by decide : 0 < (4#usize).val) advance.sum
      simp only [Slice.len_val] at step
      simp [first, total, step, Nat.add_assoc]; omega
  · have past : ¬ i.val < count.val := inside
    rw [rules.fields_room_loop.eq_1] at read
    simp [core.option.Option.is_some, inside] at read
    subst out
    exact ⟨[], by simp; omega, by simp, by simp⟩
termination_by count.val - i.val
decreasing_by omega

/-- A successful count includes each serialized field and the final empty line. -/
theorem fields_room_length {H : Type} (api : fields.Head H) (head : H) {lines out : Usize}
    (read : rules.fields_room api head lines = ok (some out)) :
    Nonempty (FieldsRoomCount api head out) := by
  unfold rules.fields_room at read
  obtain ⟨count, counted, read⟩ := bind_eq_ok.mp read
  split at read
  · simp at read
  · obtain ⟨octets, octetsRead, read⟩ := bind_eq_ok.mp read
    simp only [lift, bind_ok] at read
    change rules.fields_room_loop api head count octets (some 2#usize) 0#usize = ok (some out) at read
    obtain ⟨lengths, len, counts, total⟩ :=
      fields_room_suffix api head count octets (by scalar_tac) read
    have lengthCount : lengths.length = count.val := by simpa using len
    refine ⟨{
      octets := octets
      count := count
      lengths := lengths
      octetsRead := octetsRead
      countRead := counted
      lengthCount := lengthCount
      fields := ?_
      total := by simpa [Nat.add_comm] using total }⟩
    intro i inside
    obtain ⟨at_, place, line⟩ := counts i.val (lengthCount ▸ inside)
    have same : at_ = i := UScalar.eq_of_val_eq (by simpa using place)
    exact same ▸ line

end Http1EnginePortRoom
