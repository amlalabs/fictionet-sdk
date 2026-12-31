import Http1RfcContentLength

/-! # A Content-Length of one line of digits

A combined value without a comma is one line. When that line is digits, the
reader gives their number (RFC 9110 8.6). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref
open Http1Bridge.Field (seg Tail Joined)
open Http1Bridge.Head (plusOne)

set_option autoImplicit false

namespace Http1Rfc.Cl

/-- A combined value without a comma is the value of one line. -/
theorem joined_line {sec : Slice U8} {rows : Slice http1.lines.Row} {first : Nat} {v : Bytes}
    (joined : Joined sec rows first v) (plain : bComma ∉ v) :
    ∃ k row, first = k + 1 ∧ rows.val[k]? = some row ∧ row.next.val = 0 ∧
      row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ sec.val.length ∧
      seg sec.val row.value_start.val row.value_end.val = v := by
  unfold Joined at joined
  generalize whole : bComma :: v = w at joined
  cases joined with
  | last => cases whole
  | @line k row t found inside fits rest =>
    obtain ⟨_, rfl⟩ := List.cons.inj whole
    have ended : row.next.val = 0 ∧ t = [] := by
      generalize row.next.val = next at rest
      cases rest with
      | last => exact ⟨rfl, rfl⟩
      | line => simp at plain
    exact ⟨k, row, rfl, found, ended.1, inside, fits, by simp [ended.2]⟩

/-- A Content-Length of digits gives their number, if that is not over `most`. -/
theorem content_length_digits {sec : Slice U8} {rows : Slice http1.lines.Row} {first : Usize}
    {v : Bytes} (joined : Joined sec rows first.val v) (some_ : v ≠ [])
    (digits : v.all isDigit = true) (short : v.length < Usize.max) (most : U64)
    (fits : decValue v ≤ most.val) :
    ∃ n, http1.field.content_length sec rows first most = ok (.Value n) ∧ n.val = decValue v := by
  have digit := List.all_eq_true.mp digits
  obtain ⟨k, row, at_, found, rest⟩ := joined_line joined fun mem => absurd (digit _ mem) (by decide)
  obtain ⟨ended, inside, room, value⟩ := rest
  have trimmed : NoEndWs v ∧ startsWs v = false := by
    refine ⟨fun y last => digit_not_ws' _ (digit _ (List.mem_of_getLast? last)), ?_⟩
    cases v with
    | nil => rfl
    | cons x _ => exact digit_not_ws' _ (digit _ List.mem_cons_self)
  have start : Holds sec 0#usize true ⟨0#usize, 0#usize⟩ [] :=
    { count := rfl, first := fun _ eq => by (cases eq), none := fun _ => rfl }
  obtain ⟨⟨lines, members, valid, equal, whole, kept⟩, run, answer⟩ :=
    outer_spec sec rows (fun _ => v) [k] first 0#usize 0#usize true false ⟨0#usize, 0#usize⟩ true []
      (by simp [plusOne, at_])
      (fun i j eq => by
        cases i <;> simp at eq
        subst eq
        exact ⟨row, found, by simp [plusOne, ended], inside, room, value⟩)
      (fun _ _ => trimmed) start (by simp; omega)
  have read : Ojoin ([k].map fun _ => v) = some [decValue v] := by
    simp [Ojoin, O_digits v some_ digits]
  rw [read] at answer
  obtain ⟨good, one, holds, all_⟩ := answer
  simp only [List.nil_append] at good one holds all_
  obtain ⟨mean, same⟩ := holds.first _ rfl
  obtain ⟨o, number, small, _⟩ := value_spec sec kept (decValue v) most mean
  obtain ⟨n, rfl, size⟩ := small fits
  have single : lines = 1#usize := UScalar.eq_of_val_eq (by simpa using one)
  have member : members = 1#usize := UScalar.eq_of_val_eq (by simpa using holds.count)
  have busy : first ≠ 0#usize := fun zero => by simp [zero] at at_
  refine ⟨n, ?_, size⟩
  simp [http1.field.content_length, busy, run, good, single, member, same, all_ k rfl, digits, number]

end Http1Rfc.Cl
