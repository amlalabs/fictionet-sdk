import Dns.Facts.NameOctets

set_option autoImplicit false

namespace Dns.NameText

/-- Whole labels, with the final root still to come. -/
def body (done : Name) : Bytes := (done.map (fun l => l.length.toUInt8 :: l)).flatten

theorem body_append (d e : Name) : body (d ++ e) = body d ++ body e := by
  simp [body]

theorem size (n : Name) : n.wireLength = (body n).length + 1 := by
  induction n with
  | nil => rfl
  | cons l n ih =>
    change l.length + 1 + Name.wireLength n = (l.length.toUInt8 :: l ++ body n).length + 1
    rw [ih]
    simp
    omega

private theorem Walk.extends_done {d n : Name} {l : Label} {t : Bytes}
    (w : Walk d l t n) : ∃ suffix, n = d ++ suffix := by
  induction w with
  | root | closed => exact ⟨[], by simp⟩
  | last => exact ⟨[_], rfl⟩
  | @dot _ a _ _ _ _ ih =>
    obtain ⟨s, rfl⟩ := ih
    exact ⟨a :: s, by simp⟩
  | step _ _ _ ih => exact ih

theorem Walk.extends_label {d n : Name} {l : Label} {t : Bytes}
    (w : Walk d l t n) (ne : l ≠ []) : ∃ r more, n = d ++ (l ++ r) :: more := by
  induction w with
  | root | closed => contradiction
  | last => exact ⟨[], [], by simp⟩
  | dot _ next _ =>
    obtain ⟨s, rfl⟩ := next.extends_done
    exact ⟨[], s, by simp⟩
  | step o _ _ ih =>
    obtain ⟨r, more, rfl⟩ := ih (by simp)
    exact ⟨o.value :: r, more, by simp⟩

theorem Walk.room {d n : Name} {l : Label} {t : Bytes} (w : Walk d l t n)
    (valid : n.Valid) (ne : l ≠ []) :
    l.length ≤ 63 ∧ (body d).length + 1 + l.length < 255 := by
  obtain ⟨r, more, rfl⟩ := w.extends_label ne
  have label := (valid.1 (l ++ r) (by simp)).2
  have total := valid.2
  rw [size, body_append] at total
  simp [body] at label total ⊢
  omega

end Dns.NameText
