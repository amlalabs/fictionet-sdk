import Dns.Facts.NameWalk

set_option autoImplicit false

namespace Dns.NameText

/-- Every closed label so far has its separator. -/
private def before (ls : List (List Octet)) : Bytes :=
  ls.flatMap (fun l => l.flatMap Octet.text ++ [46])

private theorem append_label (ls : List (List Octet)) (l : List Octet) :
    (Spelling.mk (ls ++ [l]) false).text = before ls ++ l.flatMap Octet.text := by
  induction ls with
  | nil => simp [Spelling.text, before]
  | cons x xs ih =>
    simp [Spelling.text, before] at ih ⊢
    cases xs <;> simp_all

private theorem trailing (ls : List (List Octet)) (ne : ls ≠ []) :
    (Spelling.mk ls true).text = before ls := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [Spelling.text, before]
    | cons y ys =>
      specialize ih (by simp)
      simp [Spelling.text, before] at ih ⊢
      exact ih

private def good (ls : List (List Octet)) : Bool :=
  ls.all (fun l => !l.isEmpty && l.all Octet.allowed)

private theorem reconstruct {done : Name} {l : Label} {t : Bytes} {n : Name}
    (w : Walk done l t n) (ds : List (List Octet)) (xs : List Octet)
    (hd : ds.map (List.map Octet.value) = done) (hl : xs.map Octet.value = l)
    (gd : good ds = true) (gl : xs.all Octet.allowed = true) :
    Spells (before ds ++ xs.flatMap Octet.text ++ t) n := by
  induction w generalizing ds xs with
  | root =>
    simp only [List.map_eq_nil_iff] at hd hl
    subst ds xs
    exact ⟨⟨[], true⟩, rfl, rfl, rfl⟩
  | closed ne =>
    have dn : ds ≠ [] := by rintro rfl; exact ne hd.symm
    simp only [List.map_eq_nil_iff] at hl
    subst xs
    exact ⟨⟨ds, true⟩, by simpa [Spelling.allowed, good] using gd, by simp [trailing ds dn], hd⟩
  | last ne =>
    have xn : xs ≠ [] := by rintro rfl; exact ne hl.symm
    refine ⟨⟨ds ++ [xs], false⟩, ?_, by simp [append_label], by simp [Spelling.name, hd, hl]⟩
    simpa [Spelling.allowed, good, List.all_append, -List.all_eq_true, xn, gl] using gd
  | dot ne _ ih =>
    have xn : xs ≠ [] := by rintro rfl; exact ne hl.symm
    have gd' : good (ds ++ [xs]) = true := by
      simp [good, List.all_append, -List.all_eq_true, xn, gl] at gd ⊢
      exact gd
    simpa [before] using ih (ds ++ [xs]) [] (by simp [hd, hl]) rfl gd' rfl
  | step o ok _ ih =>
    simpa using ih ds (xs ++ [o]) hd (by simp [hl]) gd (by simp [List.all_append, gl, ok, -List.all_eq_true])

theorem Walk.spells {t : Bytes} {n : Name} (w : Walk [] [] t n) : Spells t n :=
  reconstruct w [] [] rfl rfl rfl rfl

end Dns.NameText
