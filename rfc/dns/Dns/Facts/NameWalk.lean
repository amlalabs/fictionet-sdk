import Dns.Spec.NameText

set_option autoImplicit false

namespace Dns.NameText

/-- A spelling continued from the labels already closed and the octets
already written in the open label. Only the unread text remains. -/
inductive Walk : Name → Label → Bytes → Name → Prop where
  | root : Walk [] [] [46] []
  | closed {done : Name} (ne : done ≠ []) : Walk done [] [] done
  | last {done : Name} {l : Label} (ne : l ≠ []) : Walk done l [] (done ++ [l])
  | dot {done : Name} {l : Label} {t : Bytes} {n : Name} (ne : l ≠ [])
      (next : Walk (done ++ [l]) [] t n) : Walk done l (46 :: t) n
  | step {done : Name} {l : Label} {t : Bytes} {n : Name} (o : Octet)
      (ok : o.allowed = true) (next : Walk done (l ++ [o.value]) t n) :
      Walk done l (o.text ++ t) n

private theorem label_walk {done : Name} {l : Label} {t : Bytes} {n : Name}
    (xs : List Octet) (ok : xs.all Octet.allowed = true)
    (next : Walk done (l ++ xs.map Octet.value) t n) :
    Walk done l (xs.flatMap Octet.text ++ t) n := by
  induction xs generalizing l with
  | nil => simpa using next
  | cons o os ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [List.flatMap_cons, List.append_assoc]
    exact .step o ok.1 (ih ok.2 (by simpa using next))

private theorem labels_walk (ls : List (List Octet)) (dot : Bool) (done : Name)
    (ne : ls ≠ []) (ok : (Spelling.mk ls dot).allowed = true) :
    Walk done [] (Spelling.mk ls dot).text (done ++ ls.map (List.map Octet.value)) := by
  induction ls generalizing done with
  | nil => contradiction
  | cons l ls ih =>
    simp [Spelling.allowed, List.all_cons] at ok
    have nonempty : l.map Octet.value ≠ [] := by simpa using ok.1.1
    cases ls with
    | nil =>
      simp only [Spelling.text, List.map_cons, List.map_nil, List.intercalate_singleton]
      apply label_walk l (List.all_eq_true.mpr ok.1.2)
      rw [List.nil_append]
      cases dot
      · exact .last nonempty
      · exact .dot nonempty (.closed (by simp))
    | cons a as =>
      simp only [Spelling.text, List.map_cons, List.intercalate_cons_cons, List.append_assoc,
        List.cons_append, List.nil_append]
      apply label_walk l (List.all_eq_true.mpr ok.1.2)
      rw [List.nil_append]
      apply Walk.dot nonempty
      simpa only [Spelling.text, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append] using ih (done ++ [l.map Octet.value]) (by simp)
          (by simpa [Spelling.allowed] using ok.2)

theorem Spells.walk {t : Bytes} {n : Name} (spells : Spells t n) : Walk [] [] t n := by
  obtain ⟨⟨ls, dot⟩, ok, rfl, rfl⟩ := spells
  cases ls with
  | nil =>
    simp [Spelling.allowed] at ok
    subst dot
    exact .root
  | cons l ls => exact labels_walk (l :: ls) dot [] (by simp) ok

end Dns.NameText
