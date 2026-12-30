import Dns.Facts.NameBounds
import Dns.Facts.WalkSpells

set_option autoImplicit false

namespace Dns.NameText

variable {d n : Name} {l : Label} {t : Bytes}

theorem Walk.eof (w : Walk d l [] n) :
    (l = [] ∧ d ≠ [] ∧ n = d) ∨ (l ≠ [] ∧ n = d ++ [l]) := by
  generalize h : ([] : Bytes) = u at w
  cases w with
  | closed ne => exact .inl ⟨rfl, ne, rfl⟩
  | last ne => exact .inr ⟨ne, rfl⟩
  | step o => cases o <;> simp [Octet.text] at h
  | _ => contradiction

theorem Walk.separator (w : Walk d l (46 :: t) n) :
    (d = [] ∧ l = [] ∧ t = [] ∧ n = []) ∨
    (l ≠ [] ∧ Walk (d ++ [l]) [] t n) := by
  generalize h : (46 : UInt8) :: t = u at w
  cases w with
  | root => exact .inl ⟨rfl, rfl, (List.cons.inj h).2, rfl⟩
  | dot ne next => exact .inr ⟨ne, (List.cons.inj h).2.symm ▸ next⟩
  | step o ok => exact absurd h.symm (o.no_dot ok _ _)
  | _ => contradiction

theorem Walk.head {x : UInt8} (w : Walk d l (x :: t) n) (ne : x ≠ 46) :
    ∃ (o : Octet) (u : Bytes), o.allowed = true ∧ o.text ++ u = x :: t := by
  generalize h : x :: t = u at w
  cases w with
  | step o ok => exact ⟨o, _, ok, rfl⟩
  | _ => simp [ne] at h

theorem Walk.consume {o : Octet} (ok : o.allowed = true)
    (w : Walk d l (o.text ++ t) n) : Walk d (l ++ [o.value]) t n := by
  generalize h : o.text ++ t = xs at w
  cases w with
  | step p good next =>
    obtain ⟨rfl, rfl⟩ := Octet.unique ok good h
    exact next
  | root | dot => exact absurd h (o.no_dot ok _ _)
  | _ => cases o <;> simp [Octet.text] at h

end Dns.NameText
