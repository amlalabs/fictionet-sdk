import DnsName.Top.TextInput

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

abbrev Reply := core.result.Result names.Name names.NameError

/-- The answer agrees with precisely the valid completions of the
closed labels and the current label by the unread text. -/
structure Answer (d : Dns.Name) (l : Dns.Label) (t : Dns.Bytes) (r : Reply) : Prop where
  sound : ∀ nm, r = .Ok nm → ∃ n : Dns.Name, Walk d l t n ∧ n.Valid ∧ wire nm = n.flat
  complete : ∀ n : Dns.Name, Walk d l t n → n.Valid → ∃ nm, r = .Ok nm ∧ wire nm = n.flat

namespace Answer

variable {d : Dns.Name} {l : Dns.Label} {t : Dns.Bytes} {r : Reply}
  {err : names.NameError} {o : Octet}

theorem refuse (bad : ∀ n : Dns.Name, Walk d l t n → n.Valid → False) :
    Answer d l t (.Err err) :=
  ⟨fun _ h => (by cases h), fun n w v => (bad n w v).elim⟩

theorem accept {nm : names.Name} {n : Dns.Name} (w : Walk d l t n) (v : n.Valid)
    (bytes : wire nm = n.flat) (unique : ∀ m, Walk d l t m → m = n) :
    Answer d l t (.Ok nm) := by
  constructor
  · rintro _ ⟨⟩
    exact ⟨n, w, v, bytes⟩
  · intro m walk _
    exact ⟨nm, rfl, by rw [unique _ walk, bytes]⟩

theorem dot (ne : l ≠ []) (next : Answer (d ++ [l]) [] t r) :
    Answer d l (46 :: t) r := by
  constructor
  · intro nm ans
    obtain ⟨n, w, v, bytes⟩ := next.sound _ ans
    exact ⟨n, .dot ne w, v, bytes⟩
  · intro n w v
    exact next.complete n (w.separator.resolve_left (fun h => ne h.2.1)).2 v

theorem octet (ok : o.allowed = true) (next : Answer d (l ++ [o.value]) t r) :
    Answer d l (o.text ++ t) r := by
  constructor
  · intro nm ans
    obtain ⟨n, w, v, bytes⟩ := next.sound _ ans
    exact ⟨n, .step o ok w, v, bytes⟩
  · exact fun n w => next.complete n (w.consume ok)

theorem overflow (ok : o.allowed = true)
    (full : l.length ≥ 63 ∨ (body d).length + 1 + l.length + 1 ≥ 255) :
    Answer d l (o.text ++ t) (.Err err) := by
  apply refuse
  intro n w v
  have bounds := (w.consume ok).room v (by simp)
  simp only [List.length_append, List.length_singleton] at bounds
  omega

theorem malformed {x : UInt8} (ne : x ≠ 46)
    (bad : ∀ (p : Octet) (u : Dns.Bytes), p.allowed = true → p.text ++ u ≠ x :: t) :
    Answer d l (x :: t) (.Err err) := by
  apply refuse
  intro n w _
  obtain ⟨p, u, ok, eq⟩ := w.head ne
  exact bad p u ok eq

end Answer

end DnsName.Text
