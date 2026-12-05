import FictionetEngineDhcp
import DhcpEncodeBase

/-! # What a reply's draft holds (`select::Draft`)

`itemsOf`: the options a draft holds, as (code, value) pairs in order;
`usedOf`: the octets their values take; `DraftOk`: what every draft the
server builds keeps. Nothing here names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem ite_t {α : Type} {p : Prop} [Decidable p] (a b : α) (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_f {α : Type} {p : Prop} [Decidable p] (a b : α) (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- The options a draft holds, in order: each entry's code and value. -/
def itemsOf (d : server.select.Draft) : List (U8 × List U8) :=
  (d.entries.val.take d.count.val).map
    (fun e => (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val)))

/-- The octets the values of `l` take. -/
def usedOf (l : List (U8 × List U8)) : Nat := (l.map (fun p => p.2.length)).sum

/-- What every draft the server builds keeps: at most 160 entries, the
values in the first `used` of the 548 octets, `used` the octets the values
take. -/
structure DraftOk (d : server.select.Draft) : Prop where
  count : d.count.val ≤ 160
  room : d.used.val ≤ 548
  used : d.used.val = usedOf (itemsOf d)
  bounds : ∀ e ∈ d.entries.val.take d.count.val, e.start.val + e.len.val ≤ d.used.val

theorem usedOf_append (l l' : List (U8 × List U8)) : usedOf (l ++ l') = usedOf l + usedOf l' := by
  simp [usedOf, List.sum_append]

theorem usedOf_cons (p : U8 × List U8) (l : List (U8 × List U8)) :
    usedOf (p :: l) = p.2.length + usedOf l := by
  simp [usedOf]

theorem usedOf_nil : usedOf [] = 0 := rfl

theorem entries_length (d : server.select.Draft) : d.entries.val.length = 160 := by
  simp

theorem values_length (d : server.select.Draft) : d.values.val.length = 548 := by
  simp

theorem itemsOf_length (d : server.select.Draft) (hd : DraftOk d) :
    (itemsOf d).length = d.count.val := by
  simp only [itemsOf, List.length_map, List.length_take, entries_length]
  have := hd.count
  omega

end DhcpServerDraft
