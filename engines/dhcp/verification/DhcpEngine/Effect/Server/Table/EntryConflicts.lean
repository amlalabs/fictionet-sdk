import DhcpEngine.Lemmas.Server.Stored
import DhcpEngine.Effect.Server.Table.ParamOf
import DhcpEngine.Effect.Server.Table.SameOctets

/-! # `table::entry_conflicts`, the one place proofs read it

`entry_conflicts a e b`: entry `e` of parameter set `a` has a code `b` also
stores (`param_of`), with other octets (`same_octets`).

Form: straight-line (one outcome). `entry_conflicts_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DhcpServerEffect

/-- The first of the first `count` entries of `b` with `code`. -/
def storedOf (b : server.Params) (code : U8) : Option server.Stored :=
  (b.entries.val.take b.count.val).find? (fun x => x.code == code)

/-- Whether entry `e` of `a` conflicts with `b`: `b` stores its code, with
other octets. -/
def entryConflicts (a : server.Params) (e : server.Stored) (b : server.Params) : Bool :=
  match storedOf b e.code with
  | none => false
  | some x => !decide (storedOctets a e = storedOctets b x)

/-- The effect lemma of `table::entry_conflicts`, on an entry inside `a`'s
octets and a set `b` of at most 154 entries inside its octets. -/
theorem entry_conflicts_eq (a : server.Params) (e : server.Stored) (b : server.Params)
    (he : e.start.val + e.length.val ≤ 308) (hb : b.count.val ≤ 154)
    (hbw : ∀ x ∈ b.entries.val.take b.count.val, x.start.val + x.length.val ≤ 308) :
    server.table.entry_conflicts a e b = ok (entryConflicts a e b) := by
  unfold server.table.entry_conflicts
  rw [param_of_eq b e.code hb]
  unfold entryConflicts paramOf
  cases hf : storedOf b e.code with
  | none =>
    unfold storedOf at hf
    simp only [hf, Option.map_none, bind_ok]
  | some x =>
    unfold storedOf at hf
    have hx : x.start.val + x.length.val ≤ 308 := hbw x (List.mem_of_find?_eq_some hf)
    obtain ⟨i1, hi1, hi1v, hcs⟩ := stored_end e
    obtain ⟨i2, hi2, hi2v, hcx⟩ := stored_end x
    obtain ⟨mine, hmine, hminev⟩ := stored_value_exists a e i1 hi1v hcs he
    obtain ⟨sb, hsb, hsbv⟩ := stored_value_exists b x i2 hi2v hcx hx
    simp only [hf, Option.map_some, bind_ok, lift, hi1, hmine, same_octets_eq, hminev]
    have hsb' := hsb
    simp only [Array.index_SliceIndexRangeUsizeSlice] at hsb'
    simp [hi2, hsb', hsbv]

end DhcpServerEffect
