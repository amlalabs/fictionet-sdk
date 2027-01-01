import LayerJoin.Contract

/-! # A layer that changes another octet of the unit is not lawful

`spoils m place` is `m`, but its `wrap` changes the octet of the frame at `place`. Such a layer, a chain as well, is
not lawful as soon as it writes a header for a unit with an octet at `place` that is not one to fill. -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace Machines
namespace Calls

variable {S Bl Ab Rf Ur Rq Rd N K Q A : Type}

/-- `m`, whose `wrap` changes the octet at `place`. -/
def spoils (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (place : Usize) : layer.Takes S Bl Ab Rf Ur Rq Rd N K :=
  { m with LayerInst := { m.LayerInst with
      wrap := fun s now rq out => do
        let (s', out') ← m.LayerInst.wrap s now rq out
        ok (s', out'.set place (if out'.val[place.val]! = 0#u8 then 1#u8 else 0#u8)) } }

/-- **A layer that changes an octet of a unit it writes a header for, but one it may fill, is not lawful.** -/
theorem spoils_refuted {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {sized : Rq → Nat → Prop}
    {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {inside : S → U64 → Prop} {arrivalOk : Bl → Prop}
    {fills : Option (Rq → Nat)}
    (laws : Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk (fills := fills))
    {s prepared : S} {h} {rq : Rq} {hd : layer.Header Rd} {now : U64} {out : Slice U8} (inv : Inv s h)
    (header : m.LayerInst.header s rq = ok (.Now hd, prepared)) (time : okT now) (size : sized rq (out.length - hd.len.val))
    {place : Usize} (behind : hd.len.val + fills.elim 0 (· rq) ≤ place.val) (inside_ : place.val < out.length) :
    ¬ Lawful (spoils m place) api bound back backUp Inv sized sizedDown okT inside arrivalOk (fills := fills) := by
  intro spoiled
  have fits : hd.len.val ≤ out.length := by omega
  obtain ⟨_, _, ran, _, _, now_, _⟩ := laws.header rq inv
  cases Result.ok_injective (ran.symm.trans header)
  obtain ⟨s', out', wrote, length, kept, _⟩ := (now_ hd rfl).2.2.1 now time out fits size
  obtain ⟨_, _, ran, _, _, now_, _⟩ := spoiled.header rq inv
  cases Result.ok_injective (ran.symm.trans header)
  obtain ⟨_, _, wrote', -, kept', _⟩ := (now_ hd rfl).2.2.1 now time out fits size
  simp only [spoils, wrote, bind_ok] at wrote'
  cases Result.ok_injective wrote'
  obtain ⟨more, at_⟩ := Nat.exists_eq_add_of_le behind
  have same := congrArg (·[more]?) (kept'.trans kept.symm)
  have here : place.val < out'.val.length := by rw [show out'.val.length = out.length from length]; exact inside_
  rw [List.getElem?_drop, List.getElem?_drop, ← at_, Slice.set_val_eq, List.getElem?_set_self here,
    getElem!_pos out'.val place.val here, List.getElem?_eq_getElem here] at same
  split at same <;> simp_all

#print axioms spoils_refuted

end Calls
end Machines
