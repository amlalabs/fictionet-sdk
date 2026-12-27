import LayerJoin.Recorded

/-! # A layer that only receives

A step that takes a frame, or the notices a layer owes, calls `arrive`, `pull` and `refused` of the layers below the
transports, and nothing that sends. A fact that only those calls keep is composed over a layer whose other calls do nothing
(`receiving`), so it asks nothing of them. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {S Bl Ab Rf Ur Rq Rd N K : Type}

/-- The layer `m` with nothing to send. -/
abbrev receiving (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) : layer.Takes S Bl Ab Rf Ur Rq Rd N K :=
  { m with LayerInst := { m.LayerInst with
      want := fun s _ _ => ok s, prepare := fun s _ => ok (none, s), unblocked := fun s => ok s, wake := fun _ => ok 0#u64 } }

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {Q A : Type} {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
  {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {sized : Rq → Nat → Prop}
  {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {inside : S → U64 → Prop} {arrivalOk : Bl → Prop}

/-- What an arrival and a pull keep is all that such a layer has to keep. -/
theorem receiving_lawful (arrive : ∀ {s h} (now : U64), okT now → ∀ (b : Bl), arrivalOk b → Inv s h →
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab A N),
          (a ≠ .Held → Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn m backUp Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ Inv s' (h ++ [.offered b]))))
    (pull : ∀ {s h} (now : U64), okT now → Inv s h → ∃ p s', m.pull s now = ok (p, s') ∧ Inv s' (h ++ pulled p)) :
    Lawful (receiving m) api.noCalls bound back backUp Inv sized sizedDown okT inside arrivalOk (some fun _ => False) where
  arrive now time b ok inv := by
    obtain ⟨a, next, ran, hands, ⟨ls, kept, held⟩ | offered⟩ := arrive now time b ok inv
    · exact ⟨a, next, ran, hands, .inl ⟨ls, kept, fun is => ⟨(held is).drop, (held is).held⟩⟩⟩
    · exact ⟨a, next, ran, hands, .inr offered⟩
  pull := pull
  call _ _ _ no := no.elim
  header _ _ no := no.elim
  want _ _ _ inv := ⟨_, rfl, inv⟩
  prepare _ _ inv := ⟨none, _, _, rfl, .refl _, inv, fun _ no => nomatch no⟩
  unblocked inv := ⟨_, rfl, inv⟩
  wake _ := ⟨_, rfl⟩

theorem receiving_answers (answers : Answers m backUp Inv okT arrivalOk) : Answers (receiving m) backUp Inv okT arrivalOk :=
  ⟨answers.refused, answers.pulled⟩

end StackGlue.Poll
