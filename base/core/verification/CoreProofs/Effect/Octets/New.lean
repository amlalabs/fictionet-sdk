module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Octets::new`, the one place proofs read it

`Octets::new` makes a piece of the whole buffer (`Piece::new`) and answers
it as a range.

`new_effect` states a run as `NewRun`. It is the only proof that unfolds
`byte_stream.octets.Octets.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_core byte_stream.octets

set_option autoImplicit false

namespace CoreEffect.Octets

variable {B : Type}

/-- A run of `Octets::new`. -/
inductive NewRun (inst : core.convert.AsRef B (Slice U8)) (bytes : B) : Octets B → Prop
  | range {p : piece.Piece B} (piece_new : piece.Piece.new inst bytes = ok p) :
      NewRun inst bytes (.Range p)

theorem new_to_run {inst : core.convert.AsRef B (Slice U8)} {bytes : B} {r : Octets B}
    (h : Octets.new inst bytes = ok r) : NewRun inst bytes r := by
  unfold Octets.new at h
  obtain ⟨p, hp, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact .range hp

theorem new_of_run {inst : core.convert.AsRef B (Slice U8)} {bytes : B} {r : Octets B}
    (run : NewRun inst bytes r) : Octets.new inst bytes = ok r := by
  cases run with
  | range piece_new =>
    unfold Octets.new
    simp only [piece_new, bind_ok]

theorem new_effect (inst : core.convert.AsRef B (Slice U8)) (bytes : B) (r : Octets B) :
    Octets.new inst bytes = ok r ↔ NewRun inst bytes r :=
  ⟨new_to_run, new_of_run⟩

end CoreEffect.Octets
