import FictionetEngineDhcp.Groups.server_places_Mark
import DhcpEngine.Effect.Server.Places.Less
import DhcpEngine.Lemmas.Server.Lib

/-! # `places::bump`, the one place proofs read it

`bump places i mark`: applies `mark` to row `i`, leaving every row's links
and every other row untouched.

Form: straight-line per `Mark` constructor (`bumpedPlace`). `bump_eq` is the
only proof that unfolds `server.places.bump`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Whether `bump` at row `i` with `m` will not overflow a counter. -/
def BumpOk (p : server.places.Place) : server.places.Mark → Prop
  | .Live => p.live.val < Usize.max
  | .Recorded => p.recorded.val < Usize.max
  | _ => True

/-- The new `live` count of row `i` after `bump` with `m`. -/
def bumpLive (n : Nat) : server.places.Mark → Nat
  | .Live => n + 1
  | .Unlive => n - 1
  | _ => n

/-- The new `recorded` count of row `i` after `bump` with `m`. -/
def bumpRecorded (n : Nat) : server.places.Mark → Nat
  | .Recorded => n + 1
  | .Unrecorded => n - 1
  | _ => n

/-- Pure model of the updated place row produced by `places::bump`. -/
def bumpedPlace (p : server.places.Place) (m : server.places.Mark) (hok : BumpOk p m) :
    server.places.Place :=
  match m with
  | .Declined => { p with declined := true }
  | .Undeclined => { p with declined := false }
  | .Held => { p with held := true }
  | .Unheld => { p with held := false }
  | .Live => { p with live := UScalar.ofNatCore (p.live.val + 1) (by
      have : p.live.val < Usize.max := hok
      scalar_tac) }
  | .Unlive => { p with live := lessVal p.live }
  | .Recorded => { p with recorded := UScalar.ofNatCore (p.recorded.val + 1) (by
      have : p.recorded.val < Usize.max := hok
      scalar_tac) }
  | .Unrecorded => { p with recorded := lessVal p.recorded }

theorem bumpedPlace_prev (p : server.places.Place) (m : server.places.Mark) (hok : BumpOk p m) :
    (bumpedPlace p m hok).prev = p.prev := by
  cases m <;> rfl

theorem bumpedPlace_next (p : server.places.Place) (m : server.places.Mark) (hok : BumpOk p m) :
    (bumpedPlace p m hok).next = p.next := by
  cases m <;> rfl

theorem bumpedPlace_live (p : server.places.Place) (m : server.places.Mark) (hok : BumpOk p m) :
    (bumpedPlace p m hok).live.val = bumpLive p.live.val m := by
  cases m <;> simp [bumpedPlace, bumpLive, lessVal_val]

theorem bumpedPlace_recorded (p : server.places.Place) (m : server.places.Mark) (hok : BumpOk p m) :
    (bumpedPlace p m hok).recorded.val = bumpRecorded p.recorded.val m := by
  cases m <;> simp [bumpedPlace, bumpRecorded, lessVal_val]

/-- The effect lemma of `places::bump`. -/
theorem bump_eq (pl : Slice server.places.Place) (i : Usize) (m : server.places.Mark)
    (hi : i.val < pl.val.length) (hok : BumpOk (pl.val[i.val]'hi) m) :
    server.places.bump pl i m = ok (pl.set i (bumpedPlace (pl.val[i.val]'hi) m hok)) := by
  unfold server.places.bump
  rw [index_ok pl i hi, bind_ok]
  obtain ⟨⟨p1, b1⟩, hi1, hp1, hb1⟩ := ok_of_spec (Slice.index_mut_usize_spec pl i hi)
  cases m with
  | Declined =>
    dsimp only; rw [bind_pair _ _ _ _ hi1, hb1, hp1]; rfl
  | Undeclined =>
    dsimp only; rw [bind_pair _ _ _ _ hi1, hb1, hp1]; rfl
  | Held =>
    dsimp only; rw [bind_pair _ _ _ _ hi1, hb1, hp1]; rfl
  | Unheld =>
    dsimp only; rw [bind_pair _ _ _ _ hi1, hb1, hp1]; rfl
  | Live =>
    have hlt : (pl.val[i.val]'hi).live.val < Usize.max := hok
    obtain ⟨v, hv, hvv⟩ := ok_of_spec
      (UScalar.add_spec (x := (pl.val[i.val]'hi).live) (y := 1#usize) (by scalar_tac))
    dsimp only; rw [hv, bind_ok, bind_pair _ _ _ _ hi1, hb1, hp1]
    congr 1; unfold bumpedPlace; dsimp only
    congr 2; apply UScalar.eq_of_val_eq; simpa using hvv
  | Unlive =>
    dsimp only; rw [less_eq, bind_ok, bind_pair _ _ _ _ hi1, hb1, hp1]; rfl
  | Recorded =>
    have hlt : (pl.val[i.val]'hi).recorded.val < Usize.max := hok
    obtain ⟨v, hv, hvv⟩ := ok_of_spec
      (UScalar.add_spec (x := (pl.val[i.val]'hi).recorded) (y := 1#usize) (by scalar_tac))
    dsimp only; rw [hv, bind_ok, bind_pair _ _ _ _ hi1, hb1, hp1]
    congr 1; unfold bumpedPlace; dsimp only
    congr 2; apply UScalar.eq_of_val_eq; simpa using hvv
  | Unrecorded =>
    dsimp only; rw [less_eq, bind_ok, bind_pair _ _ _ _ hi1, hb1, hp1]; rfl

end DhcpServerPlaces
