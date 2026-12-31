import FictionetEngineDhcp.Groups.server_places_append
import DhcpEngine.Lemmas.Server.Lib

/-! # `places::append`, the one place proofs read it

`append places head i`: inserts row `i` at the tail of the circular list
headed at `head`, leaving every row's non-link fields untouched.

Form: straight-line (`appended`). `append_eq` is the only proof that unfolds
`server.places.append`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Pure model of `places::append`: inserts `i` before `head`. -/
def appended (pl : Slice server.places.Place) (head i : Usize)
    (hh : head.val < pl.val.length) (hi : i.val < pl.val.length)
    (hp : (pl.val[head.val]'hh).prev.val < pl.val.length) : Slice server.places.Place :=
  let p := pl.val[head.val]'hh
  let pl1 := pl.set i { pl.val[i.val]'hi with prev := p.prev }
  let pl2 := pl1.set i { pl1.val[i.val]'(by simpa [pl1, Slice.set_val_eq] using hi) with
    next := head }
  let pl3 := pl2.set p.prev { pl2.val[p.prev.val]'(by simpa [pl2, pl1, Slice.set_val_eq] using hp)
      with
    next := i }
  pl3.set head { pl3.val[head.val]'(by simpa [pl3, pl2, pl1, Slice.set_val_eq] using hh) with
    prev := i }

/-- The effect lemma of `places::append`. -/
theorem append_eq (pl : Slice server.places.Place) (head i : Usize)
    (hh : head.val < pl.val.length) (hi : i.val < pl.val.length)
    (hp : (pl.val[head.val]'hh).prev.val < pl.val.length) :
    server.places.append pl head i = ok (appended pl head i hh hi hp) := by
  unfold server.places.append appended
  rw [index_ok pl head hh, bind_ok]
  set p := pl.val[head.val]'hh
  obtain ⟨⟨p1, b1⟩, h1, hp1, hb1⟩ := ok_of_spec (Slice.index_mut_usize_spec pl i hi)
  rw [bind_pair _ _ _ _ h1, hb1]
  set pl1 := pl.set i { p1 with prev := p.prev }
  have hl1 : pl1.val.length = pl.val.length := by simp [pl1, Slice.set_val_eq]
  obtain ⟨⟨p2, b2⟩, h2, hp2, hb2⟩ := ok_of_spec
    (Slice.index_mut_usize_spec pl1 i (by simpa [Slice.length, hl1] using hi))
  rw [bind_pair _ _ _ _ h2, hb2]
  set pl2 := pl1.set i { p2 with next := head }
  have hl2 : pl2.val.length = pl.val.length := by simp [pl2, hl1, Slice.set_val_eq]
  obtain ⟨⟨p3, b3⟩, h3, hp3, hb3⟩ := ok_of_spec
    (Slice.index_mut_usize_spec pl2 p.prev (by simpa [Slice.length, hl2] using hp))
  rw [bind_pair _ _ _ _ h3, hb3]
  set pl3 := pl2.set p.prev { p3 with next := i }
  have hl3 : pl3.val.length = pl.val.length := by simp [pl3, hl2, Slice.set_val_eq]
  obtain ⟨⟨p4, b4⟩, h4, hp4, hb4⟩ := ok_of_spec
    (Slice.index_mut_usize_spec pl3 head (by simpa [Slice.length, hl3] using hh))
  rw [bind_pair _ _ _ _ h4, hb4]
  subst hp1 hp2 hp3 hp4
  rfl

end DhcpServerPlaces
