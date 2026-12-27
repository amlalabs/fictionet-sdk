import FictionetEngineDhcp.Groups.server_places_unlink
import DhcpEngine.Lemmas.Server.Lib

/-! # `places::unlink`, the one place proofs read it

`unlink places i`: splices row `i` out of its doubly-linked list and links
`i` to itself, leaving every row's non-link fields untouched.

Form: straight-line (`unlinked`). `unlink_eq` is the only proof that unfolds
`server.places.unlink`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Pure model of `places::unlink`: updates `prev`, `next`, and self-links `i`. -/
def unlinked (pl : Slice server.places.Place) (i : Usize)
    (hi : i.val < pl.val.length)
    (hp : (pl.val[i.val]'hi).prev.val < pl.val.length)
    (hn : (pl.val[i.val]'hi).next.val < pl.val.length) : Slice server.places.Place :=
  let p := pl.val[i.val]'hi
  let pl1 := pl.set p.prev { pl.val[p.prev.val]'hp with next := p.next }
  let pl2 := pl1.set p.next { pl1.val[p.next.val]'(by simpa [pl1, Slice.set_val_eq] using hn) with
    prev := p.prev }
  let pl3 := pl2.set i { pl2.val[i.val]'(by simpa [pl2, pl1, Slice.set_val_eq] using hi) with
    prev := i }
  pl3.set i { pl3.val[i.val]'(by simpa [pl3, pl2, pl1, Slice.set_val_eq] using hi) with
    next := i }

/-- The effect lemma of `places::unlink`. -/
theorem unlink_eq (pl : Slice server.places.Place) (i : Usize)
    (hi : i.val < pl.val.length)
    (hp : (pl.val[i.val]'hi).prev.val < pl.val.length)
    (hn : (pl.val[i.val]'hi).next.val < pl.val.length) :
    server.places.unlink pl i = ok (unlinked pl i hi hp hn) := by
  unfold server.places.unlink unlinked
  rw [index_ok pl i hi, bind_ok]
  set p := pl.val[i.val]'hi
  obtain ⟨⟨p1, b1⟩, h1, hp1, hb1⟩ := ok_of_spec (Slice.index_mut_usize_spec pl p.prev hp)
  rw [bind_pair _ _ _ _ h1, hb1]
  set pl1 := pl.set p.prev { p1 with next := p.next }
  have hl1 : pl1.val.length = pl.val.length := by simp [pl1, Slice.set_val_eq]
  obtain ⟨⟨p2, b2⟩, h2, hp2, hb2⟩ := ok_of_spec
    (Slice.index_mut_usize_spec pl1 p.next (by simpa [Slice.length, hl1] using hn))
  rw [bind_pair _ _ _ _ h2, hb2]
  set pl2 := pl1.set p.next { p2 with prev := p.prev }
  have hl2 : pl2.val.length = pl.val.length := by simp [pl2, hl1, Slice.set_val_eq]
  obtain ⟨⟨p3, b3⟩, h3, hp3, hb3⟩ := ok_of_spec
    (Slice.index_mut_usize_spec pl2 i (by simpa [Slice.length, hl2] using hi))
  rw [bind_pair _ _ _ _ h3, hb3]
  set pl3 := pl2.set i { p3 with prev := i }
  have hl3 : pl3.val.length = pl.val.length := by simp [pl3, hl2, Slice.set_val_eq]
  obtain ⟨⟨p4, b4⟩, h4, hp4, hb4⟩ := ok_of_spec
    (Slice.index_mut_usize_spec pl3 i (by simpa [Slice.length, hl3] using hi))
  rw [bind_pair _ _ _ _ h4, hb4]
  subst hp1 hp2 hp3 hp4
  rfl

end DhcpServerPlaces
