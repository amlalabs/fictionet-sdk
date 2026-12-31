import Library
import DhcpEngine.Effect.Server.Places.Clear
import DhcpEngine.Effect.Server.Places.SameStanding
import DhcpEngine.Effect.Server.Places.StandingOf
import DhcpEngine.Effect.Server.Places.FreshHead
import DhcpEngine.Effect.Server.Places.FirstOf
import DhcpEngine.Effect.Server.Places.Take
import DhcpEngine.Effect.Server.Places.Unlink
import DhcpEngine.Effect.Server.Places.Append
import DhcpEngine.Effect.Server.Places.Bump
import DhcpEngine.Effect.Server.Places.Note
import DhcpEngine.Effect.Server.Places.Settle
import DhcpEngine.Effect.Server.Places.Mark
import DhcpEngine.Effect.Server.Places.Find
import DhcpEngine.Effect.Server.Places.Reset
import DhcpEngine.Effect.Server.Places.LinkAll

/-! # Places invariant preservation and totality lemmas

Preservation of the link closure `P`, row length, and live/recorded counters
across the free-list operations in `server/places.rs`, proved from the exact
effect lemmas in `DhcpEngine.Effect.Server.Places.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerView

set_option autoImplicit false

namespace DhcpServerPlaces

/-! ## `first_of` and `take` totality -/

/-- `first_of` returns whenever `head` is in the link-closed set `P`. -/
theorem first_of_total {P : Nat → Prop} (pl : Slice server.places.Place) (head : Usize)
    (hbound : ∀ j, P j → j < pl.val.length) (hph : P head.val)
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ r, server.places.first_of pl head = ok r := by
  have hh : head.val < pl.val.length := hbound _ hph
  have h1 := index_ok pl head hh
  by_cases hself : (pl.val[head.val]'hh).next = head
  · exact ⟨none, (first_of_effect pl head none).2 (.empty h1 hself)⟩
  · have hn : (pl.val[head.val]'hh).next.val < pl.val.length :=
      hbound _ (hlinks head.val hh hph).2
    exact ⟨some (pl.val[(pl.val[head.val]'hh).next.val]'hn).address,
      (first_of_effect pl head _).2 (.entry h1 hself (index_ok pl _ hn))⟩

/-- `take` returns whenever both heads of `pool` are in the link-closed set `P`. -/
theorem take_total {P : Nat → Prop} (pl : Slice server.places.Place) (heads pool : Usize)
    (hbound : ∀ j, P j → j < pl.val.length)
    (hhead0 : P (heads.val + 2 * pool.val))
    (hhead1 : P (heads.val + 2 * pool.val + 1))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ r, server.places.take pl heads pool = ok r := by
  have h0b : heads.val + 2 * pool.val < pl.val.length := hbound _ hhead0
  have h1b : heads.val + 2 * pool.val + 1 < pl.val.length := hbound _ hhead1
  have hpl : pl.val.length ≤ Usize.max := pl.property
  have hfh_le : heads.val + 2 * pool.val ≤ Usize.max := by omega
  have hfh := fresh_head_eq heads pool hfh_le
  set h0 := freshHead heads pool hfh_le
  have hh0v : h0.val = heads.val + 2 * pool.val := freshHead_val heads pool hfh_le
  obtain ⟨r0, hr0⟩ := first_of_total pl h0 hbound (by rw [hh0v]; exact hhead0) hlinks
  cases r0 with
  | some a => exact ⟨some a, (take_effect pl heads pool (some a)).2 (.fresh hfh hr0)⟩
  | none =>
    obtain ⟨h1, hh1, hh1v⟩ := Library.ok_of_spec
      (UScalar.add_spec (x := h0) (y := 1#usize) (by scalar_tac))
    have hh1v' : h1.val = heads.val + 2 * pool.val + 1 := by simp [hh0v] at hh1v; omega
    obtain ⟨r1, hr1⟩ := first_of_total pl h1 hbound (by rw [hh1v']; exact hhead1) hlinks
    exact ⟨r1, (take_effect pl heads pool r1).2 (.reused hfh hr0 hh1 hr1)⟩

/-! ## Link and counter preservation across `unlink`, `append`, `bump`, `settle` -/

/-- Setting one row preserves link closure and counters when the new row's
links lie in `P` and its counters are unchanged. -/
theorem set_links_counts {P : Nat → Prop} (pl : Slice server.places.Place) (i : Usize)
    (hi : i.val < pl.val.length) (x : server.places.Place)
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val)
    (hx : P x.prev.val ∧ P x.next.val)
    (hlive : x.live = (pl.val[i.val]'hi).live)
    (hrec : x.recorded = (pl.val[i.val]'hi).recorded) :
    (pl.set i x).val.length = pl.val.length ∧
      (∀ j (hj : j < (pl.set i x).val.length), P j →
        P ((pl.set i x).val[j]'hj).prev.val ∧ P ((pl.set i x).val[j]'hj).next.val) ∧
      (∀ j (hj : j < (pl.set i x).val.length),
        ((pl.set i x).val[j]'hj).live = (pl.val[j]'(by simpa [Slice.set_val_eq] using hj)).live ∧
        ((pl.set i x).val[j]'hj).recorded =
          (pl.val[j]'(by simpa [Slice.set_val_eq] using hj)).recorded) := by
  have hl : (pl.set i x).val.length = pl.val.length := by simp [Slice.set_val_eq]
  refine ⟨hl, ?_, ?_⟩
  · intro j hj hpj
    simp only [Slice.set_val_eq]
    by_cases hji : j = i.val
    · subst hji; rw [List.getElem_set_self]; exact hx
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hlinks j (by omega) hpj
  · intro j hj
    simp only [Slice.set_val_eq]
    by_cases hji : j = i.val
    · subst hji; rw [List.getElem_set_self]; exact ⟨hlive, hrec⟩
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact ⟨rfl, rfl⟩

/-- `unlink` returns and preserves link closure `P` and all counters. -/
theorem unlink_spec {P : Nat → Prop} (pl : Slice server.places.Place) (i : Usize)
    (hbound : ∀ j, P j → j < pl.val.length) (hpi : P i.val)
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ pl', server.places.unlink pl i = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
  have hi : i.val < pl.val.length := hbound _ hpi
  set p := pl.val[i.val]'hi
  have hpp : P p.prev.val := (hlinks i.val hi hpi).1
  have hpn : P p.next.val := (hlinks i.val hi hpi).2
  have hp : p.prev.val < pl.val.length := hbound _ hpp
  have hn : p.next.val < pl.val.length := hbound _ hpn
  refine ⟨unlinked pl i hi hp hn, unlink_eq pl i hi hp hn, ?_⟩
  unfold unlinked
  dsimp only
  set pl1 := pl.set p.prev { pl.val[p.prev.val]'hp with next := p.next }
  obtain ⟨hl1, hlk1, hc1⟩ := set_links_counts pl p.prev hp
    { pl.val[p.prev.val]'hp with next := p.next } hlinks ⟨(hlinks _ hp hpp).1, hpn⟩ rfl rfl
  have hl1' : pl1.val.length = pl.val.length := hl1
  have hn1 : p.next.val < pl1.val.length := by rw [hl1']; exact hn
  set pl2 := pl1.set p.next { pl1.val[p.next.val]'hn1 with prev := p.prev }
  obtain ⟨hl2, hlk2, hc2⟩ := set_links_counts pl1 p.next hn1
    { pl1.val[p.next.val]'hn1 with prev := p.prev } hlk1 ⟨hpp, (hlk1 _ hn1 hpn).2⟩ rfl rfl
  have hl2' : pl2.val.length = pl1.val.length := hl2
  have hi2 : i.val < pl2.val.length := by rw [hl2', hl1']; exact hi
  set pl3 := pl2.set i { pl2.val[i.val]'hi2 with prev := i }
  obtain ⟨hl3, hlk3, hc3⟩ := set_links_counts pl2 i hi2
    { pl2.val[i.val]'hi2 with prev := i } hlk2 ⟨hpi, (hlk2 _ hi2 hpi).2⟩ rfl rfl
  have hl3' : pl3.val.length = pl2.val.length := hl3
  have hi3 : i.val < pl3.val.length := by rw [hl3', hl2', hl1']; exact hi
  set pl4 := pl3.set i { pl3.val[i.val]'hi3 with next := i }
  obtain ⟨hl4, hlk4, hc4⟩ := set_links_counts pl3 i hi3
    { pl3.val[i.val]'hi3 with next := i } hlk3 ⟨(hlk3 _ hi3 hpi).1, hpi⟩ rfl rfl
  have hl4' : pl4.val.length = pl3.val.length := hl4
  refine ⟨hl4'.trans (hl3'.trans (hl2'.trans hl1')), hlk4, fun j hj => ?_⟩
  have h4 := hc4 j hj
  have h3 := hc3 j (by omega)
  have h2 := hc2 j (by omega)
  have h1 := hc1 j (by omega)
  exact ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
    h4.2.trans (h3.2.trans (h2.2.trans h1.2))⟩

/-- `append` returns and preserves link closure `P` and all counters. -/
theorem append_spec {P : Nat → Prop} (pl : Slice server.places.Place) (head i : Usize)
    (hbound : ∀ j, P j → j < pl.val.length) (hph : P head.val) (hpi : P i.val)
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ pl', server.places.append pl head i = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
  have hh : head.val < pl.val.length := hbound _ hph
  have hi : i.val < pl.val.length := hbound _ hpi
  set p := pl.val[head.val]'hh
  have hpp : P p.prev.val := (hlinks head.val hh hph).1
  have hp : p.prev.val < pl.val.length := hbound _ hpp
  refine ⟨appended pl head i hh hi hp, append_eq pl head i hh hi hp, ?_⟩
  unfold appended
  dsimp only
  set pl1 := pl.set i { pl.val[i.val]'hi with prev := p.prev }
  obtain ⟨hl1, hlk1, hc1⟩ := set_links_counts pl i hi
    { pl.val[i.val]'hi with prev := p.prev } hlinks ⟨hpp, (hlinks _ hi hpi).2⟩ rfl rfl
  have hl1' : pl1.val.length = pl.val.length := hl1
  have hi1 : i.val < pl1.val.length := by rw [hl1']; exact hi
  set pl2 := pl1.set i { pl1.val[i.val]'hi1 with next := head }
  obtain ⟨hl2, hlk2, hc2⟩ := set_links_counts pl1 i hi1
    { pl1.val[i.val]'hi1 with next := head } hlk1 ⟨(hlk1 _ hi1 hpi).1, hph⟩ rfl rfl
  have hl2' : pl2.val.length = pl1.val.length := hl2
  have hp2 : p.prev.val < pl2.val.length := by rw [hl2', hl1']; exact hp
  set pl3 := pl2.set p.prev { pl2.val[p.prev.val]'hp2 with next := i }
  obtain ⟨hl3, hlk3, hc3⟩ := set_links_counts pl2 p.prev hp2
    { pl2.val[p.prev.val]'hp2 with next := i } hlk2 ⟨(hlk2 _ hp2 hpp).1, hpi⟩ rfl rfl
  have hl3' : pl3.val.length = pl2.val.length := hl3
  have hh3 : head.val < pl3.val.length := by rw [hl3', hl2', hl1']; exact hh
  set pl4 := pl3.set head { pl3.val[head.val]'hh3 with prev := i }
  obtain ⟨hl4, hlk4, hc4⟩ := set_links_counts pl3 head hh3
    { pl3.val[head.val]'hh3 with prev := i } hlk3 ⟨hpi, (hlk3 _ hh3 hph).2⟩ rfl rfl
  have hl4' : pl4.val.length = pl3.val.length := hl4
  refine ⟨hl4'.trans (hl3'.trans (hl2'.trans hl1')), hlk4, fun j hj => ?_⟩
  have h4 := hc4 j hj
  have h3 := hc3 j (by omega)
  have h2 := hc2 j (by omega)
  have h1 := hc1 j (by omega)
  exact ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
    h4.2.trans (h3.2.trans (h2.2.trans h1.2))⟩

/-- `bump` returns in bounds whenever `BumpOk` holds for row `i`, keeping
length and links and changing only row `i`'s counters per `bumpLive` /
`bumpRecorded`. -/
theorem bump_spec (pl : Slice server.places.Place) (i : Usize) (m : server.places.Mark)
    (hi : i.val < pl.val.length) (hok : BumpOk (pl.val[i.val]'hi) m) :
    ∃ pl', server.places.bump pl i m = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).prev = (pl.val[j]'(by omega)).prev ∧
        (pl'.val[j]'hj).next = (pl.val[j]'(by omega)).next) ∧
      (∀ j (hj : j < pl'.val.length), j ≠ i.val →
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) ∧
      (∀ (hi' : i.val < pl'.val.length),
        (pl'.val[i.val]'hi').live.val = bumpLive (pl.val[i.val]'hi).live.val m ∧
        (pl'.val[i.val]'hi').recorded.val = bumpRecorded (pl.val[i.val]'hi).recorded.val m) := by
  set p' := bumpedPlace (pl.val[i.val]'hi) m hok
  refine ⟨pl.set i p', bump_eq pl i m hi hok, by simp [Slice.set_val_eq], ?_, ?_, ?_⟩
  · intro j hj
    simp only [Slice.set_val_eq]
    by_cases hji : j = i.val
    · subst hji; rw [List.getElem_set_self]
      exact ⟨bumpedPlace_prev _ m hok, bumpedPlace_next _ m hok⟩
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact ⟨rfl, rfl⟩
  · intro j hj hne
    simp only [Slice.set_val_eq]
    rw [List.getElem_set_ne (Ne.symm hne)]; exact ⟨rfl, rfl⟩
  · intro hi'
    simp only [Slice.set_val_eq]
    rw [List.getElem_set_self]
    exact ⟨bumpedPlace_live _ m hok, bumpedPlace_recorded _ m hok⟩

/-- `settle` returns whenever `found.row` and both pool heads lie in the
link-closed set `P`, keeping length, link closure `P`, and all counters. -/
theorem settle_spec {P : Nat → Prop} (pl : Slice server.places.Place) (heads : Usize)
    (found : server.places.Found)
    (hbound : ∀ j, P j → j < pl.val.length)
    (hrow : P found.row.val)
    (hhead0 : P (heads.val + 2 * found.pool.val))
    (hhead1 : P (heads.val + 2 * found.pool.val + 1))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ pl', server.places.settle pl heads found = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
  have hri : found.row.val < pl.val.length := hbound _ hrow
  have hread := index_ok pl found.row hri
  set p := pl.val[found.row.val]'hri
  set want := standingVal p
  have hst : server.places.standing_of p = ok want := standing_of_eq p
  have hss := same_standing_eq want p.standing
  cases hsame : standingEq want p.standing with
  | true =>
    rw [hsame] at hss
    exact ⟨pl, (settle_effect pl heads found pl).2 (.same hread hst hss),
      rfl, hlinks, fun _ _ => ⟨rfl, rfl⟩⟩
  | false =>
    rw [hsame] at hss
    have hnes : server.places.same_standing want p.standing = ok false := hss
    have hunlink : ∃ pl1, SettleUnlink pl found.row p.standing pl1 ∧
        ∃ (_hl1 : pl1.val.length = pl.val.length),
        (∀ j (hj : j < pl1.val.length), P j →
          P (pl1.val[j]'hj).prev.val ∧ P (pl1.val[j]'hj).next.val) ∧
        (∀ j (hj : j < pl1.val.length),
          (pl1.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
          (pl1.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
      cases hps : p.standing with
      | Off => exact ⟨pl, .off, rfl, hlinks, fun _ _ => ⟨rfl, rfl⟩⟩
      | Fresh =>
        obtain ⟨pl1, hu, hl1, hlk1, hc1⟩ := unlink_spec pl found.row hbound hrow hlinks
        exact ⟨pl1, .linked (by simp) hu, hl1, hlk1, hc1⟩
      | Reused =>
        obtain ⟨pl1, hu, hl1, hlk1, hc1⟩ := unlink_spec pl found.row hbound hrow hlinks
        exact ⟨pl1, .linked (by simp) hu, hl1, hlk1, hc1⟩
    obtain ⟨pl1, hu, hl1, hlk1, hc1⟩ := hunlink
    have hbound1 : ∀ j, P j → j < pl1.val.length := fun j hj => by rw [hl1]; exact hbound j hj
    have h0b : heads.val + 2 * found.pool.val < pl.val.length := hbound _ hhead0
    have h1b : heads.val + 2 * found.pool.val + 1 < pl.val.length := hbound _ hhead1
    have hpl_le : pl.val.length ≤ Usize.max := pl.property
    have hfh_le : heads.val + 2 * found.pool.val ≤ Usize.max := by omega
    have hfh := fresh_head_eq heads found.pool hfh_le
    set h0 := freshHead heads found.pool hfh_le
    have hh0v : h0.val = heads.val + 2 * found.pool.val := freshHead_val heads found.pool hfh_le
    have hlink : ∃ pl2, SettleLink pl1 h0 found.row want pl2 ∧
        ∃ (_hl2 : pl2.val.length = pl1.val.length),
        (∀ j (hj : j < pl2.val.length), P j →
          P (pl2.val[j]'hj).prev.val ∧ P (pl2.val[j]'hj).next.val) ∧
        (∀ j (hj : j < pl2.val.length),
          (pl2.val[j]'hj).live = (pl1.val[j]'(by omega)).live ∧
          (pl2.val[j]'hj).recorded = (pl1.val[j]'(by omega)).recorded) := by
      cases want with
      | Off => exact ⟨pl1, .off, rfl, hlk1, fun _ _ => ⟨rfl, rfl⟩⟩
      | Fresh =>
        obtain ⟨pl2, ha, hl2, hlk2, hc2⟩ :=
          append_spec pl1 h0 found.row hbound1 (by rw [hh0v]; exact hhead0) hrow hlk1
        exact ⟨pl2, .fresh ha, hl2, hlk2, hc2⟩
      | Reused =>
        obtain ⟨h1, hh1, hh1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := h0) (y := 1#usize) (by scalar_tac))
        have hh1v' : h1.val = heads.val + 2 * found.pool.val + 1 := by simp [hh0v] at hh1v; omega
        obtain ⟨pl2, ha, hl2, hlk2, hc2⟩ :=
          append_spec pl1 h1 found.row hbound1 (by rw [hh1v']; exact hhead1) hrow hlk1
        exact ⟨pl2, .reused hh1 ha, hl2, hlk2, hc2⟩
    obtain ⟨pl2, hl, hl2, hlk2, hc2⟩ := hlink
    have hri2 : found.row.val < pl2.val.length := by rw [hl2, hl1]; exact hri
    obtain ⟨⟨p1, back⟩, hmut, hp1, hback⟩ := Library.ok_of_spec
      (Slice.index_mut_usize_spec pl2 found.row hri2)
    have hres : server.places.settle pl heads found = ok (back { p1 with standing := want }) :=
      (settle_effect pl heads found _).2 (.moved hread hst hnes hu hfh hl hmut rfl)
    rw [hback, hp1] at hres
    set pl3 := pl2.set found.row { pl2.val[found.row.val]'hri2 with standing := want }
    obtain ⟨hl3, hlk3, hc3⟩ := set_links_counts pl2 found.row hri2
      { pl2.val[found.row.val]'hri2 with standing := want } hlk2 (hlk2 _ hri2 hrow) rfl rfl
    have hl3' : pl3.val.length = pl2.val.length := hl3
    refine ⟨pl3, hres, hl3'.trans (hl2.trans hl1), hlk3, fun j hj => ?_⟩
    have c3 := hc3 j hj
    have c2 := hc2 j (by omega)
    have c1 := hc1 j (by omega)
    exact ⟨c3.1.trans (c2.1.trans c1.1), c3.2.trans (c2.2.trans c1.2)⟩

/-! ## `find` model, bounds, and row injectivity -/

/-- Pure model of `places::find` starting at pool index `i` and row offset `base`. -/
def findAt (pools : List server.config.PoolRow) (a : U32) (base i : Nat) :
    Option (Nat × Nat) :=
  match pools with
  | [] => none
  | p :: rest =>
    if p.first.val ≤ p.last.val then
      if p.first.val ≤ a.val ∧ a.val ≤ p.last.val then
        some (i, base + (a.val - p.first.val))
      else
        findAt rest a (base + (p.last.val + 1 - p.first.val)) (i + 1)
    else
      findAt rest a base (i + 1)

theorem findAt_bounds (pools : List server.config.PoolRow) (a : U32) (base i p r : Nat)
    (h : findAt pools a base i = some (p, r)) :
    i ≤ p ∧ p < i + pools.length ∧ base ≤ r ∧ r < base + poolSum pools := by
  induction pools generalizing base i with
  | nil => simp [findAt] at h
  | cons q rest ih =>
    simp only [findAt] at h
    by_cases ho : q.first.val ≤ q.last.val
    · simp only [ho, ↓reduceIte] at h
      by_cases ha : q.first.val ≤ a.val ∧ a.val ≤ q.last.val
      · simp only [ha.1, ha.2, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons, poolSum, List.map_cons, List.sum_cons, ho, ↓reduceIte]
        omega
      · simp only [ha, ↓reduceIte] at h
        have ⟨h1, h2, h3, h4⟩ := ih _ _ h
        simp only [List.length_cons, poolSum, List.map_cons, List.sum_cons, ho, ↓reduceIte] at h4 ⊢
        omega
    · simp only [ho, ↓reduceIte] at h
      have ⟨h1, h2, h3, h4⟩ := ih _ _ h
      simp only [List.length_cons, poolSum, List.map_cons, List.sum_cons, ho, ↓reduceIte] at h4 ⊢
      omega

theorem findAt_row_inj (pools : List server.config.PoolRow) (a₁ a₂ : U32) (base i p₁ p₂ r : Nat)
    (h1 : findAt pools a₁ base i = some (p₁, r))
    (h2 : findAt pools a₂ base i = some (p₂, r)) : a₁ = a₂ := by
  induction pools generalizing base i with
  | nil => simp [findAt] at h1
  | cons q rest ih =>
    simp only [findAt] at h1 h2
    by_cases ho : q.first.val ≤ q.last.val
    · simp only [ho, ↓reduceIte] at h1 h2
      by_cases ha1 : q.first.val ≤ a₁.val ∧ a₁.val ≤ q.last.val
      · simp only [ha1.1, ha1.2, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
        by_cases ha2 : q.first.val ≤ a₂.val ∧ a₂.val ≤ q.last.val
        · simp only [ha2.1, ha2.2, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
          exact UScalar.eq_of_val_eq (by omega)
        · simp only [ha2, ↓reduceIte] at h2
          have ⟨_, _, h3, _⟩ := findAt_bounds rest a₂ _ _ _ _ h2
          omega
      · simp only [ha1, ↓reduceIte] at h1
        by_cases ha2 : q.first.val ≤ a₂.val ∧ a₂.val ≤ q.last.val
        · simp only [ha2.1, ha2.2, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
          have ⟨_, _, h3, _⟩ := findAt_bounds rest a₁ _ _ _ _ h1
          omega
        · simp only [ha2, ↓reduceIte] at h2
          exact ih _ _ h1 h2
    · simp only [ho, ↓reduceIte] at h1 h2
      exact ih _ _ h1 h2

private theorem findAt_of_skip (pools : List server.config.PoolRow) (a : U32) (base idx : Nat)
    (hskip : ∀ k (hk : k < pools.length),
      ¬ ((pools[k]'hk).first.val ≤ a.val ∧ a.val ≤ (pools[k]'hk).last.val)) :
    findAt pools a base idx = none := by
  induction pools generalizing base idx with
  | nil => rfl
  | cons p ps ih =>
    have hp := hskip 0 (by simp)
    simp only [List.getElem_cons_zero] at hp
    simp only [findAt]
    by_cases ho : p.first.val ≤ p.last.val
    · rw [ite_eq_left ho, ite_eq_right hp]
      exact ih _ _ (fun k hk => hskip (k + 1) (by simpa using hk))
    · rw [ite_eq_right ho]
      exact ih _ _ (fun k hk => hskip (k + 1) (by simpa using hk))

private theorem findAt_of_hit (pools : List server.config.PoolRow) (a : U32) (base idx m : Nat)
    (hm : m < pools.length)
    (hbef : ∀ k (hk : k < m),
      ¬ ((pools[k]'(by omega)).first.val ≤ a.val ∧ a.val ≤ (pools[k]'(by omega)).last.val))
    (hhit : (pools[m]'hm).first.val ≤ a.val ∧ a.val ≤ (pools[m]'hm).last.val) :
    findAt pools a base idx =
      some (idx + m, base + poolSum (pools.take m) + (a.val - (pools[m]'hm).first.val)) := by
  induction pools generalizing base idx m with
  | nil => simp at hm
  | cons p ps ih =>
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at hhit
      have ho : p.first.val ≤ p.last.val := by omega
      simp only [findAt, ho, hhit.1, hhit.2, and_self, ↓reduceIte, List.take_zero, poolSum,
        List.map_nil, List.sum_nil, List.getElem_cons_zero, Nat.add_zero]
    | succ m =>
      have hp := hbef 0 (by omega)
      simp only [List.getElem_cons_zero] at hp
      simp only [List.getElem_cons_succ] at hhit
      simp only [findAt, List.take_succ_cons, poolSum, List.map_cons, List.sum_cons,
        List.getElem_cons_succ]
      by_cases ho : p.first.val ≤ p.last.val
      · have hps := ih (base + (p.last.val + 1 - p.first.val)) (idx + 1) m (by simpa using hm)
          (fun k hk => hbef (k + 1) (by omega)) hhit
        simp only [ho, ↓reduceIte, hp, hps, poolSum]
        congr 2 <;> omega
      · have hps := ih base (idx + 1) m (by simpa using hm)
          (fun k hk => hbef (k + 1) (by omega)) hhit
        simp only [ho, ↓reduceIte, hps, poolSum]
        congr 2 <;> omega

/-- `find` returns when `poolSum pools ≤ Usize.max`, agrees with `findAt`, and
places any found `(pool, row)` inside `pools.length` and `poolSum pools`. -/
theorem find_spec (pools : Slice server.config.PoolRow) (a : U32)
    (hsum : poolSum pools.val ≤ Usize.max) :
    ∃ res, server.places.find pools a = ok res ∧
      (∀ f, res = some f → f.pool.val < pools.val.length ∧ f.row.val < poolSum pools.val) ∧
      (match res, findAt pools.val a 0 0 with
       | none, none => True
       | some f, some (p, r) => f.pool.val = p ∧ f.row.val = r
       | _, _ => False) := by
  obtain ⟨res, hloop⟩ := Loop.LoopFirst.exists_of_step
    (n := Slice.len pools) (Skip := FindSkip pools a) (Hit := FindHit pools a hsum)
    (dflt := none) (start := 0#usize)
    (fun j _ hjlt => by
      have hilt : j.val < pools.val.length := by simp only [Slice.len_val, Slice.length] at hjlt; exact hjlt
      set p := pools.val[j.val]'hilt
      have hp := index_ok pools j hilt
      by_cases hin : p.first.val ≤ a.val ∧ a.val ≤ p.last.val
      · have ho : p.first.val ≤ p.last.val := by omega
        have hbase := poolBase_val pools j.val hsum
        have hsum_step : poolSum (pools.val.take (j.val + 1)) ≤ poolSum pools.val :=
          poolSum_take_le pools.val (j.val + 1)
        have hts := poolSum_take_succ pools.val j.val hilt
        have hrow_le : (poolBase pools j.val hsum).val + (a.val - p.first.val) ≤ Usize.max := by
          simp only [p, ho, ↓reduceIte] at hts
          dsimp only [p] at hin ho ⊢
          omega
        set row : Usize := UScalar.ofNatCore
          ((poolBase pools j.val hsum).val + (a.val - p.first.val)) (by scalar_tac)
        exact Or.inr ⟨some { pool := j, row := row }, .hit hp hin (UScalar.ofNatCore_val_eq _)⟩
      · exact Or.inl (.skip hp hin))
  refine ⟨res, (find_effect pools a hsum res).2 hloop, ?_⟩
  match hloop with
  | .none (all := hall) =>
    have hfa : findAt pools.val a 0 0 = none := findAt_of_skip pools.val a 0 0 (fun k hk => by
      have hmax := pools.property
      set ku : Usize := UScalar.ofNatCore k (by scalar_tac)
      have hkv : ku.val = k := UScalar.ofNatCore_val_eq _
      have hsk := hall ku (by simp) (by simp only [Slice.len_val, Slice.length, hkv]; exact hk)
      match hsk with
      | .skip (read := hread) (out_of_range := hout) =>
        have hp_eq := Library.ok_inj (hread.symm.trans (index_ok pools ku (by omega)))
        subst hp_eq
        simpa [hkv] using hout)
    exact ⟨fun _ h => (by cases h), by rw [hfa]; trivial⟩
  | .hit (i := idx) (below := hbl) (before := hbef) (at_i := hat) .. =>
    match hat with
    | .hit (read := hread) (in_range := hin) (row_val := hrv) =>
      have hilt : idx.val < pools.val.length := by
        simp only [Slice.len_val, Slice.length] at hbl; exact hbl
      have hp_eq := Library.ok_inj (hread.symm.trans (index_ok pools idx hilt))
      subst hp_eq
      have hbase := poolBase_val pools idx.val hsum
      have ho : (pools.val[idx.val]'hilt).first.val ≤ (pools.val[idx.val]'hilt).last.val := by omega
      have hsum_step := poolSum_take_le pools.val (idx.val + 1)
      have hts := poolSum_take_succ pools.val idx.val hilt
      simp only [ho, ↓reduceIte] at hts
      have hfa := findAt_of_hit pools.val a 0 0 idx.val hilt (fun k hk => by
        have hmax := pools.property
        set ku : Usize := UScalar.ofNatCore k (by scalar_tac)
        have hkv : ku.val = k := UScalar.ofNatCore_val_eq _
        have hsk := hbef ku (by simp) (by rw [hkv]; exact hk)
        match hsk with
        | .skip (read := hr') (out_of_range := hout) =>
          have hp_eq' := Library.ok_inj (hr'.symm.trans (index_ok pools ku (by omega)))
          subst hp_eq'
          simpa [hkv] using hout) hin
      refine ⟨fun f hf => ?_, ?_⟩
      · cases hf
        exact ⟨hilt, by dsimp only; omega⟩
      · rw [hfa]
        exact ⟨by simp, by dsimp only; omega⟩

/-- Two addresses that map to the same row are equal. -/
theorem find_row_inj (pools : Slice server.config.PoolRow) (a₁ a₂ : U32)
    (f₁ f₂ : server.places.Found) (hsum : poolSum pools.val ≤ Usize.max)
    (h1 : server.places.find pools a₁ = ok (some f₁))
    (h2 : server.places.find pools a₂ = ok (some f₂))
    (hrow : f₁.row = f₂.row) : a₁ = a₂ := by
  obtain ⟨r1, hr1, _, hm1⟩ := find_spec pools a₁ hsum
  obtain ⟨r2, hr2, _, hm2⟩ := find_spec pools a₂ hsum
  rw [h1] at hr1; cases Library.ok_inj hr1
  rw [h2] at hr2; cases Library.ok_inj hr2
  cases hfa1 : findAt pools.val a₁ 0 0 with
  | none => simp [hfa1] at hm1
  | some pr1 =>
    cases hfa2 : findAt pools.val a₂ 0 0 with
    | none => simp [hfa2] at hm2
    | some pr2 =>
      rw [hfa1] at hm1; rw [hfa2] at hm2
      have hreq : pr1.2 = pr2.2 := by have := congrArg UScalar.val hrow; omega
      exact findAt_row_inj pools.val a₁ a₂ 0 0 pr1.1 pr2.1 pr1.2 hfa1 (hreq ▸ hfa2)

/-! ## `note` and `mark` preservation -/

/-- `note` returns whenever `poolSum pools ≤ pl.length` and `BumpOk` holds on
any matching row, preserving length and links and updating only `a`'s row. -/
theorem note_spec (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (a : U32) (m : server.places.Mark)
    (hsum : poolSum pools.val ≤ pl.val.length)
    (hbump : ∀ f, server.places.find pools a = ok (some f) →
      ∀ (hr : f.row.val < pl.val.length), BumpOk (pl.val[f.row.val]'hr) m) :
    ∃ pl', server.places.note pl pools a m = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).prev = (pl.val[j]'(by omega)).prev ∧
        (pl'.val[j]'hj).next = (pl.val[j]'(by omega)).next) ∧
      (∀ (a' : U32) (f' : server.places.Found), server.places.find pools a' = ok (some f') →
        ∀ (hr' : f'.row.val < pl'.val.length),
          (a' ≠ a →
            (pl'.val[f'.row.val]'hr').live = (pl.val[f'.row.val]'(by omega)).live ∧
            (pl'.val[f'.row.val]'hr').recorded = (pl.val[f'.row.val]'(by omega)).recorded) ∧
          (a' = a →
            (pl'.val[f'.row.val]'hr').live.val =
              bumpLive (pl.val[f'.row.val]'(by omega)).live.val m ∧
            (pl'.val[f'.row.val]'hr').recorded.val =
              bumpRecorded (pl.val[f'.row.val]'(by omega)).recorded.val m)) := by
  have hsum_le : poolSum pools.val ≤ Usize.max := le_trans hsum pl.property
  obtain ⟨res, hfind, hfb, -⟩ := find_spec pools a hsum_le
  cases res with
  | none =>
    refine ⟨pl, (note_effect pl pools a m pl).2 (.absent hfind), rfl,
      fun _ _ => ⟨rfl, rfl⟩, fun a' f' hf' _ => ⟨fun _ => ⟨rfl, rfl⟩, fun ha => ?_⟩⟩
    subst ha
    rw [hfind] at hf'; cases Library.ok_inj hf'
  | some f =>
    have hrb : f.row.val < pl.val.length := lt_of_lt_of_le (hfb f rfl).2 hsum
    obtain ⟨pl', hbp, hl', hlk', hne', heq'⟩ := bump_spec pl f.row m hrb (hbump f hfind hrb)
    refine ⟨pl', (note_effect pl pools a m pl').2 (.bumped hfind hbp), hl', hlk',
      fun a' f' hf' hr' => ⟨fun hne => ?_, fun ha => ?_⟩⟩
    · have hrowne : f'.row.val ≠ f.row.val := fun heq =>
        hne (find_row_inj pools a' a f' f hsum_le hf' hfind (UScalar.eq_of_val_eq heq))
      exact hne' f'.row.val hr' hrowne
    · subst ha
      rw [hfind] at hf'
      cases Option.some.inj (Library.ok_inj hf')
      exact heq' hr'

/-- `mark` returns whenever `poolSum pools ≤ heads`, `heads + 2 * pools.length ≤ pl.length`,
link closure holds on `P`, and `BumpOk` holds on any matching row. -/
theorem mark_spec {P : Nat → Prop} (pl : Slice server.places.Place)
    (pools : Slice server.config.PoolRow) (heads : Usize) (a : U32) (m : server.places.Mark)
    (hsum : poolSum pools.val ≤ heads.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum pools.val ∨ (heads.val ≤ j ∧ j < heads.val + 2 * pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val)
    (hbump : ∀ f, server.places.find pools a = ok (some f) →
      ∀ (hr : f.row.val < pl.val.length), BumpOk (pl.val[f.row.val]'hr) m) :
    ∃ pl', server.places.mark pl pools heads a m = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ (a' : U32) (f' : server.places.Found), server.places.find pools a' = ok (some f') →
        ∀ (hr' : f'.row.val < pl'.val.length),
          (a' ≠ a →
            (pl'.val[f'.row.val]'hr').live = (pl.val[f'.row.val]'(by omega)).live ∧
            (pl'.val[f'.row.val]'hr').recorded = (pl.val[f'.row.val]'(by omega)).recorded) ∧
          (a' = a →
            (pl'.val[f'.row.val]'hr').live.val =
              bumpLive (pl.val[f'.row.val]'(by omega)).live.val m ∧
            (pl'.val[f'.row.val]'hr').recorded.val =
              bumpRecorded (pl.val[f'.row.val]'(by omega)).recorded.val m)) := by
  have hsum_le : poolSum pools.val ≤ Usize.max := le_trans (by omega) pl.property
  obtain ⟨res, hfind, hfb, -⟩ := find_spec pools a hsum_le
  cases res with
  | none =>
    refine ⟨pl, (mark_effect pl pools heads a m pl).2 (.absent hfind), rfl,
      hlinks, fun a' f' hf' _ => ⟨fun _ => ⟨rfl, rfl⟩, fun ha => ?_⟩⟩
    subst ha
    rw [hfind] at hf'; cases Library.ok_inj hf'
  | some f =>
    have ⟨hfp, hfr⟩ := hfb f rfl
    have hrb : f.row.val < pl.val.length := by omega
    obtain ⟨pl1, hbp, hl1, hlk1, hne1, heq1⟩ := bump_spec pl f.row m hrb (hbump f hfind hrb)
    have hbound1 : ∀ j, P j → j < pl1.val.length := by
      intro j hj
      rw [hl1]
      rcases (hP j).1 hj with h | ⟨_, h⟩ <;> omega
    have hlinks1 : ∀ j (hj : j < pl1.val.length), P j →
        P (pl1.val[j]'hj).prev.val ∧ P (pl1.val[j]'hj).next.val := by
      intro j hj hpj
      have ⟨hp1, hn1⟩ := hlk1 j hj
      rw [hp1, hn1]
      exact hlinks j (by omega) hpj
    obtain ⟨pl2, hst, hl2, hlk2, hc2⟩ := settle_spec pl1 heads f hbound1
      ((hP _).2 (Or.inl hfr))
      ((hP _).2 (Or.inr ⟨by omega, by omega⟩))
      ((hP _).2 (Or.inr ⟨by omega, by omega⟩))
      hlinks1
    refine ⟨pl2, (mark_effect pl pools heads a m pl2).2 (.marked hfind hbp hst),
      hl2.trans hl1, hlk2, fun a' f' hf' hr' => ?_⟩
    have hc := hc2 f'.row.val hr'
    constructor
    · intro hne
      have hrowne : f'.row.val ≠ f.row.val := fun heq =>
        hne (find_row_inj pools a' a f' f hsum_le hf' hfind (UScalar.eq_of_val_eq heq))
      have hb := hne1 f'.row.val (by omega) hrowne
      exact ⟨hc.1.trans hb.1, hc.2.trans hb.2⟩
    · intro ha
      subst ha
      rw [hfind] at hf'
      cases Option.some.inj (Library.ok_inj hf')
      have hb := heq1 (by omega)
      exact ⟨by rw [hc.1]; exact hb.1, by rw [hc.2]; exact hb.2⟩

/-! ## `reset` and `link_all` preservation -/

/-- Row `j` is self-linked with zero `live` and `recorded` counters. -/
def RowCleared (pl : List server.places.Place) (j : Nat) : Prop :=
  ∀ (hj : j < pl.length),
    (pl[j]'hj).prev.val = j ∧ (pl[j]'hj).next.val = j ∧
    (pl[j]'hj).live.val = 0 ∧ (pl[j]'hj).recorded.val = 0

private theorem clear_rowCleared (pl : Slice server.places.Place) (i : Usize) (a : U32) :
    (pl.set i (clearedPlace i a)).val.length = pl.val.length ∧
    RowCleared (pl.set i (clearedPlace i a)).val i.val ∧
    ∀ j, j ≠ i.val → RowCleared pl.val j → RowCleared (pl.set i (clearedPlace i a)).val j := by
  refine ⟨by simp [Slice.set_val_eq], ?_, ?_⟩
  · intro hj
    simp only [Slice.set_val_eq]
    rw [List.getElem_set_self]
    simp [clearedPlace]
  · intro j hne hr hj
    simp only [Slice.set_val_eq]
    rw [List.getElem_set_ne (Ne.symm hne)]
    exact hr (by simpa [Slice.set_val_eq] using hj)

private theorem reset_addr_fold_exists (base : Usize) (first last : U32)
    (hle : first.val ≤ last.val) (pl : Slice server.places.Place) :
    let span : Usize := UScalar.ofNatCore (last.val - first.val) (by
      have hl := last.hBounds; simp only [UScalarTy.numBits] at hl; scalar_tac)
    base.val + span.val ≤ pl.val.length →
    ∃ pl',
      Loop.LoopFold span (ResetAddrStep base first) 0#usize pl pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j, base.val ≤ j → j < base.val + span.val → RowCleared pl'.val j) ∧
      (∀ j, (j < base.val ∨ base.val + span.val ≤ j) →
        RowCleared pl.val j → RowCleared pl'.val j) := by
  intro span hlen
  have hspan : span.val = last.val - first.val := UScalar.ofNatCore_val_eq _
  obtain ⟨pl', hfold, hl', hdone, hkeep⟩ := Loop.LoopFold.exists_of_invariant
    (n := span) (Step := ResetAddrStep base first)
    (Inv := fun off cur =>
      off.val ≤ span.val ∧
      cur.val.length = pl.val.length ∧
      (∀ j, base.val ≤ j → j < base.val + off.val → RowCleared cur.val j) ∧
      (∀ j, (j < base.val ∨ base.val + span.val ≤ j) →
        RowCleared pl.val j → RowCleared cur.val j))
    (Post := fun cur =>
      cur.val.length = pl.val.length ∧
      (∀ j, base.val ≤ j → j < base.val + span.val → RowCleared cur.val j) ∧
      (∀ j, (j < base.val ∨ base.val + span.val ≤ j) →
        RowCleared pl.val j → RowCleared cur.val j))
    (i := 0#usize) (s := pl)
    ⟨by simp, rfl, fun _ _ h2 => by simp at h2; omega, fun _ _ h => h⟩
    (fun off off1 cur hlt hoff1 ⟨hoff, hclen, hprev, hkeep⟩ => by
      have hoff1v : off1.val = off.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next off span hlt
        rw [hz] at hoff1; cases Library.ok_inj hoff1; exact hzv
      have hpl_le : cur.val.length ≤ Usize.max := cur.property
      obtain ⟨idx, hidx, hidxv⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := base) (y := off) (by scalar_tac))
      have hidxb : idx.val < cur.val.length := by omega
      set a : U32 := UScalar.ofNatCore (first.val + off.val) (by
        have hl := last.hBounds; omega)
      have hav : a.val = first.val + off.val := UScalar.ofNatCore_val_eq _
      have hcl := clear_eq cur idx a hidxb
      set cur1 := cur.set idx (clearedPlace idx a)
      obtain ⟨hl1, hrc1, hpres1⟩ := clear_rowCleared cur idx a
      refine ⟨cur1, .cleared hav hidx hcl, by omega, hl1.trans hclen, ?_, ?_⟩
      · intro j h1 h2
        by_cases hj : j = idx.val
        · subst hj; exact hrc1
        · exact hpres1 j hj (hprev j h1 (by omega))
      · intro j hout hr
        exact hpres1 j (by omega) (hkeep j hout hr))
    (fun off cur hge ⟨hoff, hclen, hprev, hkeep⟩ =>
      ⟨hclen, fun j h1 h2 => hprev j h1 (by omega), hkeep⟩)
  exact ⟨pl', hfold, hl', hdone, hkeep⟩

private theorem reset_pool_fold_exists (pools : Slice server.config.PoolRow) (heads : Usize)
    (hsum : poolSum pools.val ≤ Usize.max) (pl : Slice server.places.Place)
    (hsh : poolSum pools.val ≤ heads.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.val.length) :
    ∃ pl',
      Loop.LoopFold (Slice.len pools) (ResetPoolStep pools heads hsum) 0#usize pl pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j, j < poolSum pools.val ∨
          (heads.val ≤ j ∧ j < heads.val + 2 * pools.val.length) → RowCleared pl'.val j) := by
  obtain ⟨pl', hfold, hl', hdone⟩ := Loop.LoopFold.exists_of_invariant
    (n := Slice.len pools) (Step := ResetPoolStep pools heads hsum)
    (Inv := fun i cur =>
      i.val ≤ pools.val.length ∧
      cur.val.length = pl.val.length ∧
      (∀ j, j < (poolBase pools i.val hsum).val ∨
          (heads.val ≤ j ∧ j < heads.val + 2 * i.val) → RowCleared cur.val j))
    (Post := fun cur =>
      cur.val.length = pl.val.length ∧
      (∀ j, j < poolSum pools.val ∨
          (heads.val ≤ j ∧ j < heads.val + 2 * pools.val.length) → RowCleared cur.val j))
    (i := 0#usize) (s := pl)
    ⟨by simp, rfl, fun j hj => by
      have h0 : (poolBase pools (0#usize).val hsum).val = 0 := by rw [poolBase_val]; simp [poolSum]
      have h0v : (0#usize).val = 0 := rfl
      rw [h0, h0v] at hj
      omega⟩
    (fun i i1 cur hilt' hi1 ⟨hle, hclen, hprev⟩ => by
      have hilt : i.val < pools.val.length := by
        simp only [Slice.len_val, Slice.length] at hilt'; exact hilt'
      have hi1v : i1.val = i.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next i (Slice.len pools) hilt'
        rw [hz] at hi1; cases Library.ok_inj hi1; exact hzv
      have hp := index_ok pools i hilt
      set p := pools.val[i.val]'hilt
      have hpl_le : cur.val.length ≤ Usize.max := cur.property
      have hbase := poolBase_val pools i.val hsum
      have hts := poolSum_take_succ pools.val i.val hilt
      have hst_le : poolSum (pools.val.take (i.val + 1)) ≤ poolSum pools.val :=
        poolSum_take_le pools.val (i.val + 1)
      have hfh_le : heads.val + 2 * i.val ≤ Usize.max := by omega
      have hfh := fresh_head_eq heads i hfh_le
      set h0 := freshHead heads i hfh_le
      have hh0v : h0.val = heads.val + 2 * i.val := freshHead_val heads i hfh_le
      obtain ⟨h1, hh1, hh1v⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := h0) (y := 1#usize) (by scalar_tac))
      have hh1v' : h1.val = heads.val + 2 * i.val + 1 := by simp [hh0v] at hh1v; omega
      have hbase1 := poolBase_val pools i1.val hsum
      by_cases ho : p.first.val ≤ p.last.val
      · set span : Usize := UScalar.ofNatCore (p.last.val - p.first.val) (by
          have hl := p.last.hBounds; simp only [UScalarTy.numBits] at hl; scalar_tac)
        have hspan : span.val = p.last.val - p.first.val := UScalar.ofNatCore_val_eq _
        simp only [p, ho, ↓reduceIte] at hts
        have hblen : (poolBase pools i.val hsum).val + span.val ≤ cur.val.length := by
          dsimp only [p] at ho hspan; omega
        obtain ⟨pl1, hpref, hl1, hdone1, hkeep1⟩ :=
          reset_addr_fold_exists (poolBase pools i.val hsum) p.first p.last ho cur hblen
        simp only [UScalar.ofNatCore_val_eq] at hdone1 hkeep1
        set lastIdx : Usize := UScalar.ofNatCore
          ((poolBase pools i.val hsum).val + (p.last.val - p.first.val)) (by
            dsimp only [p] at ho hspan; scalar_tac)
        have hlastv : lastIdx.val = (poolBase pools i.val hsum).val + (p.last.val - p.first.val) :=
          UScalar.ofNatCore_val_eq _
        have hlastb : lastIdx.val < pl1.val.length := by
          dsimp only [p] at ho hspan hlastv; omega
        have hcl2 := clear_eq pl1 lastIdx p.last hlastb
        set pl2 := pl1.set lastIdx (clearedPlace lastIdx p.last)
        obtain ⟨hl2, hrc2, hpres2⟩ := clear_rowCleared pl1 lastIdx p.last
        have hl2' : pl2.val.length = pl1.val.length := hl2
        have hh0b : h0.val < pl2.val.length := by omega
        have hcl3 := clear_eq pl2 h0 0#u32 hh0b
        set pl3 := pl2.set h0 (clearedPlace h0 0#u32)
        obtain ⟨hl3, hrc3, hpres3⟩ := clear_rowCleared pl2 h0 0#u32
        have hl3' : pl3.val.length = pl2.val.length := hl3
        have hh1b : h1.val < pl3.val.length := by omega
        have hcl4 := clear_eq pl3 h1 0#u32 hh1b
        set pl4 := pl3.set h1 (clearedPlace h1 0#u32)
        obtain ⟨hl4, hrc4, hpres4⟩ := clear_rowCleared pl3 h1 0#u32
        have hl4' : pl4.val.length = pl3.val.length := hl4
        refine ⟨pl4, .non_empty hp ho hpref hlastv hcl2 hfh hcl3 hh1 hcl4,
          by omega, hl4'.trans (hl3'.trans (hl2'.trans (hl1.trans hclen))), ?_⟩
        intro j hj
        by_cases hj1 : j = h1.val
        · subst hj1; exact hrc4
        apply hpres4 j hj1
        by_cases hj0 : j = h0.val
        · subst hj0; exact hrc3
        apply hpres3 j hj0
        by_cases hjl : j = lastIdx.val
        · subst hjl; exact hrc2
        apply hpres2 j hjl
        rcases hj with hlow | ⟨hge, hhi⟩
        · by_cases hltb : j < (poolBase pools i.val hsum).val
          · exact hkeep1 j (Or.inl hltb) (hprev j (Or.inl hltb))
          · exact hdone1 j (by omega)
              (by rw [hbase1, hi1v, hts] at hlow; dsimp only [p] at ho hspan hlastv ⊢; omega)
        · exact hkeep1 j (Or.inr (by dsimp only [p] at ho hspan ⊢; omega))
            (hprev j (Or.inr ⟨hge, by omega⟩))
      · simp only [p, ho, ↓reduceIte, Nat.add_zero] at hts
        have hh0b : h0.val < cur.val.length := by omega
        have hcl1 := clear_eq cur h0 0#u32 hh0b
        set pl1 := cur.set h0 (clearedPlace h0 0#u32)
        obtain ⟨hl1, hrc1, hpres1⟩ := clear_rowCleared cur h0 0#u32
        have hl1' : pl1.val.length = cur.val.length := hl1
        have hh1b : h1.val < pl1.val.length := by omega
        have hcl2 := clear_eq pl1 h1 0#u32 hh1b
        set pl2 := pl1.set h1 (clearedPlace h1 0#u32)
        obtain ⟨hl2, hrc2, hpres2⟩ := clear_rowCleared pl1 h1 0#u32
        have hl2' : pl2.val.length = pl1.val.length := hl2
        refine ⟨pl2, .empty hp ho hfh hcl1 hh1 hcl2,
          by omega, hl2'.trans (hl1'.trans hclen), ?_⟩
        intro j hj
        by_cases hj1 : j = h1.val
        · subst hj1; exact hrc2
        apply hpres2 j hj1
        by_cases hj0 : j = h0.val
        · subst hj0; exact hrc1
        apply hpres1 j hj0
        rcases hj with hlow | ⟨hge, hhi⟩
        · exact hprev j (Or.inl (by rw [hbase1, hi1v, hts] at hlow; omega))
        · exact hprev j (Or.inr ⟨hge, by omega⟩))
    (fun i cur hge ⟨hle, hclen, hprev⟩ => by
      have hieq : i.val = pools.val.length := by
        simp only [Slice.len_val, Slice.length] at hge; omega
      have hbase : (poolBase pools i.val hsum).val = poolSum pools.val := by
        rw [poolBase_val, hieq, List.take_length]
      exact ⟨hclen, fun j hj => by apply hprev j; rwa [hbase, hieq]⟩)
  exact ⟨pl', hfold, hl', hdone⟩

/-- `reset` returns and clears every pool row and every pool head row. -/
theorem reset_spec (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (heads : Usize)
    (hsum : poolSum pools.val ≤ heads.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.val.length) :
    ∃ pl', server.places.reset pl pools heads = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j, j < poolSum pools.val ∨ (heads.val ≤ j ∧ j < heads.val + 2 * pools.val.length) →
        RowCleared pl'.val j) := by
  have hsum_le : poolSum pools.val ≤ Usize.max := le_trans (by omega) pl.property
  obtain ⟨pl', hfold, hl', hdone⟩ := reset_pool_fold_exists pools heads hsum_le pl hsum hlen
  exact ⟨pl', (reset_effect pl pools heads hsum_le pl').2 hfold, hl', hdone⟩

private theorem link_row_fold_exists {P : Nat → Prop} (heads base pool count : Usize)
    (hhead0 : P (heads.val + 2 * pool.val))
    (hhead1 : P (heads.val + 2 * pool.val + 1))
    (hrows : ∀ j, base.val ≤ j → j < base.val + count.val → P j)
    (pl : Slice server.places.Place)
    (hbound : ∀ j, P j → j < pl.val.length)
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ pl',
      Loop.LoopFold count (LinkRowStep heads base pool) 0#usize pl pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
  let Q : Slice server.places.Place → Prop := fun cur =>
    ∃ (_hl : cur.val.length = pl.val.length),
    (∀ j (hj : j < cur.val.length), P j →
      P (cur.val[j]'hj).prev.val ∧ P (cur.val[j]'hj).next.val) ∧
    (∀ j (hj : j < cur.val.length),
      (cur.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
      (cur.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded)
  obtain ⟨pl', hfold, hl', hlk', hc'⟩ := Loop.LoopFold.exists_of_invariant
    (n := count) (Step := LinkRowStep heads base pool)
    (Inv := fun _ cur => Q cur) (Post := Q)
    (i := 0#usize) (s := pl)
    ⟨rfl, hlinks, fun _ _ => ⟨rfl, rfl⟩⟩
    (fun row _ cur hlt _ ⟨hclen, hclk, hcc⟩ => by
      have hpl_le : cur.val.length ≤ Usize.max := cur.property
      have hidx_p : P (base.val + row.val) := hrows _ (by omega) (by omega)
      have hidx_b : base.val + row.val < cur.val.length := by rw [hclen]; exact hbound _ hidx_p
      obtain ⟨idx, hidx, hidxv⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := base) (y := row) (by scalar_tac))
      obtain ⟨cur1, hst, hl1, hlk1, hc1⟩ := settle_spec cur heads { pool := pool, row := idx }
        (fun j hj => by rw [hclen]; exact hbound j hj) (by rw [hidxv]; exact hidx_p)
        hhead0 hhead1 hclk
      refine ⟨cur1, .settled hidx hst, hl1.trans hclen, hlk1, fun j hj => ?_⟩
      have c1 := hc1 j hj
      have c0 := hcc j (by omega)
      exact ⟨c1.1.trans c0.1, c1.2.trans c0.2⟩)
    (fun _ _ _ h => h)
  exact ⟨pl', hfold, hl', hlk', hc'⟩

private theorem link_pool_fold_exists {P : Nat → Prop} (pools : Slice server.config.PoolRow)
    (heads : Usize) (hsum : poolSum pools.val ≤ Usize.max)
    (hsh : poolSum pools.val ≤ heads.val)
    (hP : ∀ j, P j ↔ j < poolSum pools.val ∨ (heads.val ≤ j ∧ j < heads.val + 2 * pools.val.length))
    (pl : Slice server.places.Place)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.val.length)
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ pl',
      Loop.LoopFold (Slice.len pools) (LinkPoolStep pools heads hsum) 0#usize pl pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
  let Q : Slice server.places.Place → Prop := fun cur =>
    ∃ (_hl : cur.val.length = pl.val.length),
    (∀ j (hj : j < cur.val.length), P j →
      P (cur.val[j]'hj).prev.val ∧ P (cur.val[j]'hj).next.val) ∧
    (∀ j (hj : j < cur.val.length),
      (cur.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
      (cur.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded)
  obtain ⟨pl', hfold, hl', hlk', hc'⟩ := Loop.LoopFold.exists_of_invariant
    (n := Slice.len pools) (Step := LinkPoolStep pools heads hsum)
    (Inv := fun _ cur => Q cur) (Post := Q)
    (i := 0#usize) (s := pl)
    ⟨rfl, hlinks, fun _ _ => ⟨rfl, rfl⟩⟩
    (fun i _ cur hilt' _ ⟨hclen, hclk, hcc⟩ => by
      have hilt : i.val < pools.val.length := by
        simp only [Slice.len_val, Slice.length] at hilt'; exact hilt'
      have hp := index_ok pools i hilt
      set p := pools.val[i.val]'hilt
      have hbase := poolBase_val pools i.val hsum
      have hts := poolSum_take_succ pools.val i.val hilt
      have hst_le : poolSum (pools.val.take (i.val + 1)) ≤ poolSum pools.val :=
        poolSum_take_le pools.val (i.val + 1)
      by_cases ho : p.first.val ≤ p.last.val
      · simp only [p, ho, ↓reduceIte] at hts
        set count : Usize := UScalar.ofNatCore (p.last.val - p.first.val + 1) (by
          dsimp only [p] at ho; scalar_tac)
        have hcv : count.val = p.last.val - p.first.val + 1 := UScalar.ofNatCore_val_eq _
        have hbound : ∀ j, P j → j < cur.val.length := fun j hj => by
          rcases (hP j).1 hj with h | ⟨_, h⟩ <;> omega
        obtain ⟨cur1, hrows, hl1, hlk1, hc1⟩ :=
          link_row_fold_exists heads (poolBase pools i.val hsum) i count
            ((hP _).2 (Or.inr ⟨by omega, by omega⟩))
            ((hP _).2 (Or.inr ⟨by omega, by omega⟩))
            (fun j _ h2 => (hP j).2 (Or.inl (by dsimp only [p] at ho hcv; omega)))
            cur hbound hclk
        refine ⟨cur1, .non_empty hp ho hcv hrows, hl1.trans hclen, hlk1, fun j hj => ?_⟩
        have c1 := hc1 j hj
        have c0 := hcc j (by omega)
        exact ⟨c1.1.trans c0.1, c1.2.trans c0.2⟩
      · exact ⟨cur, .empty hp ho, hclen, hclk, hcc⟩)
    (fun _ _ _ h => h)
  exact ⟨pl', hfold, hl', hlk', hc'⟩

/-- `link_all` returns and preserves link closure `P` and all counters. -/
theorem link_all_spec {P : Nat → Prop} (pl : Slice server.places.Place)
    (pools : Slice server.config.PoolRow) (heads : Usize)
    (hsum : poolSum pools.val ≤ heads.val)
    (hlen : heads.val + 2 * pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum pools.val ∨ (heads.val ≤ j ∧ j < heads.val + 2 * pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ pl', server.places.link_all pl pools heads = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).live = (pl.val[j]'(by omega)).live ∧
        (pl'.val[j]'hj).recorded = (pl.val[j]'(by omega)).recorded) := by
  have hsum_le : poolSum pools.val ≤ Usize.max := le_trans (by omega) pl.property
  obtain ⟨pl', hfold, hl', hlk', hc'⟩ :=
    link_pool_fold_exists pools heads hsum_le hsum hP pl hlen hlinks
  exact ⟨pl', (link_all_effect pl pools heads hsum_le pl').2 hfold, hl', hlk', hc'⟩

end DhcpServerPlaces
