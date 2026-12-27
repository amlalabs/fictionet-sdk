import FictionetEngineDhcp.Groups.server_places_Found
import DhcpEngine.Lemmas.Server.Lib
import Library

/-! # `places::settle`, the one place proofs read it

`settle places heads found`: computes the desired standing of `found.row`,
returns unchanged if it already matches, otherwise unlinks when currently
linked, appends to the new standing's list (if `Fresh` or `Reused`), and
writes the new standing.

Form: two outcomes (`same` / `moved`). `settle_effect` states a run as
`SettleRun` and is the only proof that unfolds `server.places.settle`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Step 1 of moving a row: keep `pl` if `cur = .Off`, else `unlink pl row`. -/
inductive SettleUnlink (pl : Slice server.places.Place) (row : Usize) :
    server.places.Standing → Slice server.places.Place → Prop
  | off : SettleUnlink pl row .Off pl
  | linked {st : server.places.Standing} {pl1 : Slice server.places.Place}
      (not_off : st ≠ .Off)
      (unlinked : server.places.unlink pl row = ok pl1) :
      SettleUnlink pl row st pl1

theorem SettleUnlink.det {pl : Slice server.places.Place} {row : Usize}
    {st : server.places.Standing} {a b : Slice server.places.Place}
    (ha : SettleUnlink pl row st a) (hb : SettleUnlink pl row st b) : a = b := by
  match ha, hb with
  | .off, .off => rfl
  | .off, .linked (not_off := h) .. => exact absurd rfl h
  | .linked (not_off := h) .., .off => exact absurd rfl h
  | .linked (unlinked := u1) .., .linked (unlinked := u2) .. =>
    exact Library.ok_inj (u1.symm.trans u2)

/-- Step 2 of moving a row: link `row` onto the list for `want`. -/
inductive SettleLink (pl1 : Slice server.places.Place) (head row : Usize) :
    server.places.Standing → Slice server.places.Place → Prop
  | off : SettleLink pl1 head row .Off pl1
  | fresh {pl2 : Slice server.places.Place}
      (appended : server.places.append pl1 head row = ok pl2) :
      SettleLink pl1 head row .Fresh pl2
  | reused {head1 : Usize} {pl2 : Slice server.places.Place}
      (next_head : head + 1#usize = ok head1)
      (appended : server.places.append pl1 head1 row = ok pl2) :
      SettleLink pl1 head row .Reused pl2

theorem SettleLink.det {pl1 : Slice server.places.Place} {head row : Usize}
    {want : server.places.Standing} {a b : Slice server.places.Place}
    (ha : SettleLink pl1 head row want a) (hb : SettleLink pl1 head row want b) : a = b := by
  match ha, hb with
  | .off, .off => rfl
  | .fresh (appended := a1) .., .fresh (appended := a2) .. =>
    exact Library.ok_inj (a1.symm.trans a2)
  | .reused (next_head := n1) (appended := a1) ..,
    .reused (next_head := n2) (appended := a2) .. =>
    cases Library.ok_inj (n1.symm.trans n2)
    exact Library.ok_inj (a1.symm.trans a2)

/-- A run of `places::settle`. -/
inductive SettleRun (pl : Slice server.places.Place) (heads : Usize)
    (found : server.places.Found) : Slice server.places.Place → Prop
  | same {p : server.places.Place} {want : server.places.Standing}
      (read : Slice.index_usize pl found.row = ok p)
      (standing : server.places.standing_of p = ok want)
      (eq_standing : server.places.same_standing want p.standing = ok true) :
      SettleRun pl heads found pl
  | moved {p p1 : server.places.Place} {want : server.places.Standing}
      {head : Usize} {pl1 pl2 r : Slice server.places.Place}
      {back : server.places.Place → Slice server.places.Place}
      (read : Slice.index_usize pl found.row = ok p)
      (standing : server.places.standing_of p = ok want)
      (ne_standing : server.places.same_standing want p.standing = ok false)
      (unlink_step : SettleUnlink pl found.row p.standing pl1)
      (head_idx : server.places.fresh_head heads found.pool = ok head)
      (link_step : SettleLink pl1 head found.row want pl2)
      (write : Slice.index_mut_usize pl2 found.row = ok (p1, back))
      (result : r = back { p1 with standing := want }) :
      SettleRun pl heads found r

theorem SettleRun.det {pl : Slice server.places.Place} {heads : Usize}
    {found : server.places.Found} {a b : Slice server.places.Place}
    (ha : SettleRun pl heads found a) (hb : SettleRun pl heads found b) : a = b := by
  match ha, hb with
  | .same .., .same .. => rfl
  | .same (read := r1) (standing := s1) (eq_standing := e1) ..,
    .moved (read := r2) (standing := s2) (ne_standing := e2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (s1.symm.trans s2)
    cases Library.ok_inj (e1.symm.trans e2)
  | .moved (read := r1) (standing := s1) (ne_standing := e1) ..,
    .same (read := r2) (standing := s2) (eq_standing := e2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (s1.symm.trans s2)
    cases Library.ok_inj (e1.symm.trans e2)
  | .moved (read := r1) (standing := s1) (unlink_step := u1) (head_idx := h1)
      (link_step := l1) (write := w1) (result := res1) ..,
    .moved (read := r2) (standing := s2) (unlink_step := u2) (head_idx := h2)
      (link_step := l2) (write := w2) (result := res2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (s1.symm.trans s2)
    cases u1.det u2
    cases Library.ok_inj (h1.symm.trans h2)
    cases l1.det l2
    obtain ⟨hp, hb'⟩ := Prod.mk.inj (Library.ok_inj (w1.symm.trans w2))
    subst hp hb'
    exact res1.trans res2.symm

private theorem settle_link_ok {pl1 pl2 : Slice server.places.Place} {head row : Usize}
    {want : server.places.Standing} (hl : SettleLink pl1 head row want pl2) :
    (match (generalizing := false) want with
      | .Off => ok pl1
      | .Fresh => server.places.append pl1 head row
      | .Reused => do
        let i ← head + 1#usize
        server.places.append pl1 i row) = ok pl2 := by
  match hl with
  | .off => rfl
  | .fresh (appended := ha) => exact ha
  | .reused (next_head := hh1) (appended := ha) => rw [hh1, bind_ok, ha]

/-- The effect lemma of `places::settle`. -/
theorem settle_effect (pl : Slice server.places.Place) (heads : Usize)
    (found : server.places.Found) (r : Slice server.places.Place) :
    server.places.settle pl heads found = ok r ↔ SettleRun pl heads found r := by
  unfold server.places.settle
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨want, hst, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨eqs, heqs, h⟩ := Library.bind_eq_ok.1 h
    cases eqs with
    | true =>
      simp only [↓reduceIte] at h
      cases Library.ok_inj h
      exact .same hp hst heqs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hunlink : ∃ pl1, SettleUnlink pl found.row p.standing pl1 ∧
          (do
            let head ← server.places.fresh_head heads found.pool
            let places2 ← match want with
              | .Off => ok pl1
              | .Fresh => server.places.append pl1 head found.row
              | .Reused => do
                let i ← head + 1#usize
                server.places.append pl1 i found.row
            let (p1, index_mut_back) ← Slice.index_mut_usize places2 found.row
            ok (index_mut_back { p1 with standing := want })) = ok r := by
        cases hps : p.standing with
        | Off =>
          rw [hps] at h
          simp only [bind_ok, ↓reduceIte] at h
          exact ⟨pl, .off, h⟩
        | Fresh =>
          rw [hps] at h
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨pl1, hu, h⟩ := Library.bind_eq_ok.1 h
          exact ⟨pl1, .linked (by intro h'; cases h') hu, h⟩
        | Reused =>
          rw [hps] at h
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨pl1, hu, h⟩ := Library.bind_eq_ok.1 h
          exact ⟨pl1, .linked (by intro h'; cases h') hu, h⟩
      obtain ⟨pl1, hu, h⟩ := hunlink
      obtain ⟨head, hfh, h⟩ := Library.bind_eq_ok.1 h
      have hlink : ∃ pl2, SettleLink pl1 head found.row want pl2 ∧
          (do
            let (p1, index_mut_back) ← Slice.index_mut_usize pl2 found.row
            ok (index_mut_back { p1 with standing := want })) = ok r := by
        cases want with
        | Off =>
          simp only [bind_ok] at h
          exact ⟨pl1, .off, h⟩
        | Fresh =>
          obtain ⟨pl2, ha, h⟩ := Library.bind_eq_ok.1 h
          exact ⟨pl2, .fresh ha, h⟩
        | Reused =>
          obtain ⟨pl2, hre, h⟩ := Library.bind_eq_ok.1 h
          obtain ⟨h1, hh1, ha⟩ := Library.bind_eq_ok.1 hre
          exact ⟨pl2, .reused hh1 ha, h⟩
      obtain ⟨pl2, hl, h⟩ := hlink
      obtain ⟨⟨p1, back⟩, hw, h⟩ := Library.bind_eq_ok.1 h
      cases Library.ok_inj h
      exact .moved hp hst heqs hu hfh hl hw rfl
  · intro hr
    match hr with
    | .same (read := hp) (standing := hst) (eq_standing := heqs) .. =>
      rw [hp, bind_ok, hst, bind_ok, heqs, bind_ok]
      simp only [↓reduceIte]
    | .moved (p := p) (p1 := p1) (want := want) (head := head) (pl1 := pl1) (pl2 := pl2)
        (back := back) (read := hp) (standing := hst) (ne_standing := heqs)
        (unlink_step := hu) (head_idx := hfh) (link_step := hl) (write := hw) (result := hres) .. =>
      subst hres
      rw [hp, bind_ok, hst, bind_ok, heqs, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := settle_link_ok hl
      have htail : (do
          let head' ← server.places.fresh_head heads found.pool
          let places2 ← match want with
            | .Off => ok pl1
            | .Fresh => server.places.append pl1 head' found.row
            | .Reused => do
              let i ← head' + 1#usize
              server.places.append pl1 i found.row
          let (p1, index_mut_back) ← Slice.index_mut_usize places2 found.row
          ok (index_mut_back { p1 with standing := want })) =
          ok (back { p1 with standing := want }) := by
        rw [hfh, bind_ok, h2, bind_ok, DhcpServerEffect.bind_pair _ _ _ _ hw]
      cases hps : p.standing with
      | Off =>
        rw [hps] at hu
        match hu with
        | .off =>
          simp only [bind_ok, ↓reduceIte]
          exact htail
        | .linked (not_off := hne) .. => exact absurd rfl hne
      | Fresh =>
        rw [hps] at hu
        match hu with
        | .linked (unlinked := hun) .. =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hun]
          exact htail
      | Reused =>
        rw [hps] at hu
        match hu with
        | .linked (unlinked := hun) .. =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hun]
          exact htail

end DhcpServerPlaces
