import LinkLayer.Inv.State.Memory

/-! # `unheld::Unheld`, the one place proofs read it

Link remembers when it last asked for a neighbor that lost its entry: eight of
them by address, and one time for all others. RFC 4861 section 7.3.3: "A node
MUST NOT send Neighbor Solicitations to the same neighbor more frequently than
once every RetransTimer milliseconds."

`lastAsked` is what the memory gives for a neighbor, `noted` the memory after a
neighbor lost its entry. Other proofs read only the lemmas at the end. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

/-! ## The order of two times -/

/-- `Never` is before every time. -/
def whenRank : When → Nat
  | .Never => 0
  | .At t => t.val + 1

theorem lt_whenRank {t : Nat} {w : When} : t < whenRank w ↔ ∃ u : U64, w = .At u ∧ t ≤ u.val := by
  cases w <;> simp [whenRank]

private theorem before_eq (a b : When) : unheld.before a b = ok (decide (whenRank a < whenRank b)) := by
  cases a <;> cases b <;> simp [unheld.before, whenRank]

private theorem latest (a b : When) :
    ∃ w, when_latest a b = ok w ∧ whenRank w = max (whenRank a) (whenRank b) := by
  refine ⟨_, when_latest_spec a b, ?_⟩
  cases a <;> cases b
  case At.At => dsimp only; split <;> simp only [whenRank] <;> omega
  all_goals simp [whenRank]

private theorem latest_cases {a b w : When} (run : when_latest a b = ok w) : w = a ∨ w = b := by
  rw [when_latest_spec, ok.injEq] at run
  subst run
  cases a <;> cases b <;> simp only [or_true, true_or]
  split <;> simp

/-! ## The two searches -/

private theorem read_place (u : unheld.Unheld) {i : Usize} (small : i.val < 8) :
    ∃ p, Array.index_usize u.places i = ok p ∧ u.places.val[i.val]? = some p := by
  have places8 : u.places.val.length = 8 := u.places.property
  obtain ⟨p, read, value⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec u.places i (by scalar_tac))
  exact ⟨p, read, by rw [List.getElem?_eq_getElem (by omega), value]⟩

private theorem place_run (u : unheld.Unheld) (address : U128) :
    ∀ (k : Nat) («at» : Usize), 8 - at.val = k → at.val ≤ 8 →
      (∀ j < at.val, ∀ p, u.places.val[j]? = some p → p.address ≠ address) →
      ∃ i : Usize, unheld.Unheld.place_loop u address «at» = ok i ∧
        (∀ j < i.val, ∀ p, u.places.val[j]? = some p → p.address ≠ address) ∧
        ((i.val = 8) ∨ (i.val < 8 ∧ ∃ p, u.places.val[i.val]? = some p ∧ p.address = address)) := by
  intro k
  induction k with
  | zero =>
    intro «at» left_ bound before
    have done : ¬ «at» < 8#usize := by scalar_tac
    refine ⟨8#usize, ?_, fun j small => before j (by scalar_tac), .inl rfl⟩
    rw [unheld.Unheld.place_loop]
    simp [unheld.PLACES, done]
  | succ k ih =>
    intro «at» left_ bound before
    have more : «at» < 8#usize := by scalar_tac
    obtain ⟨p, read, found⟩ := read_place u (i := «at») (by omega)
    rw [unheld.Unheld.place_loop]
    simp only [unheld.PLACES, more, ↓reduceIte, read, Std.bind_ok]
    by_cases same : p.address = address
    · exact ⟨«at», by simp [same], before, .inr ⟨by omega, p, found, same⟩⟩
    · obtain ⟨next, step, nextVal⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := «at») (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = at.val + 1 := nextVal
      simp only [same, ↓reduceIte, step, Std.bind_ok]
      refine ih next (by omega) (by omega) fun j small q member => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (nextVal ▸ small) with smaller | rfl
      · exact before j smaller q member
      · rw [found, Option.some.injEq] at member
        exact member ▸ same

private theorem oldest_run (u : unheld.Unheld) :
    ∀ (k : Nat) (oldest «at» : Usize), 8 - at.val = k → at.val ≤ 8 → oldest.val < 8 →
      (∀ o, u.places.val[oldest.val]? = some o → ∀ j < at.val, ∀ p, u.places.val[j]? = some p →
        whenRank o.asked ≤ whenRank p.asked) →
      ∃ i : Usize, unheld.Unheld.oldest_loop u oldest «at» = ok i ∧ i.val < 8 ∧
        ∀ o, u.places.val[i.val]? = some o → ∀ p ∈ u.places.val, whenRank o.asked ≤ whenRank p.asked := by
  have places8 : u.places.val.length = 8 := u.places.property
  intro k
  induction k with
  | zero =>
    intro oldest «at» left_ bound small least
    have done : ¬ «at» < 8#usize := by scalar_tac
    refine ⟨oldest, ?_, small, fun o found p member => ?_⟩
    · rw [unheld.Unheld.oldest_loop]
      simp [unheld.PLACES, done]
    · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
      exact least o found j (by omega) _ (List.getElem?_eq_getElem inside)
  | succ k ih =>
    intro oldest «at» left_ bound small least
    have more : «at» < 8#usize := by scalar_tac
    obtain ⟨p, read, found⟩ := read_place u (i := «at») (by omega)
    obtain ⟨o, readO, foundO⟩ := read_place u small
    obtain ⟨next, step, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := «at») (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = at.val + 1 := nextVal
    rw [unheld.Unheld.oldest_loop]
    simp only [unheld.PLACES, more, ↓reduceIte, read, readO, Std.bind_ok, before_eq, decide_eq_true_eq]
    have least' := least o foundO
    by_cases earlier : whenRank p.asked < whenRank o.asked
    · simp only [earlier, ↓reduceIte, step, Std.bind_ok]
      refine ih «at» next (by omega) (by omega) (by omega) fun q same j smaller r member => ?_
      rw [found, Option.some.injEq] at same
      subst same
      rcases Nat.lt_succ_iff_lt_or_eq.mp (nextVal ▸ smaller) with smaller | rfl
      · exact (Nat.le_of_lt earlier).trans (least' j smaller r member)
      · rw [found, Option.some.injEq] at member
        exact member ▸ le_rfl
    · simp only [earlier, ↓reduceIte, step, Std.bind_ok]
      refine ih oldest next (by omega) (by omega) small fun q same j smaller r member => ?_
      rw [foundO, Option.some.injEq] at same
      subst same
      rcases Nat.lt_succ_iff_lt_or_eq.mp (nextVal ▸ smaller) with smaller | rfl
      · exact least' j smaller r member
      · rw [found, Option.some.injEq] at member
        exact member ▸ Nat.not_lt.mp earlier

/-! ## What the memory gives -/

/-- The time of the first of `places` that is for `a`, else `others`. -/
private def askedIn (places : List unheld.Lost) (others : When) (a : _root_.Link.Nd.Ip6) : When :=
  match places with
  | [] => others
  | p :: rest => if ip6Of p.address = a then p.asked else askedIn rest others a

/-- The time the next solicitation of `a` is spaced from when it gets an entry. -/
def lastAsked (u : unheld.Unheld) (a : _root_.Link.Nd.Ip6) : When := askedIn u.places.val u.others a

private theorem askedIn_none {places : List unheld.Lost} {others : When} {a : _root_.Link.Nd.Ip6}
    (absent : ∀ p ∈ places, ip6Of p.address ≠ a) : askedIn places others a = others := by
  induction places with
  | nil => rfl
  | cons p rest ih =>
    rw [askedIn, ite_eq_right (absent p (by simp)), ih fun q member => absent q (by simp [member])]

private theorem askedIn_first {places : List unheld.Lost} {others : When} {a : _root_.Link.Nd.Ip6} {i : Nat}
    {p : unheld.Lost} (found : places[i]? = some p) (same : ip6Of p.address = a)
    (before : ∀ j < i, ∀ q, places[j]? = some q → ip6Of q.address ≠ a) :
    askedIn places others a = p.asked := by
  induction places generalizing i with
  | nil => simp at found
  | cons q rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      rw [askedIn, found, ite_eq_left same]
    | succ i =>
      rw [askedIn, ite_eq_right (before 0 (by omega) q rfl)]
      exact ih (by simpa using found) fun j less r at_ => before (j + 1) (by omega) r (by simpa using at_)

/-- A bound below all that is read for `a` is below what is given for it. -/
private theorem le_askedIn {places : List unheld.Lost} {others : When} {a : _root_.Link.Nd.Ip6} {t : Nat}
    (others_ : t ≤ whenRank others) (own : ∀ p ∈ places, ip6Of p.address = a → t ≤ whenRank p.asked) :
    t ≤ whenRank (askedIn places others a) := by
  induction places with
  | nil => exact others_
  | cons p rest ih =>
    rw [askedIn]
    split
    · exact own p (by simp) ‹_›
    · exact ih fun q member => own q (by simp [member])

private theorem askedIn_mono {places : List unheld.Lost} {others others' : When} {a : _root_.Link.Nd.Ip6}
    (later : whenRank others ≤ whenRank others') :
    whenRank (askedIn places others a) ≤ whenRank (askedIn places others' a) := by
  induction places with
  | nil => exact later
  | cons p rest ih =>
    rw [askedIn, askedIn]
    split
    · exact le_rfl
    · exact ih

/-- A place that goes to another neighbor makes no time earlier when its old
time was the earliest and is in `others'`. -/
private theorem askedIn_set {places : List unheld.Lost} {others others' : When} {a : _root_.Link.Nd.Ip6}
    {i : Nat} {new : unheld.Lost} (later : whenRank others ≤ whenRank others') (fresh : ip6Of new.address ≠ a)
    (gone : ∀ old, places[i]? = some old → ip6Of old.address = a →
      whenRank old.asked ≤ whenRank others' ∧ ∀ p ∈ places, whenRank old.asked ≤ whenRank p.asked) :
    whenRank (askedIn places others a) ≤ whenRank (askedIn (places.set i new) others' a) := by
  induction places generalizing i with
  | nil => exact later
  | cons p rest ih =>
    cases i with
    | zero =>
      rw [List.set_cons_zero, askedIn, askedIn, ite_eq_right fresh]
      split
      · obtain ⟨toOthers, least⟩ := gone p rfl ‹_›
        exact le_askedIn toOthers fun q member _ => least q (by simp [member])
      · exact askedIn_mono later
    | succ i =>
      rw [List.set_cons_succ, askedIn, askedIn]
      split
      · exact le_rfl
      · refine ih fun old at_ same => ?_
        obtain ⟨toOthers, least⟩ := gone old (by simpa using at_) same
        exact ⟨toOthers, fun q member => least q (by simp [member])⟩

theorem unheld_asked_eq (u : unheld.Unheld) (address : U128) :
    unheld.Unheld.asked u address = ok (lastAsked u (ip6Of address)) := by
  have places8 : u.places.val.length = 8 := u.places.property
  obtain ⟨i, run, before, full | ⟨small, p, found, same⟩⟩ :=
    place_run u address 8 0#usize rfl (by decide) (fun _ h => absurd h (by simp))
  · have done : ¬ i.val < 8 := by omega
    have none_ : lastAsked u (ip6Of address) = u.others := askedIn_none fun p member same => by
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
      exact before j (by omega) _ (List.getElem?_eq_getElem inside) (ip6Of_inj same)
    simp [unheld.Unheld.asked, unheld.Unheld.place, run, unheld.PLACES, done, none_]
  · have first : lastAsked u (ip6Of address) = p.asked :=
      askedIn_first found (by rw [same]) fun j less q at_ eq => before j less q at_ (ip6Of_inj eq)
    obtain ⟨q, read, at_⟩ := read_place u small
    obtain rfl := Option.some.inj (at_.symm.trans found)
    simp [unheld.Unheld.asked, unheld.Unheld.place, run, unheld.PLACES, small, read, first]

/-- No time in the memory is after `t`. -/
def NotAfter (u : unheld.Unheld) (t : Nat) : Prop :=
  whenRank u.others ≤ t + 1 ∧ ∀ p ∈ u.places.val, whenRank p.asked ≤ t + 1

theorem NotAfter.lastAsked {u : unheld.Unheld} {t : Nat} (bound : NotAfter u t)
    {a : _root_.Link.Nd.Ip6} {w : U64} (asked : lastAsked u a = .At w) : w.val ≤ t := by
  have rank : ∀ places, (∀ p ∈ places, whenRank p.asked ≤ t + 1) →
      whenRank (askedIn places u.others a) ≤ t + 1 := by
    intro places
    induction places with
    | nil => exact fun _ => bound.1
    | cons p rest ih =>
      intro all
      rw [askedIn]
      split
      · exact all p (by simp)
      · exact ih fun q member => all q (by simp [member])
  have := rank _ bound.2
  rw [← LinkLayerState.lastAsked, asked] at this
  exact Nat.le_of_succ_le_succ this

theorem NotAfter.mono {u : unheld.Unheld} {t t' : Nat} (bound : NotAfter u t) (later : t ≤ t') :
    NotAfter u t' :=
  ⟨bound.1.trans (by omega), fun p member => (bound.2 p member).trans (by omega)⟩

theorem NotAfter.none (t : Nat) : NotAfter unheld.Unheld.NONE t := by
  simp [NotAfter, unheld.Unheld.NONE, whenRank]

/-! ## Where the times come from -/

/-- More than eight neighbors were last solicited at `w` or later. `last` has the time of each. -/
def ManySince (last : _root_.Link.Nd.Ip6 → Option Nat) (w : Nat) : Prop :=
  ∃ asked : List _root_.Link.Nd.Ip6, asked.Nodup ∧ 8 < asked.length ∧ ∀ b ∈ asked, ∃ t ∈ last b, w ≤ t

/-- `a` was last solicited at `w` or later, or more than eight others were. -/
def AskedSince (last : _root_.Link.Nd.Ip6 → Option Nat) (a : _root_.Link.Nd.Ip6) (w : Nat) : Prop :=
  (∃ t ∈ last a, w ≤ t) ∨ ManySince last w

/-- No neighbor's last solicitation is earlier in `last'`. -/
def LaterTimes (last last' : _root_.Link.Nd.Ip6 → Option Nat) : Prop :=
  ∀ a, ∀ t ∈ last a, ∃ t' ∈ last' a, t ≤ t'

theorem ManySince.mono {last last' : _root_.Link.Nd.Ip6 → Option Nat} {w w' : Nat} (many : ManySince last w)
    (later : LaterTimes last last') (earlier : w' ≤ w) : ManySince last' w' := by
  obtain ⟨asked, distinct, more, all⟩ := many
  refine ⟨asked, distinct, more, fun b member => ?_⟩
  obtain ⟨t, at_, le⟩ := all b member
  obtain ⟨t', at', le'⟩ := later b t at_
  exact ⟨t', at', by omega⟩

theorem AskedSince.mono {last last' : _root_.Link.Nd.Ip6 → Option Nat} {a : _root_.Link.Nd.Ip6} {w w' : Nat}
    (asked : AskedSince last a w) (later : LaterTimes last last') (earlier : w' ≤ w) :
    AskedSince last' a w' := by
  refine asked.imp (fun ⟨t, at_, le⟩ => ?_) (·.mono later earlier)
  obtain ⟨t', at', le'⟩ := later a t at_
  exact ⟨t', at', by omega⟩

/-- Each time in the memory is that of a solicitation of its neighbor, or of more than eight others. -/
structure Sourced (u : unheld.Unheld) (last : _root_.Link.Nd.Ip6 → Option Nat) : Prop where
  distinct : ∀ (i j : Nat) (p q : unheld.Lost), u.places.val[i]? = some p → u.places.val[j]? = some q → p.address = q.address →
    p.address ≠ 0#u128 → i = j
  unused : ∀ p ∈ u.places.val, p.address = 0#u128 → p.asked = .Never
  own : ∀ p ∈ u.places.val, ∀ w, p.asked = .At w → AskedSince last (ip6Of p.address) w.val
  others : ∀ w, u.others = .At w → ManySince last w.val

theorem Sourced.none (last : _root_.Link.Nd.Ip6 → Option Nat) : Sourced unheld.Unheld.NONE last := by
  have empty : ∀ p ∈ unheld.Unheld.NONE.places.val, p = { address := 0#u128, asked := .Never } := by
    simp [unheld.Unheld.NONE]
  exact ⟨fun i j p q at_ _ _ used => absurd (congrArg (·.address) (empty p (List.mem_of_getElem? at_))) used,
    fun p member _ => congrArg (·.asked) (empty p member),
    fun p member w at_ => by simp [empty p member] at at_, fun w at_ => by simp [unheld.Unheld.NONE] at at_⟩

theorem Sourced.mono {u : unheld.Unheld} {last last' : _root_.Link.Nd.Ip6 → Option Nat} (sourced : Sourced u last)
    (later : LaterTimes last last') : Sourced u last' :=
  { sourced with
    own := fun p member w at_ => (sourced.own p member w at_).mono later le_rfl
    others := fun w at_ => (sourced.others w at_).mono later le_rfl }

theorem Sourced.lastAsked {u : unheld.Unheld} {last : _root_.Link.Nd.Ip6 → Option Nat} (sourced : Sourced u last)
    {a : _root_.Link.Nd.Ip6} {w : U64} (asked : lastAsked u a = .At w) : AskedSince last a w.val := by
  have read : ∀ places, (∀ p ∈ places, ∀ w, p.asked = .At w → AskedSince last (ip6Of p.address) w.val) →
      askedIn places u.others a = .At w → AskedSince last a w.val := by
    intro places
    induction places with
    | nil => exact fun _ read => .inr (sourced.others w read)
    | cons p rest ih =>
      intro all read
      rw [askedIn] at read
      split at read
      · rename_i same
        exact same ▸ all p (by simp) w read
      · exact ih (fun q member => all q (by simp [member])) read
  exact read _ sourced.own asked

/-- The eight and one more, all solicited at `w` or later, are more than eight. -/
private theorem Sourced.many {u : unheld.Unheld} {last : _root_.Link.Nd.Ip6 → Option Nat} (sourced : Sourced u last)
    {address : U128} {w : Nat} (absent : ∀ j : Nat, ∀ p, u.places.val[j]? = some p → ip6Of p.address ≠ ip6Of address)
    (all : ∀ p ∈ u.places.val, w < whenRank p.asked) (asked : AskedSince last (ip6Of address) w) :
    ManySince last w := by
  by_contra few
  have places : ∀ p ∈ u.places.val, p.address ≠ 0#u128 ∧ ∃ t ∈ last (ip6Of p.address), w ≤ t := by
    intro p member
    obtain ⟨v, at_, le⟩ := lt_whenRank.mp (all p member)
    exact ⟨fun zero => by simp [sourced.unused p member zero] at at_,
      ((sourced.own p member v at_).mono (fun _ t at_ => ⟨t, at_, le_rfl⟩) le).resolve_right few⟩
  refine few ⟨ip6Of address :: u.places.val.map (ip6Of ·.address), ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun member => ?_, List.pairwise_iff_getElem.mpr fun i j hi hj less same => ?_⟩
    · obtain ⟨p, member, same⟩ := List.mem_map.mp member
      obtain ⟨j, at_⟩ := List.getElem?_of_mem member
      exact absent j p at_ same
    · simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at same
      exact absurd (sourced.distinct i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
        (ip6Of_inj same) (places _ (List.getElem_mem hi)).1) (Nat.ne_of_lt less)
  · have places8 : u.places.val.length = 8 := u.places.property
    simp [places8]
  · simp only [List.mem_cons, List.mem_map]
    rintro b (rfl | ⟨p, member, rfl⟩)
    · exact asked.resolve_right few
    · exact (places p member).2

/-- A place written for a neighbor that no other place is for. -/
private theorem Sourced.set {u after : unheld.Unheld} {last : _root_.Link.Nd.Ip6 → Option Nat} (sourced : Sourced u last)
    {i : Nat} {new : unheld.Lost} (wrote : after.places.val = u.places.val.set i new) (used : new.address ≠ 0#u128)
    (alone : ∀ j : Nat, j ≠ i → ∀ p, u.places.val[j]? = some p → p.address ≠ new.address)
    (own : ∀ w, new.asked = .At w → AskedSince last (ip6Of new.address) w.val)
    (others : ∀ w, after.others = .At w → ManySince last w.val) : Sourced after last where
  distinct := by
    intro j k p q atP atQ same nonzero
    rw [wrote] at atP atQ
    have here : ∀ r, (u.places.val.set i new)[i]? = some r → r = new := by simp +contextual [List.getElem?_set]
    by_cases isJ : j = i <;> by_cases isK : k = i
    · exact isJ.trans isK.symm
    · rw [List.getElem?_set_ne (Ne.symm isK)] at atQ
      exact absurd (same.symm.trans (congrArg (·.address) (here p (isJ ▸ atP)))) (alone k isK q atQ)
    · rw [List.getElem?_set_ne (Ne.symm isJ)] at atP
      exact absurd (same.trans (congrArg (·.address) (here q (isK ▸ atQ)))) (alone j isJ p atP)
    · rw [List.getElem?_set_ne (Ne.symm isJ)] at atP
      rw [List.getElem?_set_ne (Ne.symm isK)] at atQ
      exact sourced.distinct j k p q atP atQ same nonzero
  unused := by
    intro p member zero
    rcases List.mem_or_eq_of_mem_set (wrote ▸ member) with kept | rfl
    · exact sourced.unused p kept zero
    · exact absurd zero used
  own := by
    intro p member
    rcases List.mem_or_eq_of_mem_set (wrote ▸ member) with kept | rfl
    · exact sourced.own p kept
    · exact own
  others := others

/-! ## A neighbor loses its entry -/

/-- What the memory `u` becomes when `address`, last asked for at `asked`, loses its entry. -/
private structure Noted (u after : unheld.Unheld) (address : U128) (asked : When) : Prop where
  own : whenRank asked ≤ whenRank (lastAsked after (ip6Of address))
  other : ∀ a, a ≠ ip6Of address → whenRank (lastAsked u a) ≤ whenRank (lastAsked after a)
  bound : ∀ t, NotAfter u t → whenRank asked ≤ t + 1 → NotAfter after t
  sourced : ∀ last, Sourced u last → address ≠ 0#u128 →
    (∀ w, asked = .At w → AskedSince last (ip6Of address) w.val) → Sourced after last

private theorem note_run (u : unheld.Unheld) (address : U128) (asked : When) :
    ∃ after, unheld.Unheld.note u address asked = ok after ∧ Noted u after address asked := by
  have places8 : u.places.val.length = 8 := u.places.property
  have write (i : Usize) (small : i.val < 8) (new : unheld.Lost) :
      ∃ places, Array.update u.places i new = ok places ∧ places.val = u.places.val.set i.val new := by
    obtain ⟨places, run, value⟩ := LinkStationSend.ok_of_spec (Array.update_spec u.places i new (by scalar_tac))
    exact ⟨places, run, by simp [value]⟩
  obtain ⟨i, run, before, full | ⟨small, p, found, same⟩⟩ :=
    place_run u address 8 0#usize rfl (by decide) (fun _ h => absurd h (by simp))
  · -- The neighbor has no place: the one asked the longest ago of it and the eight goes to the others.
    have done : ¬ i.val < 8 := by omega
    have absent : ∀ j : Nat, ∀ p, u.places.val[j]? = some p → ip6Of p.address ≠ ip6Of address := by
      intro j p at_ same
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      exact before j (by omega) p at_ (ip6Of_inj same)
    obtain ⟨k, runOldest, small, least⟩ := oldest_run u 7 0#usize 1#usize rfl (by decide) (by decide)
      (fun o first j less p at_ => by
        obtain rfl : j = 0 := by simpa using less
        exact le_of_eq (congrArg (whenRank ·.asked) (Option.some.inj (first.symm.trans at_))))
    obtain ⟨o, read, found⟩ := read_place u small
    have least := least o found
    by_cases earlier : whenRank asked < whenRank o.asked
    · obtain ⟨w, latestRun, rank⟩ := latest u.others asked
      refine ⟨{ u with others := w }, ?_, ?_, fun a _ => askedIn_mono (by dsimp only; omega), fun t old new => ⟨?_, old.2⟩,
        fun last old _ own => { old with others := fun x at_ => ?_ }⟩
      · simp [unheld.Unheld.note, unheld.Unheld.place, unheld.Unheld.oldest, run, unheld.PLACES, done, runOldest,
          read, before_eq, earlier, latestRun]
      · refine le_askedIn (by dsimp only; omega) fun p member eq => ?_
        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
        exact absurd eq (absent j _ (List.getElem?_eq_getElem inside))
      · have := old.1
        dsimp only
        omega
      · obtain rfl : w = .At x := at_
        rcases latest_cases latestRun with same | same
        · exact old.others x same.symm
        · exact old.many absent (fun p member => by have := least p member; rw [← same, whenRank] at earlier; omega)
            (own x same.symm)
    · obtain ⟨w, latestRun, rank⟩ := latest u.others o.asked
      obtain ⟨places, update, value⟩ := write k small { address, asked }
      refine ⟨{ places, others := w }, ?_, ?_, fun a other => ?_, fun t old new => ⟨?_, fun p member => ?_⟩,
        fun last old used own => old.set value used (fun j _ p at_ same => absent j p at_ (by rw [same])) own fun x at_ => ?_⟩
      · simp [unheld.Unheld.note, unheld.Unheld.place, unheld.Unheld.oldest, run, unheld.PLACES, done, runOldest,
          read, before_eq, earlier, latestRun, update]
      · refine le_of_eq (congrArg whenRank (askedIn_first (i := k.val) (p := { address, asked }) ?_ rfl ?_)).symm
        · simp only [value]
          exact List.getElem?_set_self (by omega)
        · intro j less q at_
          simp only [value, List.getElem?_set_ne (Nat.ne_of_gt less)] at at_
          exact absent j q at_
      · simp only [lastAsked, value]
        refine askedIn_set (by omega) (Ne.symm other) fun old at_ _ => ?_
        obtain rfl := Option.some.inj (at_.symm.trans found)
        exact ⟨by omega, least⟩
      · have := old.1
        have := old.2 o (List.mem_of_getElem? found)
        dsimp only
        omega
      · simp only [value] at member
        rcases List.mem_or_eq_of_mem_set member with kept | rfl
        · exact old.2 p kept
        · exact new
      · obtain rfl : w = .At x := at_
        rcases latest_cases latestRun with same | same
        · exact old.others x same.symm
        · obtain ⟨v, newest, le⟩ := lt_whenRank.mp (show x.val < whenRank asked by rw [← same, whenRank] at earlier; omega)
          exact old.many absent (fun p member => by have := least p member; rw [← same, whenRank] at this; omega)
            ((own v newest).mono (fun _ t at_ => ⟨t, at_, le_rfl⟩) le)
  · -- The neighbor has a place already.
    obtain ⟨q, read, at_⟩ := read_place u small
    obtain rfl := Option.some.inj (at_.symm.trans found)
    obtain ⟨w, latestRun, rank⟩ := latest q.asked asked
    obtain ⟨places, update, value⟩ := write i small { address, asked := w }
    refine ⟨{ u with places }, ?_, ?_, fun a other => ?_, fun t old new => ⟨old.1, fun p member => ?_⟩,
      fun last old used own => old.set value used (fun j other p at_ same => other ?_) (fun x at_ => ?_) old.others⟩
    · simp [unheld.Unheld.note, unheld.Unheld.place, run, unheld.PLACES, small, read, latestRun, update]
    · refine Nat.le_trans (m := whenRank w) (by omega)
        (le_of_eq (congrArg whenRank (askedIn_first (i := i.val) (p := { address, asked := w }) ?_ rfl ?_)).symm)
      · simp only [value]
        exact List.getElem?_set_self (by omega)
      · intro j less r at_
        simp only [value, List.getElem?_set_ne (Nat.ne_of_gt less)] at at_
        exact fun eq => before j less r at_ (ip6Of_inj eq)
    · simp only [lastAsked, value]
      refine askedIn_set le_rfl (Ne.symm other) fun old at_ eq => ?_
      obtain rfl := Option.some.inj (at_.symm.trans found)
      exact absurd (eq.symm.trans (congrArg ip6Of same)) other
    · simp only [value] at member
      rcases List.mem_or_eq_of_mem_set member with kept | rfl
      · exact old.2 p kept
      · have := old.2 q (List.mem_of_getElem? found)
        dsimp only
        omega
    · exact old.distinct j i.val p q at_ found (same.trans ‹q.address = address›.symm) (same ▸ used)
    · obtain rfl : w = .At x := at_
      rcases latest_cases latestRun with same_ | same_
      · exact same ▸ old.own q (List.mem_of_getElem? found) x same_.symm
      · exact own x same_.symm

/-- The memory `u` after the neighbor of `row` lost its entry. -/
noncomputable def noted (u : unheld.Unheld) (row : nd.Neighbour6) : unheld.Unheld :=
  (note_run u row.address row.ns_spaced_from).choose

private theorem noted_run (u : unheld.Unheld) (row : nd.Neighbour6) :
    unheld.Unheld.note u row.address row.ns_spaced_from = ok (noted u row) ∧
      Noted u (noted u row) row.address row.ns_spaced_from :=
  (note_run u row.address row.ns_spaced_from).choose_spec

theorem unheld_note_eq (u : unheld.Unheld) (row : nd.Neighbour6) :
    unheld.Unheld.note u row.address row.ns_spaced_from = ok (noted u row) :=
  (noted_run u row).1

theorem whenRank_noted_own (u : unheld.Unheld) (row : nd.Neighbour6) :
    whenRank row.ns_spaced_from ≤ whenRank (lastAsked (noted u row) (ip6Of row.address)) :=
  (noted_run u row).2.own

theorem whenRank_noted_other {u : unheld.Unheld} {row : nd.Neighbour6} {a : _root_.Link.Nd.Ip6}
    (other : a ≠ ip6Of row.address) : whenRank (lastAsked u a) ≤ whenRank (lastAsked (noted u row) a) :=
  (noted_run u row).2.other a other

theorem lastAsked_noted_own (u : unheld.Unheld) {row : nd.Neighbour6} {t : U64}
    (spaced : row.ns_spaced_from = .At t) :
    ∃ w : U64, lastAsked (noted u row) (ip6Of row.address) = .At w ∧ t.val ≤ w.val :=
  lt_whenRank.mp (by simpa [spaced, whenRank, Nat.succ_le_iff] using whenRank_noted_own u row)

theorem lastAsked_noted_other {u : unheld.Unheld} {row : nd.Neighbour6} {a : _root_.Link.Nd.Ip6} {t : U64}
    (other : a ≠ ip6Of row.address) (asked : lastAsked u a = .At t) :
    ∃ w : U64, lastAsked (noted u row) a = .At w ∧ t.val ≤ w.val :=
  lt_whenRank.mp (by simpa [asked, whenRank, Nat.succ_le_iff] using whenRank_noted_other (u := u) other)

theorem NotAfter.noted {u : unheld.Unheld} {t : Nat} (bound : NotAfter u t) {row : nd.Neighbour6}
    (spaced : ∀ l : U64, row.ns_spaced_from = .At l → l.val ≤ t) : NotAfter (noted u row) t :=
  (noted_run u row).2.bound t bound (by
    cases last : row.ns_spaced_from with
    | Never => simp [whenRank]
    | At l => simpa [whenRank] using spaced l last)

theorem Sourced.noted {u : unheld.Unheld} {last : _root_.Link.Nd.Ip6 → Option Nat} (sourced : Sourced u last)
    {row : nd.Neighbour6} (live : row.address ≠ 0#u128)
    (own : ∀ w, row.ns_spaced_from = .At w → AskedSince last (ip6Of row.address) w.val) : Sourced (noted u row) last :=
  (noted_run u row).2.sourced last sourced live own

/-- Of a neighbor that has no entry, `lost` has the time of its last solicitation, and never a later one of any. -/
structure LostAsked (cache : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry)
    (times : _root_.Link.Nd.Ip6 → List Nat) (lost : _root_.Link.Nd.Ip6 → Option Nat) : Prop where
  gone : ∀ a, cache a = none → lost a = (times a).getLast?
  earlier : LaterTimes lost fun a => (times a).getLast?

/-- The time from which the next solicitation of a neighbor is spaced is that of its last one, or more than eight others
lost their entries that were solicited since. -/
structure NsSourced (u : unheld.Unheld) (table : List nd.Neighbour6)
    (cache : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry) (times : _root_.Link.Nd.Ip6 → List Nat)
    (lost : _root_.Link.Nd.Ip6 → Option Nat) : Prop extends LostAsked cache times lost where
  memory : Sourced u lost
  rows : ∀ n ∈ table, n.address ≠ 0#u128 → ∀ w, n.ns_spaced_from = .At w →
    (∃ t ∈ (times (ip6Of n.address)).getLast?, w.val ≤ t) ∨ ManySince lost w.val

variable {u : unheld.Unheld} {table : List nd.Neighbour6} {n : _root_.Link.Calls.NdState}
  {cache cache' : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry}
  {times : _root_.Link.Nd.Ip6 → List Nat} {lost lost' : _root_.Link.Nd.Ip6 → Option Nat}

/-- A row that is spaced from what the memory has for its neighbor. -/
theorem NsSourced.lastAsked (held : NsSourced u table cache times lost) {a : _root_.Link.Nd.Ip6} {w : U64}
    (asked : lastAsked u a = .At w) : (∃ t ∈ (times a).getLast?, w.val ≤ t) ∨ ManySince lost w.val :=
  (held.memory.lastAsked asked).imp_left fun ⟨t, at_, le⟩ =>
    let ⟨t', at', le'⟩ := held.earlier a t at_
    ⟨t', at', by omega⟩

theorem NsSourced.write (held : NsSourced u table cache times lost) (i : Nat) {row : nd.Neighbour6}
    (own : row.address ≠ 0#u128 → ∀ w, row.ns_spaced_from = .At w →
      (∃ t ∈ (times (ip6Of row.address)).getLast?, w.val ≤ t) ∨ ManySince lost w.val) :
    NsSourced u (table.set i row) cache times lost :=
  { held with rows := fun n member => (List.mem_or_eq_of_mem_set member).elim (held.rows n) (· ▸ own) }

theorem NsSourced.clear (held : NsSourced u table cache times lost) (i : Nat) :
    NsSourced u (table.set i nd.NO_NEIGHBOUR6) cache times lost :=
  held.write i fun live => absurd (by simp [LinkEffect.no_neighbour6_eq]) live

private theorem NsSourced.later (held : NsSourced u table cache times lost) (kept : LostAsked cache' times lost')
    (later : LaterTimes lost lost') : NsSourced u table cache' times lost' :=
  { kept with
    memory := held.memory.mono later
    rows := fun n member live w at_ => (held.rows n member live w at_).imp_right (·.mono later le_rfl) }

/-- The record's entry of a neighbor changes or goes. -/
theorem NsSourced.entry (held : NsSourced u table n.cache n.nsTimes n.lost) (t : Nat) (a : _root_.Link.Nd.Ip6)
    (e : Option _root_.Link.Nd.Host.Entry) (confirmed : Bool) :
    NsSourced u table (n.setEntry t a e confirmed).cache n.nsTimes (n.setEntry t a e confirmed).lost := by
  have last (b : _root_.Link.Nd.Ip6) : (n.setEntry t a e confirmed).lost b = n.lost b ∨
      (n.setEntry t a e confirmed).lost b = (n.nsTimes b).getLast? := by
    dsimp only [_root_.Link.Calls.NdState.setEntry]
    split
    · rename_i same
      exact .inr (same.1 ▸ rfl)
    · exact .inl rfl
  refine held.later ⟨fun b none_ => ?_, fun b t at_ => ?_⟩ fun b t at_ => ?_
  · dsimp only [_root_.Link.Calls.NdState.setEntry] at none_ ⊢
    by_cases same : b = a
    · subst same
      obtain rfl : e = none := by simpa using none_
      cases known : n.cache b with
      | none => simp [held.gone b known]
      | some old => simp
    · simp only [same, ↓reduceIte, false_and] at none_ ⊢
      exact held.gone b none_
  · rcases last b with same | same <;> rw [same] at at_
    · exact held.earlier b t at_
    · exact ⟨t, at_, le_rfl⟩
  · rcases last b with same | same <;> rw [same]
    · exact ⟨t, at_, le_rfl⟩
    · exact held.earlier b t at_

/-- A neighbor without an entry in the record loses its row. -/
theorem NsSourced.lose (held : NsSourced u table cache times lost) (i : Nat) {row : nd.Neighbour6} (member : row ∈ table)
    (live : row.address ≠ 0#u128) (gone : cache (ip6Of row.address) = none) :
    NsSourced (noted u row) (table.set i nd.NO_NEIGHBOUR6) cache times lost :=
  { held.clear i with
    memory := held.memory.noted live fun w at_ => by
      rw [AskedSince, held.gone _ gone]
      exact held.rows row member live w at_ }

/-- A neighbor is solicited at `now`. -/
theorem NsSourced.solicited {before after : List nd.Neighbour6} {row asked : nd.Neighbour6} {now : U64}
    (held : NsSourced u (before ++ row :: after) cache times lost) (known : cache (ip6Of row.address) ≠ none)
    (past : ∀ t ∈ times (ip6Of row.address), t ≤ now.val) (same : asked.address = row.address)
    (spaced : asked.ns_spaced_from = .At now) :
    NsSourced u (before ++ asked :: after) cache
      (fun x => if x = ip6Of row.address then times x ++ [now.val] else times x) lost := by
  have later (a : _root_.Link.Nd.Ip6) (t : Nat) (at_ : t ∈ (times a).getLast?) :
      ∃ t' ∈ (if a = ip6Of row.address then times a ++ [now.val] else times a).getLast?, t ≤ t' := by
    split
    · rename_i eq
      exact ⟨now.val, by simp, past t (by rw [← eq]; exact List.mem_of_getLast? at_)⟩
    · exact ⟨t, at_, le_rfl⟩
  refine ⟨⟨fun a none_ => ?_, fun a t at_ => ?_⟩, held.memory, fun x member live w at_ => ?_⟩
  · rw [ite_eq_right (show ¬ a = ip6Of row.address from fun eq => known (eq ▸ none_))]
    exact held.gone a none_
  · obtain ⟨t', at', le⟩ := held.earlier a t at_
    obtain ⟨t'', at'', le'⟩ := later a t' at'
    exact ⟨t'', at'', le.trans le'⟩
  · have old (inside : x ∈ before ++ row :: after) : (∃ t ∈ (if ip6Of x.address = ip6Of row.address then
        times (ip6Of x.address) ++ [now.val] else times (ip6Of x.address)).getLast?, w.val ≤ t) ∨ ManySince lost w.val :=
      (held.rows x inside live w at_).imp_left fun ⟨t, at_, le⟩ =>
      (later _ t at_).imp fun _ found => ⟨found.1, le.trans found.2⟩
    simp only [List.mem_append, List.mem_cons] at member old
    rcases member with first | rfl | last
    · exact old (.inl first)
    · obtain rfl : now = w := by simpa [spaced] using at_
      exact .inl ⟨now.val, by simp [same], le_rfl⟩
    · exact old (.inr (.inr last))

end LinkLayerState
