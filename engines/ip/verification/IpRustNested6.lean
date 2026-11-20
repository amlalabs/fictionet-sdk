import IpRustKeep6Released
import IpRustFreesIcmp
import IpRustEcho6

/-! # Two or more completed reassemblies on the way (RFC 8200 4.5)

A reassembled IPv6 packet can hold a Fragment header whose reassembly also
completes (`Receive6.finish` again, from `s.put key none`). The packet's last
action is then taken from the spec state with every completed reassembly
removed. With two or more of them the engine sets their storage aside
(`lend`), takes the action freeing no row (`alone` is `END`), and when it is
taken frees them all in `free_released`'s order (`settle`).

* `reslot`: a run's engine with the slot tables and the fragments table
  replaced.
* `free_slot_from`, `free_released_from`: `free_released` reads only the
  slot tables, the fragments table and the storage, so from any engine with
  the tables of `s` it frees the same rows the same way.
* `lend_many`, `settle_reslot`: the setting aside and the settling, around
  an action whose run from the freed engine is known.
* `*_with`: with `END` the last actions (`emit_freeing`, `outgoing`,
  `deliver`, `transport_error`, `report`, `too_big6`) read no slot table,
  so from other slot tables they do the same, those tables carried along.
* `*_lent`: `emit_released`, `echo6`, `icmp6`, `control6`, `dispatch6` and
  `problem6` with two or more completed reassemblies are the same call from
  the freed engine with nothing released, then `settled`.
* `dispatch6_many`, `problem6_goes`: so their spec steps are the ones from
  the freed engine (`Dispatched6`, `Reported6`), for any number released.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

section Nested6

variable {B : Type} (bytes : B → List U8)

/-- A run, read with its engine's slot tables and fragments table set to
`l`, `ch` and `f`. -/
def reslot {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (x : Result (Bool × engine.Ip B Q S F H)) :
    Result (Bool × engine.Ip B Q S F H) := do
  let p ← x
  ok (p.1, { p.2 with slots := l, slot_chain := ch, fragments := f })

@[simp] theorem reslot_ok {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F) (t : engine.Ip B Q S F H)
    (r : Bool) :
    reslot l ch f (ok (r, t)) = ok (r, { t with slots := l, slot_chain := ch, fragments := f }) := by
  simp [reslot]

@[simp] theorem reslot_bind {α : Type} {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F) (x : Result α)
    (k : α → Result (Bool × engine.Ip B Q S F H)) :
    reslot l ch f (Std.bind x k) = Std.bind x fun a => reslot l ch f (k a) := by
  simp only [reslot]
  exact Std.bind_assoc _ _ _

@[simp] theorem reslot_ite {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F) (c : Prop) [Decidable c]
    (x y : Result (Bool × engine.Ip B Q S F H)) :
    reslot l ch f (if c then x else y) = if c then reslot l ch f x else reslot l ch f y := by
  split <;> rfl

@[simp] theorem reslot_uncurry {α β : Type} {Q S F H : Usize}
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (g : α → β → Result (Bool × engine.Ip B Q S F H))
    (p : α × β) :
    reslot l ch f (Std.uncurry g p) = Std.uncurry (fun a b => reslot l ch f (g a b)) p := by
  cases p
  rfl

/-! ## `END` on any tables -/

theorem slot_charge_end_of {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (endS : types.END ≥ S) :
    engine.Ip.slot_charge inst t types.END = ok 0#u64 := by
  unfold engine.Ip.slot_charge types.Links.get
  simp [endS]

theorem free_slot_end_of {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (endS : types.END ≥ S) :
    reassembly.Ip.free_slot inst t types.END = ok t := by
  unfold reassembly.Ip.free_slot
  rw [slot_charge_end_of inst t endS, bind_ok]
  unfold types.Links.remove
  simp [endS]

/-! ## Freeing from other tables -/

/-- `free_slot` reads the slot tables, the fragments table and the storage
only: from an engine `w` with the tables of `s` and room for the row's
charge, it frees the row as it does from `s`. -/
theorem free_slot_from {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {row : Usize} (fr : FreedAt inst s row s1) :
    ∃ c : U64, c.val ≤ s.storage.val ∧ s1.storage.val = s.storage.val - c.val ∧
      ∀ w : engine.Ip B Q S F H, w.slots = s.slots → w.slot_chain = s.slot_chain →
        w.fragments = s.fragments → c.val ≤ w.storage.val → ∃ v : U64,
          v.val = w.storage.val - c.val ∧
          reassembly.Ip.free_slot inst w row = ok (freedOf w s1.slots s1.slot_chain s1.fragments v) := by
  obtain ⟨c, l, ch, f, v1, hc, le, run, e1, hv1⟩ := fr
  refine ⟨c, le, by rw [e1]; exact hv1, fun w sv sc sf room => ?_⟩
  have hcw : engine.Ip.slot_charge inst w row = ok c := by
    unfold engine.Ip.slot_charge at hc ⊢
    rw [sv]
    exact hc
  unfold reassembly.Ip.free_slot at run ⊢
  rw [hc, bind_ok] at run
  rw [hcw, bind_ok, sv, sc]
  obtain ⟨⟨removed, l2, chain2⟩, hr, rest⟩ := ok_of_bind_ok _ _ _ run
  rw [hr, bind_ok]
  cases removed with
  | none =>
    have e := Result.ok_injective rest
    have zero : c.val = 0 := by
      have := congrArg (fun t => t.storage.val) e
      rw [e1] at this
      simp only at this
      omega
    refine ⟨w.storage, by omega, ?_⟩
    rw [e1] at e
    have hl : l = l2 := by have := congrArg (fun t => t.slots) e; simpa using this.symm
    have hch : ch = chain2 := by
      have := congrArg (fun t => t.slot_chain) e; simpa using this.symm
    have hf : f = s.fragments := by
      have := congrArg (fun t => t.fragments) e; simpa using this.symm
    rw [e1]
    simp only [freedOf, hl, hch, hf, ← sf]
    rfl
  | some r =>
    obtain ⟨l1, hfc, rest2⟩ := ok_of_bind_ok _ _ _ rest
    obtain ⟨vs, hvs, -⟩ := release_storage_spec inst
      { s with slots := l2, slot_chain := chain2, fragments := l1 } c le
    rw [hvs] at rest2
    obtain ⟨vw, hvw, vwv⟩ := release_storage_spec inst
      { w with slots := l2, slot_chain := chain2, fragments := l1 } c room
    refine ⟨vw, vwv, ?_⟩
    have e := Result.ok_injective rest2
    rw [e1] at e
    have hl : l = l2 := by have := congrArg (fun t => t.slots) e; simpa using this.symm
    have hch : ch = chain2 := by
      have := congrArg (fun t => t.slot_chain) e; simpa using this.symm
    have hf : f = l1 := by
      have := congrArg (fun t => t.fragments) e; simpa using this.symm
    show (Std.bind (reassembly.free_chain w.fragments r.fragments) fun l1 =>
      engine.Ip.release_storage inst
        { w with slots := l2, slot_chain := chain2, fragments := l1 } c) = _
    rw [sf, hfc, bind_ok, hvw, e1]
    simp only [freedOf, hl, hch, hf]

/-- `free_released`'s loop from the `i`-th released row, run from `s` and
from any engine with the tables of `s` and room for what it frees. -/
theorem free_released_loop_from {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (released : receive6.Released S) (cnt : released.count.val ≤ S.val) :
    ∀ (k : Nat) (i : Usize) (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine),
      i.val + k = released.count.val → Rel bytes s m →
      FreesAll inst s m ((releasedRows released).drop i.val) m1 →
      ∃ s', receive6.Ip.free_released_loop inst s released i = ok s' ∧
        s'.storage.val ≤ s.storage.val ∧
        ∀ w : engine.Ip B Q S F H, w.slots = s.slots → w.slot_chain = s.slot_chain →
          w.fragments = s.fragments → s.storage.val - s'.storage.val ≤ w.storage.val →
          ∃ v : U64, v.val = w.storage.val - (s.storage.val - s'.storage.val) ∧
            receive6.Ip.free_released_loop inst w released i = ok (freedOf w s'.slots s'.slot_chain s'.fragments v)
  | 0, i, s, m, m1, hk, rel, fr => by
    have ni : ¬ i < released.count := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨s, by rw [receive6.Ip.free_released_loop]; simp only [ni, ↓reduceIte], le_refl _, ?_⟩
    intro w sv sc sf room
    refine ⟨w.storage, by omega, ?_⟩
    rw [receive6.Ip.free_released_loop]
    simp only [ni, ↓reduceIte, ← sv, ← sc, ← sf]
  | k + 1, i, s, m, m1, hk, rel, fr => by
    have ilt : i < released.count := (UScalar.lt_equiv _ _).mpr (by omega)
    have iS : i < S := (UScalar.lt_equiv _ _).mpr (by omega)
    have len : released.rows.val.length = S.val := released.rows.property
    have inside : i.val < released.rows.length := by
      simp only [Array.length]; omega
    obtain ⟨row, hrow, hrowv⟩ := ok_of_spec (Array.index_usize_spec released.rows i inside)
    have e : (releasedRows released).drop i.val =
        row :: (releasedRows released).drop (i.val + 1) := by
      unfold releasedRows
      rw [take_count_drop_cons _ _ _ (by omega) (by omega), hrowv]
    rw [e] at fr
    obtain ⟨m', fm, rest⟩ := fr
    obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m' fm
    have run1 : reassembly.Ip.free_slot inst s row = ok s1 := by
      obtain ⟨c, l, ch, f, v, -, -, run, -, -⟩ := freed
      exact run
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have i1v : i1.val = i.val + 1 := by simpa using hi1v
    obtain ⟨s', run, le', from'⟩ := free_released_loop_from inst released cnt k i1 s1 m' m1
      (by omega) rel1 (by rw [i1v]; exact rest s1 freed)
    obtain ⟨c, cle, s1v, slot1⟩ := free_slot_from inst freed
    refine ⟨s', ?_, by omega, ?_⟩
    · rw [receive6.Ip.free_released_loop]
      simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, run1, hi1, run]
    intro w sv sc sf room
    obtain ⟨v1, v1v, wrun⟩ := slot1 w sv sc sf (by omega)
    obtain ⟨v, vv, wloop⟩ := from' (freedOf w s1.slots s1.slot_chain s1.fragments v1) rfl rfl rfl (by simp only; omega)
    refine ⟨v, by simp only at vv; omega, ?_⟩
    rw [receive6.Ip.free_released_loop]
    simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, wrun, hi1, wloop]

/-! ## Setting aside and settling -/

/-- With two or more released rows the action frees no row itself. -/
theorem alone_many {S : Usize} (released : receive6.Released S)
    (many : 2 ≤ released.count.val) : receive6.Released.alone released = ok types.END := by
  unfold receive6.Released.alone
  have ne : released.count ≠ 1#usize := fun h => by
    have : released.count.val = 1 := by rw [h]; rfl
    omega
  simp [ne]

theorem alone_none (S : Usize) :
    receive6.Released.alone (receive6.Released.NONE S) = ok types.END := by
  simp [receive6.Released.alone, receive6.Released.NONE]

theorem lend_none {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) :
    receive6.Ip.lend inst t (receive6.Released.NONE S) = ok (0#u64, t) := by
  simp [receive6.Ip.lend, receive6.Released.NONE]

theorem settle_none {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (taken : Bool) (lent : U64) :
    receive6.Ip.settle inst t taken lent (receive6.Released.NONE S) = ok t := by
  simp [receive6.Ip.settle, receive6.Released.NONE]

theorem free_released_none {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) :
    receive6.Ip.free_released inst t (receive6.Released.NONE S) = ok t := by
  unfold receive6.Ip.free_released
  rw [receive6.Ip.free_released_loop]
  simp [receive6.Released.NONE]

/-- What the walk's last action stands on with two or more completed
reassemblies: their storage `c`, the engine `s1` with them freed (related
to `m1`), and `lend`'s engine, `s1` with the slot tables of `s`. -/
structure Lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (released : receive6.Released S) (m1 : IpSpec.Machine)
    (c : U64) (s1 : engine.Ip B Q S F H) : Prop where
  lend : receive6.Ip.lend inst s released =
    ok (c, { s1 with slots := s.slots, slot_chain := s.slot_chain, fragments := s.fragments })
  freed : receive6.Ip.free_released inst s released = ok s1
  rel : Rel bytes s1 m1
  same : Freed s s1
  storage : s1.storage.val + c.val = s.storage.val
  /-- From any engine with the tables of `s` and `c` octets of storage,
  `free_released` leaves the tables of `s1` and no storage. -/
  frees : ∀ w : engine.Ip B Q S F H, w.slots = s.slots → w.slot_chain = s.slot_chain →
    w.fragments = s.fragments →
    receive6.Ip.free_released inst { w with storage := c } released =
      ok (freedOf w s1.slots s1.slot_chain s1.fragments 0#u64)

theorem lend_many {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (many : 2 ≤ released.count.val) :
    ∃ c s1, Lent bytes inst s released m1 c s1 := by
  obtain ⟨c, s1, hc, run, le, s1v, rel1, fd, -⟩ :=
    released_charge_spec bytes inst s m m1 rel released rs
  obtain ⟨s', run', -, from'⟩ := free_released_loop_from bytes inst released rs.1
    released.count.val 0#usize s m m1 (by simp) rel (by simpa using rs.frees bytes inst rel)
  unfold receive6.Ip.free_released at run
  rw [run] at run'
  obtain rfl := Result.ok_injective run'
  obtain ⟨l, ch, f, v, e⟩ := fd
  have notLt : ¬ released.count < 2#usize := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
  obtain ⟨i, hi, iv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := c) le)
  have iv' : i.val = s.storage.val - c.val := by simpa using iv.1
  refine ⟨c, s1, ?_, by unfold receive6.Ip.free_released; exact run, rel1, ⟨l, ch, f, v, e⟩,
    by omega, ?_⟩
  · unfold receive6.Ip.lend
    simp only [notLt, ↓reduceIte, hc, bind_ok, hi]
    have : i = s1.storage := UScalar.eq_of_val_eq (by rw [iv', s1v])
    rw [this, e]
  · intro w sv sc sf
    obtain ⟨v', v'v, loop⟩ := from' { w with storage := c } sv sc sf (by simp only; omega)
    unfold receive6.Ip.free_released
    have zero : v' = 0#u64 := UScalar.eq_of_val_eq (by simp only at v'v; rw [v'v]; simp; omega)
    rw [loop, zero]

/-- The tail every last action shares, with two or more completed
reassemblies, against its run from the freed engine `s1`: taken, the
engine it ends in with the slot tables of `s1`; refused, with the slot
tables of `s` and the storage set aside counted again. -/
def nestedTail {Q S F H : Usize} (s s1 : engine.Ip B Q S F H) (c : U64)
    (p : Bool × engine.Ip B Q S F H) : Result (Bool × engine.Ip B Q S F H) :=
  if p.1 then ok (true, freedOf p.2 s1.slots s1.slot_chain s1.fragments p.2.storage) else do
    let i ← p.2.storage + c
    ok (false, freedOf p.2 s.slots s.slot_chain s.fragments i)

/-- `settle` after an action run from `lend`'s engine, which is the action
run from `s1` read with the slot tables of `s` (`reslot`). -/
theorem settle_reslot {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (x : Result (Bool × engine.Ip B Q S F H)) :
    Std.bind (reslot s.slots s.slot_chain s.fragments x) (fun p =>
        Std.bind (receive6.Ip.settle inst p.2 p.1 c released) (fun t => ok (p.1, t))) =
      Std.bind x (nestedTail s s1 c) := by
  have notLt : ¬ released.count < 2#usize := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
  unfold reslot
  rw [Std.bind_assoc]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨r, u⟩ := p
  simp only [bind_ok, nestedTail]
  unfold receive6.Ip.settle
  simp only [notLt, ↓reduceIte]
  cases r with
  | true =>
    simp only [↓reduceIte, bind_ok]
    have fr := lent.frees (freedOf u s.slots s.slot_chain s.fragments u.storage) rfl rfl rfl
    simp only [freedOf] at fr ⊢
    rw [fr]
    simp only [bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, bind_ok, freedOf]

/-! ## The last actions read no slot table

With `END` an action frees nothing and reads no slot table, so run from an
engine with other slot tables and fragments table it does what it does from
`t`, those tables carried along (`reslot`). -/

theorem fits_after_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (a b : U64) :
    reassembly.Ip.fits_after inst (freedOf t l ch f t.storage) a b =
      reassembly.Ip.fits_after inst t a b := rfl

/-- What `hand_up` does to the two queues it reads and writes. -/
def handUp {Q : Usize} (received : fictionet_core.queue.Queue engine.Pending Q)
    (outputs : fictionet_core.queue.Queue (engine.Output B) Q) (o : engine.Output B) :
    Result (Bool × fictionet_core.queue.Queue engine.Pending Q ×
      fictionet_core.queue.Queue (engine.Output B) Q) := do
  let i ← fictionet_core.queue.Queue.impl.len received
  if i >= Q then ok (false, received, outputs)
  else
    let p ← fictionet_core.queue.Queue.push outputs o
    match p.1 with
    | core.result.Result.Ok _ =>
      let p1 ← fictionet_core.queue.Queue.push received engine.Pending.Out
      ok (true, p1.2, p.2)
    | core.result.Result.Err _ => ok (false, received, p.2)

/-- A pair bound in a translation is read through its two projections. -/
theorem uncurry_proj {α β γ : Type} (g : α → β → γ) (p : α × β) :
    Std.uncurry g p = g p.1 p.2 := by
  cases p
  simp

/-- Two runs that differ only in what they carry along (other slot tables and
fragments table, or a whole engine against its two queues): peel the binds
they share, case by case, until both end in the same `ok`. -/
local macro "same_run" : tactic =>
  `(tactic| repeat' (first
    | rfl
    | (simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, bind_ok, uncurry_proj,
        reslot_bind, reslot_ite, reslot_ok])
    | (refine congrArg _ (funext fun _ => ?_))
    | split))

/-- `hand_up` reads and writes the two queues only: the rest of the engine is
carried through as it was. -/
theorem hand_up_split {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (u : engine.Ip B Q S F H) (o : engine.Output B) :
    engine.Ip.hand_up inst u o =
      Std.bind (handUp u.received u.outputs o)
        (fun p => ok (p.1, { u with received := p.2.1, outputs := p.2.2 })) := by
  unfold engine.Ip.hand_up handUp
  simp only [uncurry_proj, Std.bind_assoc]
  refine congrArg _ (funext fun i => ?_)
  split
  · same_run
  · rw [Std.bind_assoc]
    refine congrArg _ (funext fun p => ?_)
    obtain ⟨r, q⟩ := p
    cases r <;> same_run

theorem emit_freeing_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (o : engine.Output B) :
    engine.Ip.emit_freeing inst (freedOf t l ch f t.storage) o types.END =
      reslot l ch f (engine.Ip.emit_freeing inst t o types.END) := by
  unfold engine.Ip.emit_freeing
  simp only [slot_charge_end_of inst _ endS, free_slot_end_of inst _ endS, fits_after_with,
    hand_up_split, Std.bind_assoc, bind_ok, reslot_bind, reslot_ite, reslot_ok]
  same_run

theorem outgoing_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (o : engine.IcmpOutgoing B) :
    receive.Ip.outgoing inst (freedOf t l ch f t.storage) o types.END =
      reslot l ch f (receive.Ip.outgoing inst t o types.END) := by
  unfold receive.Ip.outgoing
  simp only [slot_charge_end_of inst _ endS, free_slot_end_of inst _ endS, fits_after_with,
    bind_ok, reslot_bind, reslot_ite, reslot_ok]
  refine congrArg _ (funext fun i => ?_)
  refine congrArg _ (funext fun charge => ?_)
  refine congrArg _ (funext fun i1 => ?_)
  split
  · rfl
  · refine congrArg _ (funext fun b => ?_)
    split
    · refine congrArg _ (funext fun p => ?_)
      obtain ⟨r, d⟩ := p
      cases r with
      | Ok a =>
        show Std.bind (t.storage + charge) _ = reslot l ch f (Std.bind (t.storage + charge) _)
        rw [reslot_bind]
        simp only [reslot_ok]
      | Err a =>
        show _ = reslot l ch f (ok _)
        rw [reslot_ok]
        rfl
    · rfl

theorem deliver_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (d : engine.Delivery B) :
    receive.Ip.deliver inst (freedOf t l ch f t.storage) d types.END =
      reslot l ch f (receive.Ip.deliver inst t d types.END) := by
  unfold receive.Ip.deliver
  simp only [slot_charge_end_of inst _ endS, free_slot_end_of inst _ endS, fits_after_with,
    bind_ok, reslot_bind, reslot_ite, reslot_ok]
  refine congrArg _ (funext fun i => ?_)
  refine congrArg _ (funext fun one => ?_)
  refine congrArg _ (funext fun i1 => ?_)
  split
  · rfl
  · refine congrArg _ (funext fun b => ?_)
    split
    · rfl
    · split
      · rfl
      · refine congrArg _ (funext fun i2 => ?_)
        refine congrArg _ (funext fun b1 => ?_)
        split
        · refine congrArg _ (funext fun p => ?_)
          obtain ⟨pushed, l', c'⟩ := p
          cases pushed with
          | Ok row =>
            show Std.bind (Array.update t.serials row t.next_serial) _ =
              reslot l ch f (Std.bind (Array.update t.serials row t.next_serial) _)
            rw [reslot_bind]
            refine congrArg _ (funext fun a => ?_)
            rw [reslot_bind]
            refine congrArg _ (funext fun a1 => ?_)
            rw [reslot_bind]
            refine congrArg _ (funext fun i4 => ?_)
            rw [reslot_bind]
            refine congrArg _ (funext fun q => ?_)
            obtain ⟨_, q⟩ := q
            show Std.bind (t.storage + i2) _ = reslot l ch f (Std.bind (t.storage + i2) _)
            rw [reslot_bind]
            simp only [reslot_ok]
          | Err e =>
            show _ = reslot l ch f (ok _)
            rw [reslot_ok]
            rfl
        · rfl

theorem transport_error_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (c : engine.Control B)
    (ipv6 : Bool) :
    receive.Ip.transport_error inst (freedOf t l ch f t.storage) c ipv6 types.END =
      reslot l ch f (receive.Ip.transport_error inst t c ipv6 types.END) := by
  have te : receive.Ip.transport_error_of inst (freedOf t l ch f t.storage) c ipv6 =
      receive.Ip.transport_error_of inst t c ipv6 := rfl
  unfold receive.Ip.transport_error
  rw [te, reslot_bind]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none =>
    show Std.bind (reassembly.Ip.free_slot inst (freedOf t l ch f t.storage) types.END) _ =
      reslot l ch f (Std.bind (reassembly.Ip.free_slot inst t types.END) _)
    rw [free_slot_end_of inst _ endS, free_slot_end_of inst _ endS, bind_ok, bind_ok, reslot_ok]
  | some e =>
    show engine.Ip.emit_freeing inst (freedOf t l ch f t.storage) e types.END =
      reslot l ch f (engine.Ip.emit_freeing inst t e types.END)
    exact emit_freeing_with inst t l ch f endS e

/-- An engine run, read with its slot tables and fragments table set to
`l`, `ch` and `f`. -/
def reslot1 {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (x : Result (engine.Ip B Q S F H)) :
    Result (engine.Ip B Q S F H) := do
  let t ← x
  ok { t with slots := l, slot_chain := ch, fragments := f }

@[simp] theorem reslot1_ok {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F) (t : engine.Ip B Q S F H) :
    reslot1 l ch f (ok t) = ok { t with slots := l, slot_chain := ch, fragments := f } := by
  simp [reslot1]

@[simp] theorem reslot1_bind {α : Type} {Q S F H : Usize}
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (x : Result α)
    (k : α → Result (engine.Ip B Q S F H)) :
    reslot1 l ch f (Std.bind x k) = Std.bind x fun a => reslot1 l ch f (k a) := by
  simp only [reslot1]
  exact Std.bind_assoc _ _ _

@[simp] theorem reslot1_ite {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F) (c : Prop) [Decidable c]
    (x y : Result (engine.Ip B Q S F H)) :
    reslot1 l ch f (if c then x else y) = if c then reslot1 l ch f x else reslot1 l ch f y := by
  split <;> rfl

/-- The queueing of a report once its source is chosen (`error_action`'s
tail, one for both families): every step reads the same fields on both
sides, and every end is the same engine with the tables carried along. -/
local macro "error_tail" : tactic => `(tactic| (
  show Std.bind (types.Held.bytes _ _) _ = reslot1 _ _ _ (Std.bind (types.Held.bytes _ _) _)
  simp only [reslot1_bind]
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun _ => ?_)
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨r1, d⟩ := p
  show Std.bind (core.result.Result.is_ok r1) _ =
    reslot1 _ _ _ (Std.bind (core.result.Result.is_ok r1) _)
  rw [reslot1_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [reslot1_ite]
  split
  · rw [reslot1_bind]
    refine congrArg _ (funext fun _ => ?_)
    first
      | (rw [reslot1_ite]
         split <;> first
           | (rw [reslot1_bind]; refine congrArg _ (funext fun _ => ?_); rw [reslot1_ok])
           | rw [reslot1_ok])
      | (rw [reslot1_bind]; refine congrArg _ (funext fun _ => ?_); rw [reslot1_ok])
      | rw [reslot1_ok]
  · rw [reslot1_ok]))

theorem error_action_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (r : engine.Report B) (quote : engine.Quote) :
    engine.Ip.error_action inst (freedOf t l ch f t.storage) r quote =
      reslot1 l ch f (engine.Ip.error_action inst t r quote) := by
  have es : engine.Ip.error_source inst (freedOf t l ch f t.storage) r =
      engine.Ip.error_source inst t r := rfl
  unfold engine.Ip.error_action
  rw [es]
  split
  · rw [reslot1_ite]
    split
    · rw [reslot1_ok]
    · rw [reslot1_ite]
      split
      · rw [reslot1_ok]
      · rw [reslot1_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o with
        | none =>
          show ok _ = reslot1 l ch f (ok _)
          rw [reslot1_ok]
        | some s => error_tail
  · rw [reslot1_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none =>
      show ok _ = reslot1 l ch f (ok _)
      rw [reslot1_ok]
    | some s => error_tail

theorem reslot1_taken {Q S F H : Usize} (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F)
    (x : Result (engine.Ip B Q S F H)) :
    Std.bind (reslot1 l ch f x) (fun t => ok (true, t)) =
      reslot l ch f (Std.bind x fun t => ok (true, t)) := by
  unfold reslot1 reslot
  rw [Std.bind_assoc, Std.bind_assoc]
  refine congrArg _ (funext fun t => ?_)
  simp only [bind_ok]

theorem report_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (r : engine.Report B) :
    receive.Ip.report inst (freedOf t l ch f t.storage) r types.END =
      reslot l ch f (receive.Ip.report inst t r types.END) := by
  unfold receive.Ip.report
  rw [slot_charge_end_of inst _ endS, slot_charge_end_of inst _ endS, bind_ok, bind_ok,
    error_goes_with, reslot_bind]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none =>
    show Std.bind (reassembly.Ip.free_slot inst (freedOf t l ch f t.storage) types.END) _ =
      reslot l ch f (Std.bind (reassembly.Ip.free_slot inst t types.END) _)
    rw [free_slot_end_of inst _ endS, free_slot_end_of inst _ endS, bind_ok, bind_ok, reslot_ok]
  | some octets =>
    show Std.bind (fictionet_core.deque.Deque.impl.len t.icmp) _ =
      reslot l ch f (Std.bind (fictionet_core.deque.Deque.impl.len t.icmp) _)
    rw [reslot_bind]
    refine congrArg _ (funext fun i => ?_)
    rw [reslot_ite]
    split
    · rw [reslot_ok]
    · rw [fits_after_with, reslot_bind]
      refine congrArg _ (funext fun b => ?_)
      rw [reslot_ite]
      split
      · rw [free_slot_end_of inst _ endS, free_slot_end_of inst _ endS, bind_ok, bind_ok,
          error_action_with inst t l ch f r engine.Quote.Longest, reslot1_taken]
      · rw [error_goes_with, reslot_bind]
        refine congrArg _ (funext fun o1 => ?_)
        cases o1 with
        | none =>
          show ok _ = reslot l ch f (ok _)
          rw [reslot_ok]
        | some octets1 =>
          show Std.bind (reassembly.Ip.fits_after inst (freedOf t l ch f t.storage) octets1 0#u64) _ =
            reslot l ch f (Std.bind (reassembly.Ip.fits_after inst t octets1 0#u64) _)
          rw [fits_after_with, reslot_bind]
          refine congrArg _ (funext fun b1 => ?_)
          rw [reslot_ite]
          split
          · rw [free_slot_end_of inst _ endS, free_slot_end_of inst _ endS, bind_ok, bind_ok,
              error_action_with inst t l ch f r engine.Quote.Shortest, reslot1_taken]
          · rw [reslot_ok]

/-- The walk over the kept sent packets for an IPv6 quote reads only them. -/
theorem sent_named6_loop_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (q : Slice U8) (i found : Usize) :
    pmtu.Ip.sent_named6_loop inst (freedOf s l ch f v) q i found =
      pmtu.Ip.sent_named6_loop inst s q i found := by
  suffices h : ∀ k (i found : Usize), s.sent.len.val - i.val = k →
      pmtu.Ip.sent_named6_loop inst (freedOf s l ch f v) q i found =
        pmtu.Ip.sent_named6_loop inst s q i found from h _ i found rfl
  intro k
  induction k with
  | zero =>
    intro i found hk
    have hi : ¬ i.val < s.sent.len.val := by omega
    rw [pmtu.Ip.sent_named6_loop, pmtu.Ip.sent_named6_loop]
    simp [fictionet_core.deque.Deque.impl.len, hi]
  | succ k ih =>
    intro i found hk
    have hi : i < s.sent.len := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [pmtu.Ip.sent_named6_loop, pmtu.Ip.sent_named6_loop]
    have sm : ∀ j c, pmtu.Ip.sent_matches6 inst (freedOf s l ch f v) j c =
        pmtu.Ip.sent_matches6 inst s j c := fun _ _ => rfl
    simp only [fictionet_core.deque.Deque.impl.len, bind_ok, hi, ↓reduceIte, h2, sm]
    refine congrArg _ (funext fun found1 => ?_)
    exact ih i2 found1 (by simp at v2; omega)

theorem put_estimate_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (at_ : Usize)
    (updated : engine.PathMtu) (noticed : Bool) (error : Option (engine.Output B)) :
    pmtu.Ip.put_estimate inst (freedOf t l ch f t.storage) at_ updated noticed error types.END =
      reslot l ch f (pmtu.Ip.put_estimate inst t at_ updated noticed error types.END) := by
  unfold pmtu.Ip.put_estimate
  rw [slot_charge_end_of inst _ endS, slot_charge_end_of inst _ endS,
    free_slot_end_of inst _ endS, free_slot_end_of inst _ endS]
  simp only [bind_ok, fits_after_with, reslot_bind, reslot_ite, reslot_ok]
  refine congrArg _ (funext fun added => ?_)
  refine congrArg _ (funext fun notice => ?_)
  refine congrArg _ (funext fun i => ?_)
  refine congrArg _ (funext fun i1 => ?_)
  refine congrArg _ (funext fun outputs => ?_)
  refine congrArg _ (funext fun i2 => ?_)
  refine congrArg _ (funext fun i3 => ?_)
  refine congrArg _ (funext fun charge => ?_)
  refine congrArg _ (funext fun i4 => ?_)
  refine congrArg _ (funext fun i5 => ?_)
  split
  · rfl
  · refine congrArg _ (funext fun b => ?_)
    split
    · rfl
    · refine congrArg _ (funext fun b1 => ?_)
      split
      · cases noticed <;> cases error <;> (try simp only [hand_up_split]) <;> same_run
      · rfl

theorem too_big6_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (endS : types.END ≥ S) (c : engine.Control B) :
    pmtu.Ip.too_big6 inst (freedOf t l ch f t.storage) c types.END =
      reslot l ch f (pmtu.Ip.too_big6 inst t c types.END) := by
  have pe : ∀ at_ src dst tos, pmtu.Ip.path_entry inst (freedOf t l ch f t.storage) at_ src dst tos =
      pmtu.Ip.path_entry inst t at_ src dst tos := fun _ _ _ _ => rfl
  have teo : ∀ c ipv6, receive.Ip.transport_error_of inst (freedOf t l ch f t.storage) c ipv6 =
      receive.Ip.transport_error_of inst t c ipv6 := fun _ _ => rfl
  unfold pmtu.Ip.too_big6 pmtu.Ip.sent_named6 pmtu.Ip.path_index
  simp only [sent_named6_loop_with, path_index_loop_with, pe, teo, reslot_bind, reslot_ite,
    free_slot_end_of inst _ endS, bind_ok, reslot_ok]
  repeat (first
    | exact put_estimate_with inst t l ch f endS _ _ _ _
    | refine congrArg _ (funext fun _ => ?_)
    | split
    | with_reducible rfl)

/-! ## The packet's last action with two or more completed reassemblies

Each of `receive6`'s last actions, with two or more completed reassemblies
released, is the same action from the engine with them freed and nothing
released, followed by `settled`: taken, as it is; refused, the storage set
aside counted again and the slot tables of `s` back. -/

/-- What follows the action from the freed engine. -/
def settled {Q S F H : Usize} (s : engine.Ip B Q S F H) (c : U64)
    (p : Bool × engine.Ip B Q S F H) : Result (Bool × engine.Ip B Q S F H) :=
  if p.1 then ok p else do
    let i ← p.2.storage + c
    ok (false, freedOf p.2 s.slots s.slot_chain s.fragments i)

/-- The tail of an action run from `lend`'s engine, which leaves the slot
tables of the freed engine `s1` as they are. -/
theorem lent_tail {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (x : Result (Bool × engine.Ip B Q S F H))
    (keeps : x = reslot s1.slots s1.slot_chain s1.fragments x)
    (K : Bool × engine.Ip B Q S F H → Result (Bool × engine.Ip B Q S F H))
    (hK : ∀ p, K p = Std.bind (receive6.Ip.settle inst p.2 p.1 c released) (fun t => ok (p.1, t)))
    (K' : Bool × engine.Ip B Q S F H → Result (Bool × engine.Ip B Q S F H))
    (hK' : ∀ p, K' p = ok p) :
    Std.bind (reslot s.slots s.slot_chain s.fragments x) K = Std.bind (Std.bind x K') (settled s c) := by
  have eK : K = fun p => Std.bind (receive6.Ip.settle inst p.2 p.1 c released)
      (fun t => ok (p.1, t)) := funext hK
  have eK' : K' = fun p => ok p := funext hK'
  subst eK eK'
  rw [settle_reslot bytes inst lent many x, Std.bind_assoc]
  conv => rhs; rw [keeps]
  unfold reslot
  rw [Std.bind_assoc]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨r, u⟩ := p
  simp only [bind_ok, nestedTail, settled]
  cases r with
  | true => rfl
  | false => rfl

theorem lent_tail' {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (x : Result (Bool × engine.Ip B Q S F H))
    (keeps : x = reslot s1.slots s1.slot_chain s1.fragments x)
    (K : Bool × engine.Ip B Q S F H → Result (Bool × engine.Ip B Q S F H))
    (hK : ∀ p, K p = Std.bind (receive6.Ip.settle inst p.2 p.1 c released) (fun t => ok (p.1, t)))
    (K' : Bool × engine.Ip B Q S F H → Result (Bool × engine.Ip B Q S F H))
    (hK' : ∀ p, K' p = settled s c p) :
    Std.bind (reslot s.slots s.slot_chain s.fragments x) K = Std.bind x K' := by
  rw [lent_tail bytes inst lent many x keeps K hK (fun p => ok p) (fun _ => rfl), Std.bind_assoc]
  refine congrArg _ (funext fun p => ?_)
  rw [bind_ok, hK']

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (x y : Result α) (k : α → Result β) :
    Std.bind (if c then x else y) k = if c then Std.bind x k else Std.bind y k := by
  split <;> rfl

/-- The descent through an action with two or more completed reassemblies:
both sides read the same fields; a freeing end is `free_released`; the
action's end is `lend`, the action `act` from the engine with the slot
tables of `s` (its frame lemma `fr`), and `settle`. -/
local macro "nested_descend" fr:term "from" s:term "to" s1:term "with" t:tacticSeq : tactic => `(tactic| (
  repeat (first
    | ($t)
    | (rw [‹Lent _ _ _ _ _ _ _›.freed, free_released_none]
       simp only [bind_ok, settled, ↓reduceIte])
    | (rw [‹Lent _ _ _ _ _ _ _›.lend, lend_none, bind_ok, bind_ok]
       show Std.bind (receive6.Released.alone _) _ =
         Std.bind (Std.bind (receive6.Released.alone (receive6.Released.NONE _)) _) _
       rw [alone_many _ ‹2 ≤ _›, alone_none, bind_ok, bind_ok,
         $fr _ $s1 ($s).slots ($s).slot_chain ($s).fragments ‹types.END ≥ _›]
       exact lent_tail _ _ ‹Lent _ _ _ _ _ _ _› ‹2 ≤ _› _
         ($fr _ $s1 ($s1).slots ($s1).slot_chain ($s1).fragments ‹types.END ≥ _› _) _
         (fun p => by obtain ⟨a, b⟩ := p; rfl) _
         (fun p => by obtain ⟨a, b⟩ := p; (try simp only [settle_none, bind_ok]); (try rfl)))
    | simp only [Std.bind_assoc, bind_ite]
    | refine congrArg _ (funext fun _ => ?_)
    | split
    | with_reducible rfl
    | simp only [bind_ok, settled, ↓reduceIte])))

/-- `emit_released` with two or more completed reassemblies. -/
theorem emit_released_lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (endS : types.END ≥ S) (o : engine.Output B) :
    receive6.Ip.emit_released inst s o released =
      Std.bind (receive6.Ip.emit_released inst s1 o (receive6.Released.NONE S)) (settled s c) := by
  have fr := emit_freeing_with inst s1 s.slots s.slot_chain s.fragments endS o
  have kp := emit_freeing_with inst s1 s1.slots s1.slot_chain s1.fragments endS o
  unfold receive6.Ip.emit_released
  rw [lent.lend, lend_none, bind_ok, bind_ok]
  show Std.bind (receive6.Released.alone released) _ =
    Std.bind (Std.bind (receive6.Released.alone (receive6.Released.NONE S)) _) _
  rw [alone_many released many, alone_none, bind_ok, bind_ok]
  show Std.bind (engine.Ip.emit_freeing inst (freedOf s1 s.slots s.slot_chain s.fragments s1.storage)
      o types.END) _ = Std.bind (Std.bind (engine.Ip.emit_freeing inst s1 o types.END) _) _
  rw [fr]
  exact lent_tail bytes inst lent many _ kp _ (fun p => by obtain ⟨a, b⟩ := p; rfl) _
    (fun p => by obtain ⟨a, b⟩ := p; simp [settle_none])

set_option linter.unusedTactic false in
/-- `echo6` with two or more completed reassemblies. -/
theorem echo6_lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (endS : types.END ≥ S) (ctl : engine.Control B) :
    receive6.Ip.echo6 inst s ctl released =
      Std.bind (receive6.Ip.echo6 inst s1 ctl (receive6.Released.NONE S)) (settled s c) := by
  obtain ⟨L, C, Fr, V, e⟩ := lent.same
  have hcfg : s1.config = s.config := by rw [e]
  have hhop : s1.hop_limit = s.hop_limit := by rw [e]
  unfold receive6.Ip.echo6
  simp only [hcfg, hhop, Std.bind_assoc, bind_ite]
  nested_descend outgoing_with from s to s1 with fail "no lemma"

/-- `lent_tail` for `icmp6`'s error arm, whose action hands its pair back
swapped. -/
theorem lent_tail_swap {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (x : Result (Bool × engine.Ip B Q S F H))
    (keeps : x = reslot s1.slots s1.slot_chain s1.fragments x)
    (K : engine.Ip B Q S F H × Bool → Result (Bool × engine.Ip B Q S F H))
    (hK : ∀ t r, K (t, r) = Std.bind (receive6.Ip.settle inst t r c released) (fun u => ok (r, u)))
    (K' : engine.Ip B Q S F H × Bool → Result (Bool × engine.Ip B Q S F H))
    (hK' : ∀ t r, K' (t, r) = ok (r, t)) :
    Std.bind (Std.bind (reslot s.slots s.slot_chain s.fragments x) (fun q => ok (q.2, q.1))) K =
      Std.bind (Std.bind (Std.bind x (fun q => ok (q.2, q.1))) K') (settled s c) := by
  calc Std.bind (Std.bind (reslot s.slots s.slot_chain s.fragments x) (fun q => ok (q.2, q.1))) K
      = Std.bind (reslot s.slots s.slot_chain s.fragments x) (fun q => K (q.2, q.1)) := by
        rw [Std.bind_assoc]
        refine congrArg _ (funext fun q => ?_)
        rw [bind_ok]
    _ = Std.bind (Std.bind x (fun q => ok q)) (settled s c) :=
        lent_tail bytes inst lent many x keeps _ (fun p => hK p.2 p.1) _ (fun _ => rfl)
    _ = Std.bind (Std.bind (Std.bind x (fun q => ok (q.2, q.1))) K') (settled s c) := by
        simp only [Std.bind_assoc, bind_ok, hK']

/-- `icmp6` with two or more completed reassemblies. -/
theorem icmp6_lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (endS : types.END ≥ S) (ctl : engine.Control B) (kind : U8) :
    receive6.Ip.icmp6 inst s ctl kind released =
      Std.bind (receive6.Ip.icmp6 inst s1 ctl kind (receive6.Released.NONE S)) (settled s c) := by
  unfold receive6.Ip.icmp6
  simp only [bind_ite]
  split
  · exact echo6_lent bytes inst lent many endS ctl
  · split
    · exact emit_released_lent bytes inst lent many endS _
    · split
      · rw [lent.lend, lend_none, bind_ok, bind_ok]
        show (if (kind = 2#u8) && s1.config.discover6 then _ else _) =
          Std.bind (if (kind = 2#u8) && s1.config.discover6 then _ else _) _
        rw [bind_ite]
        split
        · show Std.bind (Std.bind (receive6.Released.alone released) _) _ =
            Std.bind (Std.bind (Std.bind (receive6.Released.alone (receive6.Released.NONE S)) _) _) _
          rw [alone_many released many, alone_none, bind_ok, bind_ok,
            too_big6_with inst s1 s.slots s.slot_chain s.fragments endS]
          exact lent_tail_swap bytes inst lent many _
            (too_big6_with inst s1 s1.slots s1.slot_chain s1.fragments endS _) _
            (fun t r => rfl) _
            (fun t r => by (try simp only [bind_ok, settle_none]); (try rfl))
        · show Std.bind (Std.bind (receive6.Released.alone released) _) _ =
            Std.bind (Std.bind (Std.bind (receive6.Released.alone (receive6.Released.NONE S)) _) _) _
          rw [alone_many released many, alone_none, bind_ok, bind_ok,
            transport_error_with inst s1 s.slots s.slot_chain s.fragments endS]
          exact lent_tail_swap bytes inst lent many _
            (transport_error_with inst s1 s1.slots s1.slot_chain s1.fragments endS _ _) _
            (fun t r => rfl) _
            (fun t r => by (try simp only [bind_ok, settle_none]); (try rfl))
      · exact emit_released_lent bytes inst lent many endS _

/-- `control6` with two or more completed reassemblies. -/
theorem control6_lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (endS : types.END ≥ S) (ctl : engine.Control B) (src dst : U128) :
    receive6.Ip.control6 inst s ctl src dst released =
      Std.bind (receive6.Ip.control6 inst s1 ctl src dst (receive6.Released.NONE S))
        (settled s c) := by
  unfold receive6.Ip.control6
  simp only [Std.bind_assoc, bind_ite]
  nested_descend deliver_with from s to s1 with
    (first
      | exact emit_released_lent bytes inst lent many endS _
      | exact icmp6_lent bytes inst lent many endS _ _)

/-- `dispatch6` with two or more completed reassemblies. -/
theorem dispatch6_lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (endS : types.END ≥ S) (packet : B) (at_ : receive6.Walking) (protocol : U8)
    (position : Usize) :
    receive6.Ip.dispatch6 inst s packet at_ protocol position released =
      Std.bind (receive6.Ip.dispatch6 inst s1 packet at_ protocol position
        (receive6.Released.NONE S)) (settled s c) := by
  obtain ⟨L, C, Fr, V, e⟩ := lent.same
  have sd : ∀ d, receive.Ip.spec_dest6 inst s1 d = receive.Ip.spec_dest6 inst s d := by
    intro d; rw [e]; rfl
  have mr : ∀ p lim g x, receive.Ip.may_report6 inst s1 p lim g x =
      receive.Ip.may_report6 inst s p lim g x := by
    intro p lim g x; rw [e]; rfl
  unfold receive6.Ip.dispatch6
  simp only [sd, mr, Std.bind_assoc, bind_ite]
  nested_descend deliver_with from s to s1 with
    (first
      | exact emit_released_lent bytes inst lent many endS _
      | exact control6_lent bytes inst lent many endS _ _ _)

set_option linter.unusedTactic false in
/-- `problem6` with two or more completed reassemblies. -/
theorem problem6_lent {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) (many : 2 ≤ released.count.val)
    (endS : types.END ≥ S) (packet : B) (at_ : receive6.Walking) (code : U8) (pointer : Usize)
    (exempt : Bool) :
    receive6.Ip.problem6 inst s packet at_ code pointer exempt released =
      Std.bind (receive6.Ip.problem6 inst s1 packet at_ code pointer exempt
        (receive6.Released.NONE S)) (settled s c) := by
  obtain ⟨L, C, Fr, V, e⟩ := lent.same
  have mr : ∀ p lim g x, receive.Ip.may_report6 inst s1 p lim g x =
      receive.Ip.may_report6 inst s p lim g x := by
    intro p lim g x; rw [e]; rfl
  unfold receive6.Ip.problem6
  simp only [mr, Std.bind_assoc, bind_ite]
  nested_descend report_with from s to s1 with fail "no lemma"

/-! ## The spec step, with two or more completed reassemblies -/

/-- A refusal from the freed engine, settled: the engine as it was. -/
theorem settled_refused {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {s s1 : engine.Ip B Q S F H} {released : receive6.Released S} {m1 : IpSpec.Machine} {c : U64}
    (lent : Lent bytes inst s released m1 c s1) :
    settled s c (false, s1) = ok (false, s) := by
  obtain ⟨L, C, Fr, V, e⟩ := lent.same
  have sum := lent.storage
  obtain ⟨i, hi, iv⟩ := ok_of_spec (U64.add_spec (x := s1.storage) (y := c) (by scalar_tac))
  have iv' : i = s.storage := UScalar.eq_of_val_eq (by have := iv; omega)
  simp only [settled, Bool.false_eq_true, ↓reduceIte, hi, bind_ok, iv']
  subst e
  rfl

/-- `Dispatched6` with two or more completed reassemblies: from what the
dispatch gives from the freed engine with nothing released. -/
theorem dispatch6_many {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (many : 2 ≤ released.count.val) (packet : B) (at_ : receive6.Walking) (pr : U8)
    (pos : Usize) (inp : Input6 bytes packet at_ pos)
    (arms : ∀ s1, Rel bytes s1 m1 → Freed s s1 → Dispatch6Arms bytes inst s1 m1) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ pr pos released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val pr.val pos.val
        at_.fragmented at_.group r s' := by
  obtain ⟨c, s1, lent⟩ := lend_many bytes inst s m m1 rel released rs many
  have endS := end_ge rel
  obtain ⟨r, u, run, cfg', hs, out⟩ := arms s1 lent.rel lent.same m1 (receive6.Released.NONE S)
    (Released6.start s1 m1) (by simp [receive6.Released.NONE]) packet at_ pr pos inp
  have fc : s1.config = s.config := lent.same.config
  rw [fc] at out
  rw [dispatch6_lent bytes inst lent many endS, run, bind_ok]
  cases r with
  | true =>
    refine ⟨true, u, by simp [settled], cfg'.trans fc, ?_, out⟩
    obtain ⟨L, C, Fr, V, e⟩ := lent.same
    subst e
    exact hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨rfl, d, none⟩ := out
    exact ⟨false, s, settled_refused bytes inst lent, rfl, HandlesStep.refl s,
      by simpa using (⟨rfl, d, none⟩ : s = s ∧ _ ∧ _)⟩

/-- `Problem6Goes` with two or more completed reassemblies. -/
theorem problem6_goes_many {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (many : 2 ≤ released.count.val) (packet : B) (at_ : receive6.Walking) :
    Problem6Goes bytes inst s m1 packet at_ released := by
  intro code pointer exempt header inside
  obtain ⟨c, s1, lent⟩ := lend_many bytes inst s m m1 rel released rs many
  have endS := end_ge rel
  obtain ⟨r, u, run, cfg', hs, out⟩ := problem6_spec bytes laws s1 m1 m1 lent.rel packet at_
    code pointer exempt (receive6.Released.NONE S) (Released6.start s1 m1)
    (by simp [receive6.Released.NONE]) header inside
  have fc : s1.config = s.config := lent.same.config
  rw [fc] at out
  rw [problem6_lent bytes inst lent many endS, run, bind_ok]
  rcases out with ⟨rfl, after, drain, fits, rel'⟩ | ⟨rfl, rfl, d, none⟩
  · refine ⟨true, u, by simp [settled], cfg'.trans fc, ?_, .inl ⟨rfl, after, drain, fits, rel'⟩⟩
    obtain ⟨L, C, Fr, V, e⟩ := lent.same
    subst e
    exact hs
  · exact ⟨false, s, settled_refused bytes inst lent, rfl, HandlesStep.refl s,
      .inr ⟨rfl, rfl, d, none⟩⟩

/-- `Problem6Goes` with at most one completed reassembly. -/
theorem problem6_goes_small {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (packet : B) (at_ : receive6.Walking) :
    Problem6Goes bytes inst s m1 packet at_ released :=
  fun code pointer exempt header inside =>
    problem6_spec bytes laws s m m1 rel packet at_ code pointer exempt released rs small header
      inside

/-- `Problem6Goes` at every point of the walk. -/
theorem problem6_goes {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1) (packet : B)
    (at_ : receive6.Walking) :
    Problem6Goes bytes inst s m1 packet at_ released := by
  rcases Nat.lt_or_ge released.count.val 2 with small | many
  · exact problem6_goes_small bytes laws s m m1 rel released rs small packet at_
  · exact problem6_goes_many bytes laws s m m1 rel released rs many packet at_

/-- The spec state the walk stands in keeps the Path MTU table. -/
theorem released6_pathMtu {Q S F H : Usize} {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine}
    {released : receive6.Released S} (rs : Released6 s m released m1) :
    m1.pathMtu = m.pathMtu := by
  obtain ⟨-, -, ks, -, rfl⟩ := rs
  rw [fold_put_none]

end Nested6

end IpRust

#print axioms IpRust.slot_charge_end_of
#print axioms IpRust.free_slot_end_of
#print axioms IpRust.free_slot_from
#print axioms IpRust.free_released_loop_from
#print axioms IpRust.alone_many
#print axioms IpRust.alone_none
#print axioms IpRust.lend_none
#print axioms IpRust.settle_none
#print axioms IpRust.free_released_none
#print axioms IpRust.lend_many
#print axioms IpRust.settle_reslot
#print axioms IpRust.fits_after_with
#print axioms IpRust.emit_freeing_with
#print axioms IpRust.outgoing_with
#print axioms IpRust.deliver_with
#print axioms IpRust.transport_error_with
#print axioms IpRust.error_action_with
#print axioms IpRust.reslot1_taken
#print axioms IpRust.report_with
#print axioms IpRust.sent_named6_loop_with
#print axioms IpRust.put_estimate_with
#print axioms IpRust.too_big6_with
#print axioms IpRust.lent_tail
#print axioms IpRust.lent_tail'
#print axioms IpRust.bind_ite
#print axioms IpRust.emit_released_lent
#print axioms IpRust.echo6_lent
#print axioms IpRust.lent_tail_swap
#print axioms IpRust.icmp6_lent
#print axioms IpRust.control6_lent
#print axioms IpRust.dispatch6_lent
#print axioms IpRust.problem6_lent
#print axioms IpRust.settled_refused
#print axioms IpRust.dispatch6_many
#print axioms IpRust.problem6_goes_many
#print axioms IpRust.problem6_goes_small
#print axioms IpRust.problem6_goes
#print axioms IpRust.released6_pathMtu
