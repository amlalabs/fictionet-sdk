module

public import FictionetCore
import all FictionetCore.Groups.table_Table
import all FictionetCore.Groups.table_Table_Insts_CoreDefaultDefault_default
import all FictionetCore.Groups.table_Table_find_loop_body
import all FictionetCore.Groups.table_Table_fold_loop_body
import all FictionetCore.Groups.table_Table_from_rows
import all FictionetCore.Groups.table_Table_get
import all FictionetCore.Groups.table_Table_get_mut
import all FictionetCore.Groups.table_Table_insert
import all FictionetCore.Groups.table_Table_key
import all FictionetCore.Groups.table_Table_remove
import all FictionetCore.Groups.table_Table_vacant_loop_body
import FictionetCore.Groups.table_Table_new
import FictionetCore.Groups.table_Table_new_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeOptionPair_call_once
import all FictionetCore.Groups.table_Table_new

@[expose] public section

/-! # The fixed table

Theorems about the Aeneas translation of `crates/base/core/src/table.rs`, one per
translated function, each stated for every input. The rows of a table `t`
are the list `t.rows.val` (always `N` long); a row is `none` when vacant
and `some (k, v)` when it holds key `k` and value `v`.

A search takes a key test through the `Matches` trait. Its only law is that
the test is a function of the key: `Pure inst w p` says the translated
`matches` for the test `w` returns `p k` on every key `k`.

The last section proves the facts every engine built on the table uses:
changing one row's value leaves every other row and every search as they
were, and a table whose keys are distinct finds each key at its own row.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace TableProofs

variable {K V M : Type} {N : Usize}

/-- Whether row `o` holds a key the test `p` accepts. -/
def hit (p : K → Bool) : Option (K × V) → Bool
  | some e => p e.1
  | none => false

/-- The translated test `w` computes the function `p` of the key. -/
def Pure (inst : table.Matches M K) (w : M) (p : K → Bool) : Prop :=
  ∀ k, inst.matches w k = ok (p k)

/-- The key of a row, when it holds one. -/
def keyOf : Option (K × V) → Option K
  | some e => some e.1
  | none => none

/-- The value of a row, when it holds one. -/
def valueOf : Option (K × V) → Option V
  | some e => some e.2
  | none => none

/-- Row `o` with its value replaced by `x`, when it holds one. -/
def putValue (x : Option V) : Option (K × V) → Option (K × V)
  | some e => some (e.1, x.getD e.2)
  | none => none

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem rows_length (t : table.Table K V N) : t.rows.val.length = N.val := t.rows.property

theorem index_eq (t : table.Table K V N) (i : Usize) (h : i.val < t.rows.val.length) :
    Array.index_usize t.rows i = ok t.rows.val[i.val] := by
  simp [Array.index_usize, List.getElem?_eq_getElem h]

/-! ## One theorem per translated function -/

theorem from_rows_spec (rows : Array (Option (K × V)) N) :
    table.Table.from_rows rows = ok { rows } := by
  rfl

theorem new_spec (K V : Type) (N : Usize) :
    ∃ t, table.Table.new K V N = ok t ∧ t.rows.val = List.replicate N.val none := by
  unfold table.Table.new
  have hs := core.array.from_fn.spec N
    (table.Table.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPair K V N) ()
    (fun _ _ => True) (fun _ (o : Option (K × V)) => o = none) trivial
    (fun i g _ _ => by
      simp [table.Table.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPair.call_mut])
  obtain ⟨a, ha, hav⟩ := ok_of_spec hs
  refine ⟨{ rows := a }, by simp [ha], ?_⟩
  apply List.ext_getElem
  · simp [a.property]
  · intro j h1 _
    simp [hav j h1]

theorem default_spec (K V : Type) (N : Usize) :
    ∃ t, table.Table.Insts.CoreDefaultDefault.default K V N = ok t ∧
      t.rows.val = List.replicate N.val none :=
  new_spec K V N

/-- The one loop shape both searches translate to: from row `i` on, test
each row with `test` and stop at the first it accepts. -/
def scanBody (t : table.Table K V N) (test : Option (K × V) → Result Bool) (i : Usize) :
    Result (ControlFlow Usize (Option Usize)) :=
  if i < N then do
    let o ← Array.index_usize t.rows i
    let b ← test o
    if b then ok (ControlFlow.done (some i))
    else do
      let i1 ← i + 1#usize
      ok (ControlFlow.cont i1)
  else ok (ControlFlow.done none)

theorem scan_spec (t : table.Table K V N) (test : Option (K × V) → Result Bool)
    (q : Option (K × V) → Bool) (hq : ∀ o, test o = ok (q o)) :
    ∀ (k : Nat) (i : Usize), N.val - i.val = k → i.val ≤ N.val →
      (∀ j (hj : j < t.rows.val.length), j < i.val → q t.rows.val[j] = false) →
      ∃ r, loop (scanBody t test) i = ok r ∧ r.map (·.val) = t.rows.val.findIdx? q := by
  intro k
  induction k with
  | zero =>
    intro i hk hle hbefore
    rw [loop]
    have hn : ¬ i < N := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [scanBody, hn, ↓reduceIte, bind_ok]
    refine ⟨none, rfl, ?_⟩
    rw [Option.map_none, eq_comm, List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hbefore j hj (by rw [rows_length] at hj; omega)
  | succ k ih =>
    intro i hk hle hbefore
    have hlt : i.val < N.val := by omega
    have hlt' : i < N := (UScalar.lt_equiv _ _).mpr hlt
    have hlen : i.val < t.rows.val.length := by rw [rows_length]; exact hlt
    rw [loop]
    simp only [scanBody, hlt', ↓reduceIte, index_eq t i hlen, bind_ok, hq]
    cases hh : q t.rows.val[i.val] with
    | true =>
      simp only [↓reduceIte, bind_ok]
      refine ⟨some i, rfl, ?_⟩
      rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem]
      exact ⟨hlen, hh, fun j hj => by simpa using hbefore j (by omega) hj⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hi1v
      simp only [hi1, bind_ok]
      exact ih i1 (by omega) (by omega) (fun j hj hji => by
        by_cases hja : j = i.val
        · subst hja; exact hh
        · exact hbefore j hj (by omega))

/-- One step of `find`'s loop, for a test that computes `p`. -/
theorem find_body_eq (inst : table.Matches M K) (t : table.Table K V N) (w : M)
    (p : K → Bool) (hp : Pure inst w p) :
    table.Table.find_loop.body inst t w = scanBody t (fun o => ok (hit p o)) := by
  have test : (fun o : Option (K × V) => (match o with
      | none => ok false
      | some e => inst.matches w e.1 : Result Bool)) = fun o => ok (hit p o) := by
    funext o; cases o with
    | none => rfl
    | some e => simp [hit, hp e.1]
  rw [← test]; rfl

/-- `find`'s loop ends when its step does. -/
theorem find_loop_done {inst : table.Matches M K} {t : table.Table K V N} {w : M} {i : Usize}
    {r : Option Usize} (step : table.Table.find_loop.body inst t w i = ok (.done r)) :
    table.Table.find_loop inst t w i = ok r := by
  simp only [table.Table.find_loop]
  rw [loop]; simp [step]

/-- It goes on from where its step leaves off. -/
theorem find_loop_next {inst : table.Matches M K} {t : table.Table K V N} {w : M} {i j : Usize}
    {r : Option Usize} (step : table.Table.find_loop.body inst t w i = ok (.cont j))
    (rest : table.Table.find_loop inst t w j = ok r) :
    table.Table.find_loop inst t w i = ok r := by
  simp only [table.Table.find_loop] at rest ⊢
  rw [loop]; simpa [step] using rest

theorem find_spec (inst : table.Matches M K) (t : table.Table K V N) (w : M)
    (p : K → Bool) (hp : Pure inst w p) :
    ∃ r, table.Table.find inst t w = ok r ∧ r.map (·.val) = t.rows.val.findIdx? (hit p) := by
  obtain ⟨r, hr, hrv⟩ := scan_spec t _ (hit p) (fun _ => rfl) _ 0#usize rfl (by simp)
    (fun _ _ h => by simp at h)
  refine ⟨r, ?_, hrv⟩
  simp only [table.Table.find, table.Table.find_loop, find_body_eq inst t w p hp]
  exact hr

/-- The translated step `f` computes the function `g` of the accumulator
and the row's key and value. -/
def PureFold {F A : Type} (inst : table.Fold F K V A) (f : F) (g : A → K → V → A) : Prop :=
  ∀ acc k v, inst.row f acc k v = ok (g acc k v)

/-- One row of a fold: vacant rows leave the accumulator. -/
def foldRow {A : Type} (g : A → K → V → A) (acc : A) : Option (K × V) → A
  | some e => g acc e.1 e.2
  | none => acc

theorem fold_loop_spec {F A : Type} (inst : table.Fold F K V A) (t : table.Table K V N) (f : F)
    (g : A → K → V → A) (hg : PureFold inst f g) :
    ∀ (k : Nat) (i : Usize) (acc : A), N.val - i.val = k → i.val ≤ N.val →
      table.Table.fold_loop inst t f acc i = ok ((t.rows.val.drop i.val).foldl (foldRow g) acc) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk hle
    unfold table.Table.fold_loop
    rw [loop]
    have hn : ¬ i < N := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    have hdrop : t.rows.val.drop i.val = [] := by
      rw [List.drop_eq_nil_iff, rows_length]; omega
    simp only [table.Table.fold_loop.body, hn, ↓reduceIte, bind_ok, hdrop, List.foldl_nil]
  | succ k ih =>
    intro i acc hk hle
    have hlt : i.val < N.val := by omega
    have hlt' : i < N := (UScalar.lt_equiv _ _).mpr hlt
    have hlen : i.val < t.rows.val.length := by rw [rows_length]; exact hlt
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hi1v
    have hbody : table.Table.fold_loop.body inst t f acc i =
        ok (ControlFlow.cont (foldRow g acc t.rows.val[i.val], i1)) := by
      simp only [table.Table.fold_loop.body, hlt', ↓reduceIte, index_eq t i hlen, bind_ok]
      cases hr : t.rows.val[i.val] with
      | none => simp [foldRow, hi1]
      | some e =>
        obtain ⟨k1, v1⟩ := e
        simp [foldRow, hg acc k1 v1, hi1]
    have hrest := ih i1 (foldRow g acc t.rows.val[i.val]) (by omega) (by omega)
    unfold table.Table.fold_loop at hrest ⊢
    rw [loop]
    simp only [hbody, bind_ok]
    rw [hrest, List.drop_eq_getElem_cons hlen, List.foldl_cons, ← hi1v]

/-- A fold carries the accumulator through every row, first row first;
vacant rows leave it as it was. -/
theorem fold_spec {F A : Type} (inst : table.Fold F K V A) (t : table.Table K V N) (f : F)
    (g : A → K → V → A) (hg : PureFold inst f g) (start : A) :
    table.Table.fold inst t f start = ok (t.rows.val.foldl (foldRow g) start) := by
  have h := fold_loop_spec inst t f g hg _ 0#usize start rfl (by simp)
  simpa [table.Table.fold] using h

theorem vacant_spec (t : table.Table K V N) :
    ∃ r, table.Table.vacant t = ok r ∧ r.map (·.val) = t.rows.val.findIdx? Option.isNone := by
  have hbody : table.Table.vacant_loop.body t =
      scanBody t (fun o => ok (core.option.Option.is_none o)) := by
    funext i; simp [table.Table.vacant_loop.body, scanBody]
  obtain ⟨r, hr, hrv⟩ := scan_spec t _ Option.isNone (fun o => rfl) _ 0#usize rfl (by simp)
    (fun _ _ h => by simp at h)
  refine ⟨r, ?_, hrv⟩
  simp only [table.Table.vacant, table.Table.vacant_loop, hbody]
  exact hr

theorem key_spec (t : table.Table K V N) (i : Usize) :
    table.Table.key t i = ok ((t.rows.val[i.val]?).bind keyOf) := by
  unfold table.Table.key
  by_cases h : i.val < N.val
  · have hn : ¬ i ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hlen : i.val < t.rows.val.length := by rw [rows_length]; exact h
    simp only [hn, ↓reduceIte, index_eq t i hlen, bind_ok, List.getElem?_eq_getElem hlen,
      Option.bind_some]
    cases t.rows.val[i.val] <;> rfl
  · have hg : i ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    have hnone : t.rows.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff, rows_length]; omega
    simp [hg, hnone]

theorem get_spec (t : table.Table K V N) (i : Usize) :
    table.Table.get t i = ok ((t.rows.val[i.val]?).bind valueOf) := by
  unfold table.Table.get
  by_cases h : i.val < N.val
  · have hn : ¬ i ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hlen : i.val < t.rows.val.length := by rw [rows_length]; exact h
    simp only [hn, ↓reduceIte, index_eq t i hlen, bind_ok, List.getElem?_eq_getElem hlen,
      Option.bind_some]
    cases t.rows.val[i.val] <;> rfl
  · have hg : i ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    have hnone : t.rows.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff, rows_length]; omega
    simp [hg, hnone]

/-- `get_mut` gives the row's value, and writing a value `x` back puts it in
that row and touches nothing else: the key stays, and every other row is
as it was. -/
theorem get_mut_spec (t : table.Table K V N) (i : Usize) :
    ∃ back, table.Table.get_mut t i = ok ((t.rows.val[i.val]?).bind valueOf, back) ∧
      ∀ x, (back x).rows.val = t.rows.val.modify i.val (putValue x) := by
  unfold table.Table.get_mut
  by_cases h : i.val < N.val
  · have hn : ¬ i ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hlen : i.val < t.rows.val.length := by rw [rows_length]; exact h
    simp only [hn, ↓reduceIte, Array.index_mut_usize, index_eq t i hlen,
      List.getElem?_eq_getElem hlen, Option.bind_some]
    have hset : ∀ x, (t.rows.set i (putValue x t.rows.val[i.val])).val =
        t.rows.val.modify i.val (putValue x) := by
      intro x
      rw [Array.set_val_eq]
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        rw [List.getElem_set, List.getElem_modify]
        by_cases hj : i.val = j
        · subst hj; simp
        · simp [hj]
    cases hr : t.rows.val[i.val] with
    | none =>
      simp only [bind_tc_ok, bind_ok, valueOf]
      refine ⟨_, rfl, fun x => ?_⟩
      have := hset x
      rw [hr] at this
      exact this
    | some e =>
      simp only [bind_tc_ok, bind_ok, valueOf]
      refine ⟨_, rfl, fun x => ?_⟩
      have := hset x
      rw [hr] at this
      rw [← this]
      cases x <;> rfl
  · have hg : i ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    have hnone : t.rows.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff, rows_length]; omega
    refine ⟨fun _ => t, by simp [hg, hnone], fun x => ?_⟩
    rw [List.modify_eq_self (by rw [rows_length]; omega)]

/-- `insert` puts the entry in the first vacant row and names it, or, when no
row is vacant, refuses and leaves the table as it was. -/
theorem insert_spec (t : table.Table K V N) (k : K) (v : V) :
    ∃ r t', table.Table.insert t k v = ok (r, t') ∧
      match t.rows.val.findIdx? Option.isNone with
      | none => r = .Err (k, v) ∧ t' = t
      | some j => ∃ i : Usize, i.val = j ∧ r = .Ok i ∧
          t'.rows.val = t.rows.val.set j (some (k, v)) := by
  obtain ⟨o, ho, hov⟩ := vacant_spec t
  unfold table.Table.insert
  simp only [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨_, _, rfl, ?_⟩
    rw [← hov]
    exact ⟨rfl, rfl⟩
  | some i =>
    have hj : t.rows.val.findIdx? Option.isNone = some i.val := by rw [← hov]; rfl
    have hlen : i.val < t.rows.val.length := (List.findIdx?_eq_some_iff_getElem.mp hj).1
    have hlt : i < N := (UScalar.lt_equiv _ _).mpr (by rw [rows_length] at hlen; exact hlen)
    have hupd : ∀ a : Array (Option (K × V)) N, i.val < a.val.length →
        Array.update a i (some (k, v)) = ok (a.set i (some (k, v))) := by
      intro a ha
      simp [Array.update, List.getElem?_eq_getElem ha]
      rfl
    have hset : (t.rows.set i t.rows.val[i.val]).val = t.rows.val := by simp
    have hu : Array.update (t.rows.set i t.rows.val[i.val]) i (some (k, v)) =
        ok (t.rows.set i (some (k, v))) := by
      rw [hupd _ (by simpa using hlen)]
      congr 1
      simp only [Array.eq_iff, Array.set_val_eq, List.set_set]
    simp only [massert, hlt, ↓reduceIte, bind_ok, Array.index_mut_usize,
      index_eq t i hlen, bind_tc_ok]
    refine ⟨.Ok i, { rows := t.rows.set i (some (k, v)) }, by simp [hu], ?_⟩
    rw [hj]
    exact ⟨i, rfl, rfl, by simp⟩

/-- `remove` returns what row `i` held and makes it vacant. -/
theorem remove_spec (t : table.Table K V N) (i : Usize) :
    ∃ t', table.Table.remove t i = ok ((t.rows.val[i.val]?).bind id, t') ∧
      t'.rows.val = t.rows.val.set i.val none := by
  unfold table.Table.remove
  by_cases h : i.val < N.val
  · have hn : ¬ i ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hlen : i.val < t.rows.val.length := by rw [rows_length]; exact h
    simp only [hn, ↓reduceIte, Array.index_mut_usize, index_eq t i hlen, bind_tc_ok, bind_ok,
      core.option.Option.take, List.getElem?_eq_getElem hlen, Option.bind_some, id]
    exact ⟨_, rfl, by simp⟩
  · have hg : i ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    have hnone : t.rows.val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff, rows_length]; omega
    refine ⟨t, by simp [hg, hnone], ?_⟩
    rw [List.set_eq_of_length_le (by rw [rows_length]; omega)]

/-! ## What every engine uses -/

/-- The keys of the rows, in row order. -/
def keys (rows : List (Option (K × V))) : List (Option K) := rows.map keyOf

theorem hit_eq (p : K → Bool) (o : Option (K × V)) : hit p o = (keyOf o).any p := by
  cases o <;> rfl

/-- A search reads keys only: two tables with the same keys in the same rows
give the same answer to every search. -/
theorem find_reads_keys (inst : table.Matches M K) (w : M) (p : K → Bool) (hp : Pure inst w p)
    (t t' : table.Table K V N) (same : keys t.rows.val = keys t'.rows.val) :
    table.Table.find inst t w = table.Table.find inst t' w := by
  obtain ⟨r, hr, hrv⟩ := find_spec inst t w p hp
  obtain ⟨r', hr', hrv'⟩ := find_spec inst t' w p hp
  have hf : ∀ (rows : List (Option (K × V))),
      rows.findIdx? (hit p) = (keys rows).findIdx? (fun o => o.any p) := by
    intro rows
    simp only [keys, List.findIdx?_map]
    congr 1
    funext o
    exact hit_eq p o
  have he : r.map (·.val) = r'.map (·.val) := by rw [hrv, hrv', hf, hf, same]
  have : r = r' := by
    cases r with
    | none => cases r' with
      | none => rfl
      | some b => simp at he
    | some a => cases r' with
      | none => simp at he
      | some b =>
        simp only [Option.map_some, Option.some.injEq] at he
        rw [UScalar.eq_of_val_eq he]
  rw [hr, hr', this]

theorem keyOf_putValue (x : Option V) (o : Option (K × V)) : keyOf (putValue x o) = keyOf o := by
  cases o <;> rfl

/-- Writing a row's value back keeps every key. -/
theorem modify_keys (rows : List (Option (K × V))) (i : Nat) (x : Option V) :
    keys (rows.modify i (putValue x)) = keys rows := by
  apply List.ext_getElem
  · simp [keys]
  · intro j h1 h2
    simp only [keys, List.getElem_map, List.getElem_modify]
    split <;> simp [keyOf_putValue]

/-- A change to the row at `i` made through `get_mut` leaves every other row
as it was, keeps every key, and so leaves every search as it was. -/
theorem get_mut_only_its_row (t : table.Table K V N) (i : Usize) (x : Option V)
    (value : Option V) (back : Option V → table.Table K V N)
    (h : table.Table.get_mut t i = ok (value, back)) :
    (∀ j, j ≠ i.val → (back x).rows.val[j]? = t.rows.val[j]?) ∧
    keys (back x).rows.val = keys t.rows.val ∧
    ∀ (inst : table.Matches M K) (w : M) (p : K → Bool), Pure inst w p →
      table.Table.find inst (back x) w = table.Table.find inst t w := by
  obtain ⟨back', h', hb⟩ := get_mut_spec t i
  rw [h'] at h
  have hb' : back = back' := by simp at h; exact h.2.symm
  subst hb'
  have hk : keys (back x).rows.val = keys t.rows.val := by rw [hb x, modify_keys]
  refine ⟨fun j hj => ?_, hk, fun inst w p hp => find_reads_keys inst w p hp _ _ hk⟩
  rw [hb x, List.getElem?_modify]
  simp [Ne.symm hj]

/-- No key is in two rows. -/
def Distinct (rows : List (Option (K × V))) : Prop :=
  ∀ i j (hi : i < rows.length) (hj : j < rows.length) (k : K),
    keyOf rows[i] = some k → keyOf rows[j] = some k → i = j

/-- In a table with distinct keys, the search for a key that is in row `i`
finds row `i`. -/
theorem find_distinct [DecidableEq K] (rows : List (Option (K × V))) (hd : Distinct rows)
    (k : K) (i : Nat) (hi : i < rows.length) (hk : keyOf rows[i] = some k) :
    rows.findIdx? (hit (fun k' => decide (k' = k))) = some i := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, by rw [hit_eq, hk]; simp, fun j hj => ?_⟩
  rw [hit_eq]
  cases hj' : keyOf rows[j] with
  | none => simp
  | some k' =>
    by_cases he : k' = k
    · subst he; exact absurd (hd j i (by omega) hi k' hj' hk) (by omega)
    · simp [he]

theorem distinct_modify (rows : List (Option (K × V))) (hd : Distinct rows) (i : Nat)
    (x : Option V) : Distinct (rows.modify i (putValue x)) := by
  have hkey : ∀ a (ha : a < (rows.modify i (putValue x)).length),
      keyOf (rows.modify i (putValue x))[a] = keyOf (rows[a]'(by simpa using ha)) := by
    intro a ha
    rw [List.getElem_modify]
    split <;> simp [keyOf_putValue]
  intro a b ha hb k hka hkb
  rw [hkey a ha] at hka
  rw [hkey b hb] at hkb
  exact hd a b _ _ k hka hkb

theorem distinct_remove (rows : List (Option (K × V))) (hd : Distinct rows) (i : Nat) :
    Distinct (rows.set i none) := by
  intro a b ha hb k hka hkb
  have hla : a < rows.length := by simpa using ha
  have hlb : b < rows.length := by simpa using hb
  rw [List.getElem_set] at hka hkb
  split at hka
  · cases hka
  split at hkb
  · cases hkb
  exact hd a b hla hlb k hka hkb

/-- Inserting a key that no row holds keeps the keys distinct. -/
theorem distinct_insert [DecidableEq K] (rows : List (Option (K × V))) (hd : Distinct rows)
    (k : K) (v : V) (absent : rows.findIdx? (hit (fun k' => decide (k' = k))) = none)
    (j : Nat) : Distinct (rows.set j (some (k, v))) := by
  have hno : ∀ a (ha : a < rows.length), keyOf rows[a] ≠ some k := by
    intro a ha he
    rw [List.findIdx?_eq_none_iff] at absent
    have := absent rows[a] (List.getElem_mem ha)
    rw [hit_eq, he] at this
    simp at this
  intro a b ha hb k' hka hkb
  have hla : a < rows.length := by simpa using ha
  have hlb : b < rows.length := by simpa using hb
  rw [List.getElem_set] at hka hkb
  split at hka <;> split at hkb
  · omega
  · simp only [keyOf, Option.some.injEq] at hka
    subst hka
    exact absurd hkb (hno b hlb)
  · simp only [keyOf, Option.some.injEq] at hkb
    subst hkb
    exact absurd hka (hno a hla)
  · exact hd a b hla hlb k' hka hkb

theorem get_mut_value (t : table.Table K V N) (index : Usize) (original : V)
    (back : Option V → table.Table K V N)
    (call : table.Table.get_mut t index = ok (some original, back))
    (updated : V) : table.Table.get (back (some updated)) index = ok (some updated) := by
  obtain ⟨otherBack, otherCall, changed⟩ := get_mut_spec t index
  have same := otherCall.symm.trans call
  simp only [ok.injEq, Prod.mk.injEq] at same
  have oldValue := same.1
  have sameBack := same.2
  subst otherBack
  rw [get_spec, changed, List.getElem?_modify]
  cases row : t.rows.val[index.val]? with
  | none => simp [row] at oldValue
  | some value =>
    cases value with
    | none => simp [row, valueOf] at oldValue
    | some pair => simp [putValue, valueOf]

#print axioms get_mut_value
#print axioms find_spec
#print axioms from_rows_spec
#print axioms insert_spec
#print axioms get_mut_only_its_row
#print axioms distinct_insert

end TableProofs

