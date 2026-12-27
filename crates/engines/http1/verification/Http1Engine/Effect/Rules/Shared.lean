module
public import FictionetEngineHttp1
public import Http1Engine.Effect.Core.Queue
@[expose] public section

/-! # Pure ring helpers shared by `Effect/Rules/*`

No translated functions are unfolded in this file. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok usub_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

/-- The row `k` places after the oldest pending request. -/
def rowAt {P : Usize} (r : connection.Rules P) (k : Nat) : Option connection.Info :=
  r.rows.val[(r.start.val + k) % P.val]?

theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rcases System.Platform.numBits_eq with e | e <;>
    simp [UScalarTy.numBits, e] at h ⊢ <;> omega

variable {P : Usize}

theorem u64_size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem u64_size' : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem client_u64_size : U64.size = 2 ^ 64 := u64_size'

/-- The offset of number `n` after the oldest, as `row` computes it. -/
def offOf (r : connection.Rules P) (n : U64) : Nat := (n.val + (2 ^ 64 - r.first.val)) % 2 ^ 64

theorem mod_two (a p : Nat) (h : a < 2 * p) : a % p = if a < p then a else a - p := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem client_mod_two {a n : Nat} (h : a < 2 * n) : a % n = if a < n then a else a - n :=
  mod_two a n h

theorem slot_eq_iff (s k o p : Nat) (hs : s < p) (hk : k < p) (ho : o < p) :
    (s + k) % p = (s + o) % p ↔ k = o := by
  rw [mod_two _ _ (by omega), mod_two (s + o) _ (by omega)]
  constructor
  · intro h; split at h <;> split at h <;> omega
  · intro h; subst h; rfl

theorem rows_length (r : connection.Rules P) : r.rows.val.length = P.val := Array.property _

theorem rowAt_some (r : connection.Rules P) (k : Nat) (hP : 0 < P.val) :
    ∃ info, rowAt r k = some info := by
  unfold rowAt
  have : (r.start.val + k) % P.val < r.rows.val.length := by
    rw [rows_length]; exact Nat.mod_lt _ hP
  exact ⟨_, List.getElem?_eq_getElem this⟩

theorem rowAt_set (r r' : connection.Rules P) (idx : Usize) (x : connection.Info) (off : Nat)
    (hst : r'.start = r.start) (hrows : r'.rows = r.rows.set idx x)
    (hs : r.start.val < P.val) (hidx : idx.val = (r.start.val + off) % P.val) (hoff : off < P.val)
    (k : Nat) (hk : k < P.val) :
    rowAt r' k = if k = off then some x else rowAt r k := by
  unfold rowAt
  rw [hst, hrows, Array.set_val_eq, List.getElem?_set, hidx, rows_length]
  have key := slot_eq_iff _ _ _ _ hs hoff hk
  by_cases e : k = off
  · subst e; simp [Nat.mod_lt _ (show 0 < P.val by omega)]
  · have : ¬ (r.start.val + off) % P.val = (r.start.val + k) % P.val := by
      rw [key]; exact Ne.symm e
    simp [e, this]

theorem rowAt_set_rows (r : connection.Rules P) (idx : Usize) (x : connection.Info) (off : Nat)
    (hs : r.start.val < P.val) (hidx : idx.val = (r.start.val + off) % P.val) (hoff : off < P.val)
    (k : Nat) (hk : k < P.val) :
    rowAt { r with rows := r.rows.set idx x } k = if k = off then some x else rowAt r k :=
  rowAt_set r { r with rows := r.rows.set idx x } idx x off rfl rfl hs hidx hoff k hk

theorem index_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : Array.index_usize v i = ok x) : v.val[i.val]? = some x :=
  Http1EngineLengthBody.array_index_usize_ok v i x h

theorem index_mut_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (back : α → Array α n) (h : Array.index_mut_usize v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ back = v.set i :=
  Http1EngineLengthBody.array_index_mut_usize_ok v i x back h

theorem cond_sub_ok (b : Bool) (x y : Usize)
    (h : (if (b && x != 0#usize) = true then x - 1#usize else ok x) = ok y) :
    y.val = if b = true ∧ x.val ≠ 0 then x.val - 1 else x.val := by
  by_cases hx : x.val = 0
  · have : x = 0#usize := UScalar.eq_of_val_eq (by simpa using hx)
    subst this
    simp at h
    rw [← h]; simp
  · have : (x != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; exact hx (by simp [e])
    cases b
    · simp at h; rw [← h]; simp
    · simp only [this, Bool.and_self, ite_true] at h
      rw [usub_ok h |>.2]; simp [hx]

theorem rowAt_off (r : connection.Rules P) (a : Usize) (off : Nat)
    (ha : a.val = (r.start.val + off) % P.val) : rowAt r off = r.rows.val[a.val]? := by
  unfold rowAt; rw [ha]

/-- What the oldest row says when a response may go. -/
structure OldestOk (r : connection.Rules P) (info : connection.Info) : Prop where
  open_ : r.stop_processing = false
  row : rowAt r 0 = some info
  pend : r.pending.val ≠ 0
  start : r.start.val < P.val
  error : info.error = none

end Http1EngineRules
