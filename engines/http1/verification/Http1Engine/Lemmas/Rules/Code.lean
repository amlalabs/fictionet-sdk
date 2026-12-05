import FictionetEngineHttp1
import Http1Engine.Lemmas.LengthBody.Basics

/-! # What the methods of `connection::Rules` compute

Each lemma here reads one translated method: when it returns `ok`, what the
new rule state is, in terms of the rows the ring holds (`rowAt`). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok usub_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- The row `k` places after the oldest pending request. -/
def rowAt {P : Usize} (r : connection.Rules P) (k : Nat) : Option connection.Info :=
  r.rows.val[(r.start.val + k) % P.val]?

/-! ## Numbers -/

theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rcases System.Platform.numBits_eq with e | e <;>
    simp [UScalarTy.numBits, e] at h ⊢ <;> omega

theorem slot_ok {P : Usize} (r : connection.Rules P) (o : Usize) (a : Usize)
    (hs : r.start.val < P.val) (ho : o.val ≤ P.val) (h : connection.Rules.slot r o = ok a) :
    a.val = (r.start.val + o.val) % P.val ∧ a.val < P.val := by
  unfold connection.Rules.slot at h
  ok_simp h
  obtain ⟨x, hx, h⟩ := h
  have ex := uadd_ok hx
  split at h
  · rename_i hlt
    have : x = a := ok_eq_ok.mp h
    subst this
    have hl : x.val < P.val := by simpa using hlt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i hlt
    have hl : ¬ x.val < P.val := by simpa using hlt
    have e := usub_ok h
    have hP : (r.start.val + o.val) % P.val = r.start.val + o.val - P.val := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega


variable {P : Usize}

theorem u64_size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem u64_size' : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

/-- The offset of number `n` after the oldest, as `row` computes it. -/
def offOf (r : connection.Rules P) (n : U64) : Nat := (n.val + (2 ^ 64 - r.first.val)) % 2 ^ 64

theorem row_ok (r : connection.Rules P) (n : U64) (a : Usize)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.row r n = ok a) :
    (offOf r n < r.pending.val ∧ a.val = (r.start.val + offOf r n) % P.val ∧ a.val < P.val) ∨
      (r.pending.val ≤ offOf r n ∧ a = P) := by
  unfold connection.Rules.row lift at h
  ok_simp h
  obtain ⟨off, hoff, i, hi, h⟩ := h
  have e1 : off.val = offOf r n := by
    rw [← hoff]; simp [offOf, u64_size']
  have hpl := usize_lt r.pending
  have e2 : i.val = r.pending.val := by
    rw [← hi]; simp
  split at h
  · rename_i hge
    have : r.pending.val ≤ offOf r n := by
      have := (UScalar.le_equiv _ _).mp hge; omega
    exact Or.inr ⟨this, (ok_eq_ok.mp h).symm⟩
  · rename_i hge
    have hlt : offOf r n < r.pending.val := by
      have := (UScalar.le_equiv _ _).not.mp hge; omega
    ok_simp h
    obtain ⟨c, hc, h⟩ := h
    have ec : c.val = offOf r n := by
      rw [← hc]; simp
      have := usize_lt r.pending
      rcases System.Platform.numBits_eq with e | e
      · have : r.pending.val < 2 ^ 32 := by
          have h := r.pending.hBounds; simp [UScalarTy.numBits, e] at h; omega
        simp [UScalarTy.numBits, e]; omega
      · simp [UScalarTy.numBits, e]; omega
    have := slot_ok r c a hs (by omega) h
    left
    exact ⟨hlt, by rw [this.1, ec], this.2⟩


/-! ## The ring -/

theorem mod_two (a p : Nat) (h : a < 2 * p) : a % p = if a < p then a else a - p := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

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
    (h : Array.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Array.index_usize at h
  rw [Array.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rename_i y hy; rw [hy, ok_eq_ok.mp h]

theorem index_mut_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (back : α → Array α n) (h : Array.index_mut_usize v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ back = v.set i := by
  unfold Array.index_mut_usize at h
  ok_simp h
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨index_ok v i _ hy, rfl⟩

theorem oldest_ok (r : connection.Rules P) (o : Option connection.Info)
    (h : connection.Rules.oldest r = ok o) :
    (o = none ∧ (r.pending.val = 0 ∨ P.val ≤ r.start.val)) ∨
      (∃ info, o = some info ∧ r.pending.val ≠ 0 ∧ r.start.val < P.val ∧
        rowAt r 0 = some info) := by
  unfold connection.Rules.oldest at h
  split at h
  · rename_i e
    left; exact ⟨(ok_eq_ok.mp h).symm, Or.inl (by simpa using congrArg UScalar.val e)⟩
  · rename_i e
    have e' : r.pending.val ≠ 0 := by
      intro h0; apply e; exact UScalar.eq_of_val_eq (by simpa using h0)
    split at h
    · rename_i hge
      left; exact ⟨(ok_eq_ok.mp h).symm, Or.inr ((UScalar.le_equiv _ _).mp hge)⟩
    · rename_i hge
      have hlt : r.start.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hge; omega
      ok_simp h
      obtain ⟨x, hx, h⟩ := h
      right
      refine ⟨x, h.symm, e', hlt, ?_⟩
      unfold rowAt
      rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]
      exact index_ok _ _ _ hx


/-! ## A request enters, a final response leaves -/

/-- What `insert` did: nothing, or the new row after the pending ones. -/
structure Inserted (r r' : connection.Rules P) (info : connection.Info) : Prop where
  room : r.pending.val < P.val
  start : r'.start = r.start
  pending : r'.pending.val = r.pending.val + 1
  first : r'.first = r.first
  next : r'.next_number.val = (r.next_number.val + 1) % 2 ^ 64
  errors : r'.errors.val = r.errors.val + (if info.error.isSome then 1 else 0)
  unrepeatable : r'.unrepeatable.val =
    r.unrepeatable.val + (if info.traits.idempotent then 0 else 1)
  limit : r'.process_limit = r.process_limit
  stopReq : r'.stop_requests = r.stop_requests
  stopProc : r'.stop_processing = r.stop_processing
  rows : ∀ k < P.val, rowAt r' k = if k = r.pending.val then some info else rowAt r k

theorem insert_ok (r : connection.Rules P) (info : connection.Info) (o : Option U64)
    (r' : connection.Rules P) (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.insert r info = ok (o, r')) :
    (o = none ∧ r' = r) ∨ (o = some r.next_number ∧ Inserted r r' info) := by
  unfold connection.Rules.insert at h
  split at h
  · left; simp only [ok_eq_ok, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  rename_i hge
  have hlt : r.pending.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hge; omega
  ok_simp h
  obtain ⟨at_, hat, h⟩ := h
  have hsl := slot_ok r r.pending at_ hs hp hat
  split at h
  · left; simp only [ok_eq_ok, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  ok_simp h
  obtain ⟨x, back, hx, i, hi, i1, hi1, i2, hi2, h⟩ := h
  have hb := (index_mut_ok _ _ _ _ hx).2
  subst hb
  have ei := uadd_ok hi
  have ei1 : i1.val = (r.next_number.val + 1) % 2 ^ 64 := by
    unfold lift at hi1; rw [← ok_eq_ok.mp hi1]; simp [u64_size']
  have ei2 : i2.val = r.unrepeatable.val + (if info.traits.idempotent then 0 else 1) := by
    split at hi2
    · rename_i hid; rw [← ok_eq_ok.mp hi2]; simp [hid]
    · rename_i hid; rw [uadd_ok hi2]; simp [hid]
  have hrows : ∀ (rr : connection.Rules P), rr.start = r.start → rr.rows = r.rows.set at_ info →
      ∀ k < P.val, rowAt rr k = if k = r.pending.val then some info else rowAt r k :=
    fun rr h1 h2 k hk => rowAt_set r rr at_ info r.pending.val h1 h2 hs hsl.1 hlt k hk
  split at h
  · rename_i he
    ok_simp h
    obtain ⟨i3, hi3, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    right
    have he' : info.error.isSome = true := by simpa using he
    refine ⟨rfl, hlt, rfl, by simp [ei], rfl, ei1, by rw [he']; simp [uadd_ok hi3], ei2, rfl, rfl,
      rfl, hrows _ rfl rfl⟩
  · rename_i he
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    right
    have he' : info.error.isSome = false := by simpa using he
    refine ⟨rfl, hlt, rfl, by simp [ei], rfl, ei1, by rw [he']; simp, ei2, rfl, rfl, rfl,
      hrows _ rfl rfl⟩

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

/-- What `remove_oldest` did when a request was pending. -/
structure Removed (r r' : connection.Rules P) (info : connection.Info) : Prop where
  row : rowAt r 0 = some info
  pend : r.pending.val ≠ 0
  start : r'.start.val = (r.start.val + 1) % P.val
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64
  next : r'.next_number = r.next_number
  rows : r'.rows = r.rows
  errors : r'.errors.val =
    if info.error.isSome ∧ r.errors.val ≠ 0 then r.errors.val - 1 else r.errors.val
  unrepeatable : r'.unrepeatable.val =
    if info.traits.idempotent = false ∧ r.unrepeatable.val ≠ 0 then r.unrepeatable.val - 1
    else r.unrepeatable.val
  limit : r'.process_limit = r.process_limit
  stopReq : r'.stop_requests = r.stop_requests
  stopProc : r'.stop_processing = r.stop_processing

theorem remove_oldest_ok (r r' : connection.Rules P) (h : connection.Rules.remove_oldest r = ok r') :
    (r' = r ∧ (r.pending.val = 0 ∨ P.val ≤ r.start.val)) ∨ ∃ info, Removed r r' info := by
  unfold connection.Rules.remove_oldest at h
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  rcases oldest_ok r o ho with ⟨rfl, hn⟩ | ⟨info, rfl, hpn, hs, hrow⟩
  · left; exact ⟨(ok_eq_ok.mp h).symm, hn⟩
  ok_simp h
  obtain ⟨i, hi, i1, hi1, i2, hi2, i3, hi3, i4, hi4, h⟩ := h
  have hsl := slot_ok _ 1#usize i2 hs (by simp; omega) hi2
  right
  refine ⟨info, ?_⟩
  rw [← h]
  refine ⟨hrow, hpn, by simpa using hsl.1, by simp [usub_ok hi3], ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · unfold lift at hi4; rw [← ok_eq_ok.mp hi4]; simp [u64_size']
  · rw [cond_sub_ok _ _ _ hi]; split_ifs <;> simp_all
  · rw [cond_sub_ok _ _ _ hi1]; split_ifs <;> simp_all

theorem rowAt_removed {r r' : connection.Rules P} {info : connection.Info}
    (hr : Removed r r' info) (k : Nat) : rowAt r' k = rowAt r (k + 1) := by
  unfold rowAt
  rw [hr.rows, hr.start]
  congr 1
  rw [Nat.mod_add_mod]
  congr 1
  omega


theorem receive_request_ok (r : connection.Rules P) (info : connection.Info)
    (p : Option U64 × connection.Rules P) (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.receive_request r info = ok p) :
    (p.1 = none ∧ p.2 = r) ∨
    (r.stop_requests = false ∧ p.1 = some r.next_number ∧ ∃ r1, Inserted r r1 info ∧
      p.2.rows = r1.rows ∧ p.2.start = r1.start ∧ p.2.pending = r1.pending ∧
      p.2.first = r1.first ∧ p.2.next_number = r1.next_number ∧ p.2.errors = r1.errors ∧
      p.2.unrepeatable = r1.unrepeatable ∧ p.2.stop_requests = info.close ∧
      p.2.stop_processing = r.stop_processing) := by
  unfold connection.Rules.receive_request at h
  split at h
  · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
  rename_i hsr
  have hsr' : r.stop_requests = false := by simpa using hsr
  ok_simp h
  obtain ⟨o, r1, hi, h⟩ := h
  rcases insert_ok r info o r1 hs hp hi with ⟨rfl, rfl⟩ | ⟨rfl, hI⟩
  · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
  right
  refine ⟨hsr', ?_⟩
  simp only at h
  split at h
  · rename_i hc
    split at h <;>
    · rw [← ok_eq_ok.mp h]
      exact ⟨rfl, r1, hI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc.symm, hI.stopProc⟩
  · rename_i hc
    rw [← ok_eq_ok.mp h]
    refine ⟨rfl, r1, hI, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hI.stopProc⟩
    rw [hI.stopReq, hsr']; simpa using hc

/-- `row` found pending request offset `off`. -/
theorem row_found (r : connection.Rules P) (n : U64) (a : Usize)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.row r n = ok a) (ha : a.val < P.val) :
    offOf r n < r.pending.val ∧ a.val = (r.start.val + offOf r n) % P.val := by
  rcases row_ok r n a hs hp h with h | ⟨-, rfl⟩
  · exact ⟨h.1, h.2.1⟩
  · omega

theorem row_missed (r : connection.Rules P) (n : U64) (a : Usize)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.row r n = ok a) (ha : ¬ a.val < P.val) :
    r.pending.val ≤ offOf r n := by
  rcases row_ok r n a hs hp h with h | ⟨h, -⟩
  · omega
  · exact h

theorem rowAt_off (r : connection.Rules P) (a : Usize) (off : Nat)
    (ha : a.val = (r.start.val + off) % P.val) : rowAt r off = r.rows.val[a.val]? := by
  unfold rowAt; rw [ha]

/-! ## Content -/

theorem content_ok (r : connection.Rules P) (n : U64) (r' : connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.content r n = ok r') :
    (r' = r ∧ r.pending.val ≤ offOf r n) ∨
    (offOf r n < r.pending.val ∧ ∃ info rows', rowAt r (offOf r n) = some info ∧
      r' = { r with rows := rows' } ∧
      ∀ k < P.val, rowAt r' k = if k = offOf r n then
        some { info with expect := { info.expect with continue_due := false } } else rowAt r k) := by
  unfold connection.Rules.content at h
  ok_simp h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · rename_i hlt
    have hlt' : a.val < P.val := by simpa using hlt
    obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
    ok_simp h
    obtain ⟨x, back, hx, h⟩ := h
    obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
    right
    refine ⟨hoff, x, _, by rw [rowAt_off r a _ hav]; exact hxv, h.symm, ?_⟩
    intro k hk
    rw [← h]
    exact rowAt_set_rows r a _ _ hs hav (by omega) k hk
  · rename_i hlt
    have hlt' : ¬ a.val < P.val := by simpa using hlt
    left; exact ⟨(ok_eq_ok.mp h).symm, row_missed r n a hs hp ha hlt'⟩

theorem content_end_ok (r : connection.Rules P) (n : U64) (r' : connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.content_end r n = ok r') :
    (r' = r ∧ r.pending.val ≤ offOf r n) ∨
    (offOf r n < r.pending.val ∧ ∃ info rows', rowAt r (offOf r n) = some info ∧
      r' = { r with rows := rows' } ∧
      ∀ k < P.val, rowAt r' k = if k = offOf r n then
        some { info with received := true, expect := { info.expect with continue_due := false } }
      else rowAt r k) := by
  unfold connection.Rules.content_end at h
  ok_simp h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · rename_i hlt
    have hlt' : a.val < P.val := by simpa using hlt
    obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
    ok_simp h
    obtain ⟨x, back, hx, x1, back1, hx1, h⟩ := h
    obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
    obtain ⟨hxv1, rfl⟩ := index_mut_ok _ _ _ _ hx1
    have hlen : a.val < r.rows.val.length := by rw [rows_length]; exact hlt'
    simp only [Array.set_val_eq, List.getElem?_set_self hlen, Option.some.injEq] at hxv1
    subst hxv1
    right
    refine ⟨hoff, x, _, by rw [rowAt_off r a _ hav]; exact hxv, h.symm, ?_⟩
    intro k hk
    rw [← h]
    have e : ∀ (y z : connection.Info), (r.rows.set a y).set a z = r.rows.set a z := by
      intro y z; rw [Array.eq_iff]; simp
    simp only [e]
    exact rowAt_set_rows r a _ _ hs hav (by omega) k hk
  · rename_i hlt
    have hlt' : ¬ a.val < P.val := by simpa using hlt
    left; exact ⟨(ok_eq_ok.mp h).symm, row_missed r n a hs hp ha hlt'⟩


/-- The row after a body that cannot be read to its end. -/
def failedInfo (info : connection.Info) (reason : fictionet_engine_http1.Error) (status : U16) :
    connection.Info :=
  { info with close := true,
               error := if info.error = none then some (reason, status) else info.error,
               expect := { info.expect with continue_due := false } }

theorem content_failed_ok (r : connection.Rules P) (n : U64) (reason : fictionet_engine_http1.Error)
    (status : U16) (r' : connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.content_failed r n reason status = ok r') :
    (r' = { r with stop_requests := true } ∧ r.pending.val ≤ offOf r n) ∨
    (offOf r n < r.pending.val ∧ ∃ info rows' e', rowAt r (offOf r n) = some info ∧
      r' = { r with rows := rows', errors := e', stop_requests := true } ∧
      e'.val = r.errors.val + (if info.error = none then 1 else 0) ∧
      ∀ k < P.val, rowAt r' k = if k = offOf r n then some (failedInfo info reason status)
        else rowAt r k) := by
  unfold connection.Rules.content_failed at h
  ok_simp h
  obtain ⟨a, ha, h⟩ := h
  have ha' : connection.Rules.row r n = ok a := ha
  split at h
  · rename_i hlt
    have hlt' : ¬ a.val < P.val := by have := (UScalar.le_equiv _ _).mp hlt; omega
    left; exact ⟨(ok_eq_ok.mp h).symm, row_missed r n a hs hp ha' hlt'⟩
  rename_i hlt
  have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
  obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha' hlt'
  have hlen : a.val < r.rows.val.length := by rw [rows_length]; exact hlt'
  ok_simp h
  obtain ⟨x, back, hx, x1, back1, hx1, x2, hx2, h⟩ := h
  obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
  obtain ⟨hxv1, rfl⟩ := index_mut_ok _ _ _ _ hx1
  have hxv2 := index_ok _ _ _ hx2
  simp only [Array.set_val_eq, List.getElem?_set_self hlen, Option.some.injEq] at hxv1
  subst hxv1
  simp only [Array.set_val_eq, List.set_set] at hxv2
  rw [List.getElem?_set_self hlen, Option.some.injEq] at hxv2
  subst hxv2
  have e : ∀ (y z : connection.Info), (r.rows.set a y).set a z = r.rows.set a z := by
    intro y z; rw [Array.eq_iff]; simp
  have hrow : rowAt r (offOf r n) = some x := by rw [rowAt_off r a _ hav]; exact hxv
  right
  refine ⟨hoff, x, ?_⟩
  split at h
  · rename_i hnone
    have hn : x.error = none := by simpa using hnone
    ok_simp h
    obtain ⟨x3, back3, hx3, i4, hi4, h⟩ := h
    obtain ⟨hxv3, rfl⟩ := index_mut_ok _ _ _ _ hx3
    simp only [Array.set_val_eq, List.set_set] at hxv3
    rw [List.getElem?_set_self hlen, Option.some.injEq] at hxv3
    subst hxv3
    refine ⟨_, i4, hrow, h.symm, by rw [uadd_ok hi4, hn]; simp, ?_⟩
    intro k hk
    rw [← h]
    simp only [e]
    rw [show ({ rows := r.rows.set a { x with close := true, expect := { x.expect with continue_due := false }, error := some (reason, status) }, start := r.start, pending := r.pending, first := r.first, next_number := r.next_number, errors := i4, unrepeatable := r.unrepeatable, process_limit := r.process_limit, stop_requests := true, stop_processing := r.stop_processing, recovery_gate := r.recovery_gate } : connection.Rules P) = { r with rows := r.rows.set a (failedInfo x reason status), errors := i4, stop_requests := true } by simp [failedInfo, hn]]
    exact rowAt_set r _ a _ _ (by rfl) (by rfl) hs hav (by omega) k hk
  · rename_i hnone
    have hn : x.error ≠ none := by simpa using hnone
    have h := ok_eq_ok.mp h
    refine ⟨_, r.errors, hrow, h.symm, by simp [hn], ?_⟩
    intro k hk
    rw [← h]
    simp only [e]
    rw [show ({ rows := r.rows.set a { x with close := true, expect := { x.expect with continue_due := false } }, start := r.start, pending := r.pending, first := r.first, next_number := r.next_number, errors := r.errors, unrepeatable := r.unrepeatable, process_limit := r.process_limit, stop_requests := true, stop_processing := r.stop_processing, recovery_gate := r.recovery_gate } : connection.Rules P) = { r with rows := r.rows.set a (failedInfo x reason status), stop_requests := true } by simp [failedInfo, hn]]
    exact rowAt_set r _ a _ _ (by rfl) (by rfl) hs hav (by omega) k hk


/-! ## Processing -/

/-- A row that does not block the request is not running beside it unless both
are safe. -/
theorem blocks_ok (s : connection.Rules P) (o : Usize) (number : U64) (safe : Bool)
    (hs : s.start.val < P.val) (ho : o.val ≤ P.val)
    (h : connection.Rules.blocks s o number safe = ok false)
    (info : connection.Info) (hrow : rowAt s o.val = some info)
    (hrun : info.work = connection.Work.Running) : info.traits.safe = true ∧ safe = true := by
  unfold connection.Rules.blocks at h
  ok_simp h
  obtain ⟨a, ha, h⟩ := h
  have hsl := slot_ok s o a hs ho ha
  have hge : ¬ a ≥ P := by intro c; have := (UScalar.le_equiv _ _).mp c; omega
  simp only [hge, ite_false] at h
  ok_simp h
  obtain ⟨x, hx, h⟩ := h
  have hxv := index_ok _ _ _ hx
  have : x = info := by
    unfold rowAt at hrow; rw [← hsl.1] at hrow; rw [hrow] at hxv; exact (Option.some.inj hxv).symm
  subst this
  split at h
  · rename_i c; simpa using c
  · exfalso
    unfold lift at h
    ok_simp h
    obtain ⟨_, -, _, -, w, bb, hw, b1, hb1, h⟩ := h
    rw [hrun] at hw
    simp only [ok_eq_ok, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [ok_eq_ok] at hb1
    subst hb1
    simp at h

theorem process_loop0_ok {a : Array connection.Info P} {i i1 : Usize} {i2 i3 : U64} {i4 i5 : Usize}
    {b b1 b2 : Bool} {number : U64} {rt : connection.RequestTraits} :
    ∀ (d : Nat) (allowed : Bool) (offset : Usize), i1.val - offset.val = d →
    connection.Rules.process_loop0 a i i1 i2 i3 i4 i5 b b1 b2 number rt allowed offset = ok true →
    allowed = true ∧ ∀ o : Usize, offset.val ≤ o.val → o.val < i1.val →
      connection.Rules.blocks
        { rows := a, start := i, pending := i1, first := i2, next_number := i3, errors := i4,
          unrepeatable := i5, process_limit := none, stop_requests := b, stop_processing := b1,
          recovery_gate := b2 } o number rt.safe = ok false := by
  intro d
  induction d with
  | zero =>
    intro allowed offset hd h
    rw [connection.Rules.process_loop0] at h
    have : ¬ offset < i1 := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
    simp only [this, ite_false] at h
    refine ⟨(ok_eq_ok.mp h), fun o h1 h2 => by omega⟩
  | succ d ih =>
    intro allowed offset hd h
    rw [connection.Rules.process_loop0] at h
    have hlt : offset < i1 := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [hlt, ite_true] at h
    ok_simp h
    obtain ⟨b3, hb3, o1, ho1, h⟩ := h
    have eo1 := uadd_ok ho1
    have := ih _ o1 (by simp at eo1; omega) h
    obtain ⟨h1, h2⟩ := this
    have h1' : allowed = true ∧ b3 = false := by simpa using h1
    refine ⟨h1'.1, fun o ho1' ho2 => ?_⟩
    by_cases e : o.val = offset.val
    · have : o = offset := UScalar.eq_of_val_eq e
      subst this; rw [hb3, h1'.2]
    · exact h2 o (by simp at eo1; omega) ho2

theorem process_loop1_ok {a : Array connection.Info P} {i i1 : Usize} {i2 i3 : U64} {i4 i5 : Usize}
    {limit : U64} {b b1 b2 : Bool} {number : U64} {rt : connection.RequestTraits} :
    ∀ (d : Nat) (allowed : Bool) (offset : Usize), i1.val - offset.val = d →
    connection.Rules.process_loop1 a i i1 i2 i3 i4 i5 limit b b1 b2 number rt allowed offset =
      ok true →
    allowed = true ∧ ∀ o : Usize, offset.val ≤ o.val → o.val < i1.val →
      connection.Rules.blocks
        { rows := a, start := i, pending := i1, first := i2, next_number := i3, errors := i4,
          unrepeatable := i5, process_limit := some limit, stop_requests := b, stop_processing := b1,
          recovery_gate := b2 } o number rt.safe = ok false := by
  intro d
  induction d with
  | zero =>
    intro allowed offset hd h
    rw [connection.Rules.process_loop1] at h
    have : ¬ offset < i1 := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
    simp only [this, ite_false] at h
    refine ⟨(ok_eq_ok.mp h), fun o h1 h2 => by omega⟩
  | succ d ih =>
    intro allowed offset hd h
    rw [connection.Rules.process_loop1] at h
    have hlt : offset < i1 := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [hlt, ite_true] at h
    ok_simp h
    obtain ⟨b3, hb3, o1, ho1, h⟩ := h
    have eo1 := uadd_ok ho1
    have := ih _ o1 (by simp at eo1; omega) h
    obtain ⟨h1, h2⟩ := this
    have h1' : allowed = true ∧ b3 = false := by simpa using h1
    refine ⟨h1'.1, fun o ho1' ho2 => ?_⟩
    by_cases e : o.val = offset.val
    · have : o = offset := UScalar.eq_of_val_eq e
      subst this; rw [hb3, h1'.2]
    · exact h2 o (by simp at eo1; omega) ho2


theorem process_ok (r : connection.Rules P) (n : U64) (p : Bool × connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.process r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
    (p.1 = true ∧ r.stop_processing = false ∧ offOf r n < r.pending.val ∧
      ∃ info rows', rowAt r (offOf r n) = some info ∧ info.work = connection.Work.Waiting ∧
        info.error = none ∧
        (∀ o < r.pending.val, ∀ inf, rowAt r o = some inf → inf.work = connection.Work.Running →
          inf.traits.safe = true ∧ info.traits.safe = true) ∧
        p.2 = { r with rows := rows' } ∧
        ∀ k < P.val, rowAt p.2 k = if k = offOf r n then
          some { info with work := connection.Work.Running } else rowAt r k) := by
  unfold connection.Rules.process at h
  split at h
  · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
  rename_i hsp
  have hsp : r.stop_processing = false := by simpa using hsp
  split at h
  · rename_i hlim
    ok_simp h
    obtain ⟨a, ha, h⟩ := h
    split at h
    · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
    · rename_i hlt
      have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
      obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
      ok_simp h
      obtain ⟨w, hw, bw, hbw, h⟩ := h
      have hwv := index_ok _ _ _ hw
      have hrow : rowAt r (offOf r n) = some w := by rw [rowAt_off r a _ hav]; exact hwv
      split at h
      · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
      rename_i hc
      have hwait : w.work = connection.Work.Waiting := by
        cases e : w.work <;> rw [e] at hbw <;> simp only [ok_eq_ok] at hbw <;> subst hbw <;> simp_all
      have herr : w.error = none := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
        simpa using hc.2
      ok_simp h
      obtain ⟨al, hal, h⟩ := h
      split at h
      · rename_i halt
        subst halt
        obtain ⟨-, hblk⟩ := process_loop0_ok _ _ _ rfl hal
        ok_simp h
        obtain ⟨x, back, hx, h⟩ := h
        obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
        rw [hwv, Option.some.injEq] at hxv
        subst hxv
        right
        rw [← h]
        refine ⟨rfl, hsp, hoff, w, _, hrow, hwait, herr, ?_, rfl, ?_⟩
        · intro o ho inf hinf hrun
          have hob : o < 2 ^ UScalarTy.Usize.numBits := by
            have := r.pending.hBounds; omega
          have hb := hblk (Usize.ofNatCore o hob) (by simp) (by simp [UScalar.ofNatCore_val_eq]; omega)
          refine blocks_ok _ _ _ _ hs (by simp [UScalar.ofNatCore_val_eq]; omega) hb inf ?_ hrun
          simpa [UScalar.ofNatCore_val_eq] using hinf
        · intro k hk
          exact rowAt_set r _ a _ _ (by rfl) (by rfl) hs hav (by omega) k hk
      · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
  · rename_i limit hlim
    split at h
    · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
    ok_simp h
    obtain ⟨a, ha, h⟩ := h
    split at h
    · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
    · rename_i hlt
      have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
      obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
      ok_simp h
      obtain ⟨w, hw, bw, hbw, h⟩ := h
      have hwv := index_ok _ _ _ hw
      have hrow : rowAt r (offOf r n) = some w := by rw [rowAt_off r a _ hav]; exact hwv
      split at h
      · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
      rename_i hc
      have hwait : w.work = connection.Work.Waiting := by
        cases e : w.work <;> rw [e] at hbw <;> simp only [ok_eq_ok] at hbw <;> subst hbw <;> simp_all
      have herr : w.error = none := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
        simpa using hc.2
      ok_simp h
      obtain ⟨al, hal, h⟩ := h
      split at h
      · rename_i halt
        subst halt
        obtain ⟨-, hblk⟩ := process_loop1_ok _ _ _ rfl hal
        ok_simp h
        obtain ⟨x, back, hx, h⟩ := h
        obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
        rw [hwv, Option.some.injEq] at hxv
        subst hxv
        right
        rw [← h]
        refine ⟨rfl, hsp, hoff, w, _, hrow, hwait, herr, ?_, rfl, ?_⟩
        · intro o ho inf hinf hrun
          have hob : o < 2 ^ UScalarTy.Usize.numBits := by
            have := r.pending.hBounds; omega
          have hb := hblk (Usize.ofNatCore o hob) (by simp) (by simp [UScalar.ofNatCore_val_eq]; omega)
          refine blocks_ok _ _ _ _ hs (by simp [UScalar.ofNatCore_val_eq]; omega) hb inf ?_ hrun
          simpa [UScalar.ofNatCore_val_eq] using hinf
        · intro k hk
          exact rowAt_set r _ a _ _ (by rfl) (by rfl) hs hav (by omega) k hk
      · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩

theorem processed_ok (r : connection.Rules P) (n : U64) (p : Bool × connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.processed r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
    (p.1 = true ∧ r.stop_processing = false ∧ offOf r n < r.pending.val ∧
      ∃ info rows', rowAt r (offOf r n) = some info ∧ info.work = connection.Work.Running ∧
        p.2 = { r with rows := rows' } ∧
        ∀ k < P.val, rowAt p.2 k = if k = offOf r n then
          some { info with work := connection.Work.Finished } else rowAt r k) := by
  unfold connection.Rules.processed at h
  split at h
  · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
  rename_i hsp
  have hsp : r.stop_processing = false := by simpa using hsp
  ok_simp h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩
  rename_i hlt
  have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
  obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
  ok_simp h
  obtain ⟨w, hw, bw, hbw, h⟩ := h
  have hwv := index_ok _ _ _ hw
  have hrow : rowAt r (offOf r n) = some w := by rw [rowAt_off r a _ hav]; exact hwv
  split at h
  · rename_i hb
    subst hb
    have hrun : w.work = connection.Work.Running := by
      cases e : w.work <;> rw [e] at hbw <;> simp only [ok_eq_ok] at hbw <;> simp_all
    ok_simp h
    obtain ⟨x, back, hx, h⟩ := h
    obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
    rw [hwv, Option.some.injEq] at hxv
    subst hxv
    right
    rw [← h]
    refine ⟨rfl, hsp, hoff, w, _, hrow, hrun, rfl, ?_⟩
    intro k hk
    exact rowAt_set r _ a _ _ (by rfl) (by rfl) hs hav (by omega) k hk
  · left; rw [← ok_eq_ok.mp h]; exact ⟨rfl, rfl⟩


/-! ## Responses -/

/-- What the oldest row says when a response may go. -/
structure OldestOk (r : connection.Rules P) (info : connection.Info) : Prop where
  open_ : r.stop_processing = false
  row : rowAt r 0 = some info
  pend : r.pending.val ≠ 0
  start : r.start.val < P.val
  error : info.error = none

theorem may_close_ok (r : connection.Rules P) (b : Bool) (h : connection.Rules.may_close r = ok b) :
    b = true ↔ r.errors.val = 0 := by
  unfold connection.Rules.may_close at h
  rw [← ok_eq_ok.mp h]
  constructor
  · intro e; have := of_decide_eq_true e; simp [this]
  · intro e; exact decide_eq_true (UScalar.eq_of_val_eq (by simpa using e))

theorem interim_allowed_ok (r : connection.Rules P) (closes : Bool)
    (h : connection.Rules.interim_allowed r closes = ok true) :
    ∃ info, OldestOk r info ∧ info.traits.modern = true ∧ (closes = true → r.errors.val = 0) := by
  unfold connection.Rules.interim_allowed at h
  split at h
  · simp at h
  rename_i hsp
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  rcases oldest_ok r o ho with ⟨rfl, -⟩ | ⟨info, rfl, hpn, hs, hrow⟩
  · simp at h
  simp only at h
  split at h
  · simp at h
  rename_i hc
  ok_simp h
  obtain ⟨b1, hb1, h⟩ := h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
  refine ⟨info, ⟨by simpa using hsp, hrow, hpn, hs, by simpa using hc.1⟩, by simpa using hc.2, ?_⟩
  intro hcl
  subst hcl
  have : b1 = true := by simpa using h
  exact (may_close_ok r b1 hb1).mp this

theorem final_allowed_ok (r : connection.Rules P) (closes : Bool)
    (h : connection.Rules.final_allowed r closes = ok true) :
    ∃ info, OldestOk r info ∧ (closes = true → r.errors.val = 0) := by
  unfold connection.Rules.final_allowed at h
  split at h
  · simp at h
  rename_i hsp
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  rcases oldest_ok r o ho with ⟨rfl, -⟩ | ⟨info, rfl, hpn, hs, hrow⟩
  · simp at h
  simp only at h
  split at h
  · simp at h
  rename_i hc
  ok_simp h
  obtain ⟨b1, hb1, h⟩ := h
  refine ⟨info, ⟨by simpa using hsp, hrow, hpn, hs, by simpa using hc⟩, ?_⟩
  intro hcl
  subst hcl
  have : b1 = true := by simpa using h
  exact (may_close_ok r b1 hb1).mp this

theorem upgrade_allowed_ok (r : connection.Rules P)
    (h : connection.Rules.upgrade_allowed r = ok true) :
    ∃ info, OldestOk r info ∧ info.traits.modern = true ∧ info.upgrade = true ∧
      (info.expect.expects = true → info.expect.sent100 = true) ∧ r.errors.val = 0 := by
  unfold connection.Rules.upgrade_allowed at h
  split at h
  · simp at h
  rename_i hsp
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  rcases oldest_ok r o ho with ⟨rfl, -⟩ | ⟨info, rfl, hpn, hs, hrow⟩
  · simp at h
  simp only at h
  split at h
  · simp at h
  rename_i hc
  split at h
  · simp at h
  rename_i hc2
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
  refine ⟨info, ⟨by simpa using hsp, hrow, hpn, hs, by simpa using hc.1.1⟩, by simpa using hc.1.2,
    by simpa using hc.2, ?_, (may_close_ok r true h).mp rfl⟩
  intro he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at hc2
  cases e : info.expect.sent100
  · exact absurd ⟨he, by simpa using e⟩ hc2
  · rfl

theorem tunnel_allowed_ok (r : connection.Rules P)
    (h : connection.Rules.tunnel_allowed r = ok true) :
    ∃ info, OldestOk r info ∧ r.errors.val = 0 := by
  unfold connection.Rules.tunnel_allowed at h
  split at h
  · simp at h
  rename_i hsp
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  rcases oldest_ok r o ho with ⟨rfl, -⟩ | ⟨info, rfl, hpn, hs, hrow⟩
  · simp at h
  simp only at h
  split at h
  · simp at h
  rename_i hc
  exact ⟨info, ⟨by simpa using hsp, hrow, hpn, hs, by simpa using hc⟩, (may_close_ok r true h).mp rfl⟩

theorem interim_sent_ok (r : connection.Rules P) (status : U16) (closes : Bool)
    (r' : connection.Rules P) (hs : r.start.val < P.val) (hpn : r.pending.val ≠ 0)
    (h : connection.Rules.interim_sent r status closes = ok r') :
    (status.val ≠ 100 ∧ r' = { r with stop_requests := r.stop_requests || closes, stop_processing := r.stop_processing || closes }) ∨
    (status.val = 100 ∧ ∃ info rows', rowAt r 0 = some info ∧
      r' = { r with rows := rows', stop_requests := r.stop_requests || closes, stop_processing := r.stop_processing || closes } ∧
      ∀ k < P.val, rowAt r' k = if k = 0 then
        some { info with expect := { info.expect with sent100 := true, continue_due := false } }
        else rowAt r k) := by
  unfold connection.Rules.interim_sent at h
  split at h
  · rename_i hc
    left
    refine ⟨?_, (ok_eq_ok.mp h).symm⟩
    intro e
    have e1 : status = 100#u16 := UScalar.eq_of_val_eq (by simpa using e)
    have e2 : ¬ r.pending = 0#usize := fun e => hpn (by simp [e])
    have e3 : ¬ r.start ≥ P := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
    simp [e1, e2, e3] at hc
  rename_i hc
  have e1 : status.val = 100 := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
      Decidable.not_not] at hc
    simp [hc.1.1]
  right
  refine ⟨e1, ?_⟩
  ok_simp h
  obtain ⟨x, back, hx, x1, back1, hx1, h⟩ := h
  obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
  obtain ⟨hxv1, rfl⟩ := index_mut_ok _ _ _ _ hx1
  have hlen : r.start.val < r.rows.val.length := by rw [rows_length]; exact hs
  simp only [Array.set_val_eq] at hxv1
  rw [List.getElem?_set_self hlen, Option.some.injEq] at hxv1
  subst hxv1
  have hrow : rowAt r 0 = some x := by
    unfold rowAt; rw [Nat.add_zero, Nat.mod_eq_of_lt hs]; exact hxv
  have e : ∀ (y z : connection.Info), (r.rows.set r.start y).set r.start z =
      r.rows.set r.start z := by
    intro y z; rw [Array.eq_iff]; simp
  refine ⟨x, _, hrow, h.symm, ?_⟩
  intro k hk
  rw [← h]
  simp only [e]
  exact rowAt_set r _ r.start _ 0 (by rfl) (by rfl) hs (by rw [Nat.add_zero, Nat.mod_eq_of_lt hs])
    (by omega) k hk

theorem final_sent_ok (r : connection.Rules P) (closes : Bool) (r' : connection.Rules P)
    (h : connection.Rules.final_sent r closes = ok r') :
    ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
      r' = { r1 with stop_requests := r1.stop_requests || closes, stop_processing := r1.stop_processing || closes } := by
  unfold connection.Rules.final_sent at h
  ok_simp h
  obtain ⟨r1, h1, h⟩ := h
  exact ⟨r1, h1, h.symm⟩

theorem switched_ok (r : connection.Rules P) (r' : connection.Rules P)
    (h : connection.Rules.switched r = ok r') :
    ∃ r1, connection.Rules.remove_oldest r = ok r1 ∧
      r' = { r1 with stop_requests := true, stop_processing := true } := by
  unfold connection.Rules.switched at h
  ok_simp h
  obtain ⟨r1, h1, h⟩ := h
  exact ⟨r1, h1, h.symm⟩


/-! ## Log numbers modulo 2^64 -/

/-- The offset of a `u64` number from the oldest is the log offset. -/
theorem off_of_num (F k n first : Nat) (hf : first = F % 2 ^ 64) (hn : n = (F + k) % 2 ^ 64)
    (hk : k < 2 ^ 64) : (n + (2 ^ 64 - first)) % 2 ^ 64 = k := by
  omega

/-- The log number a `u64` number names. -/
theorem num_of_off (F n first : Nat) (hf : first = F % 2 ^ 64) (hn : n < 2 ^ 64) :
    (F + (n + (2 ^ 64 - first)) % 2 ^ 64) % 2 ^ 64 = n := by
  omega

/-! ## Counting rows -/

/-- The offsets below `n` that `f` holds of. -/
def cnt (n : Nat) (f : Nat → Bool) : Nat := ((List.range n).filter f).length

theorem cnt_zero (f : Nat → Bool) : cnt 0 f = 0 := rfl

theorem cnt_succ_last (n : Nat) (f : Nat → Bool) :
    cnt (n + 1) f = cnt n f + (if f n then 1 else 0) := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [List.filter, h]

theorem cnt_succ_first (n : Nat) (f : Nat → Bool) :
    cnt (n + 1) f = (if f 0 then 1 else 0) + cnt n (fun k => f (k + 1)) := by
  unfold cnt
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases h : f 0 <;> simp [Function.comp_def, Nat.add_comm]

theorem cnt_congr (n : Nat) (f g : Nat → Bool) (h : ∀ k < n, f k = g k) : cnt n f = cnt n g := by
  unfold cnt
  congr 1
  apply List.filter_congr
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem cnt_update (n : Nat) (f g : Nat → Bool) (off : Nat) (hoff : off < n)
    (h : ∀ k < n, k ≠ off → f k = g k) :
    cnt n g + (if f off then 1 else 0) = cnt n f + (if g off then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cnt_succ_last, cnt_succ_last]
    by_cases e : off = n
    · subst e
      rw [cnt_congr off f g (fun k hk => h k (by omega) (by omega))]
      omega
    · have := ih (by omega) (fun k hk hne => h k (by omega) hne)
      rw [h n (by omega) (Ne.symm e)]
      omega

theorem cnt_pos (n : Nat) (f : Nat → Bool) (off : Nat) (hoff : off < n) (h : f off = true) :
    1 ≤ cnt n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cnt_succ_last]
    by_cases e : off = n
    · subst e; simp [h]
    · have := ih (by omega); omega

end Http1EngineRules
