module
public import Http1Engine.Effect.Rules.Slot
import all FictionetEngineHttp1.Groups.connection_Rules_insert
@[expose] public section

/-! # Effect lemma for `connection.Rules.insert` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.insert`. -/
inductive InsertRun (r : connection.Rules P) (info : connection.Info)
    (o : Option U64) (r' : connection.Rules P) : Prop where
  | full (hge : r.pending ≥ P) (ho : o = none) (hr : r' = r)
  | badSlot (hlt : ¬ r.pending ≥ P) (at_ : Usize)
      (hslot : connection.Rules.slot r r.pending = ok at_) (hge : at_ ≥ P)
      (ho : o = none) (hr : r' = r)
  | withError (hlt : ¬ r.pending ≥ P) (at_ : Usize)
      (hslot : connection.Rules.slot r r.pending = ok at_) (hat : ¬ at_ ≥ P)
      (old : connection.Info) (hold : r.rows.val[at_.val]? = some old)
      (i : Usize) (hi : r.pending + 1#usize = ok i)
      (i2 : Usize) (hi2 : (if info.traits.idempotent then ok r.unrepeatable else r.unrepeatable + 1#usize) = ok i2)
      (herr : info.error.isSome = true)
      (i3 : Usize) (hi3 : r.errors + 1#usize = ok i3)
      (ho : o = some r.next_number)
      (hr : r' = { r with
        rows := r.rows.set at_ info
        pending := i
        next_number := core.num.U64.wrapping_add r.next_number 1#u64
        errors := i3
        unrepeatable := i2 })
  | noError (hlt : ¬ r.pending ≥ P) (at_ : Usize)
      (hslot : connection.Rules.slot r r.pending = ok at_) (hat : ¬ at_ ≥ P)
      (old : connection.Info) (hold : r.rows.val[at_.val]? = some old)
      (i : Usize) (hi : r.pending + 1#usize = ok i)
      (i2 : Usize) (hi2 : (if info.traits.idempotent then ok r.unrepeatable else r.unrepeatable + 1#usize) = ok i2)
      (herr : info.error.isSome = false)
      (ho : o = some r.next_number)
      (hr : r' = { r with
        rows := r.rows.set at_ info
        pending := i
        next_number := core.num.U64.wrapping_add r.next_number 1#u64
        unrepeatable := i2 })

/-- Two-way effect lemma for `connection.Rules.insert`. -/
theorem insert_iff (r : connection.Rules P) (info : connection.Info)
    (o : Option U64) (r' : connection.Rules P) :
    connection.Rules.insert r info = ok (o, r') ↔ InsertRun r info o r' := by
  unfold connection.Rules.insert
  constructor
  · intro h
    split at h
    · simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .full ‹_› h.1.symm h.2.symm
    · ok_simp h
      obtain ⟨at_, hslot, h⟩ := h
      split at h
      · simp only [ok_eq_ok, Prod.mk.injEq] at h
        exact .badSlot ‹_› at_ hslot ‹_› h.1.symm h.2.symm
      · ok_simp h
        obtain ⟨x, h⟩ := h
        obtain ⟨back, hx, h⟩ := h
        obtain ⟨i, hi, h⟩ := h
        obtain ⟨i1, hi1, h⟩ := h
        obtain ⟨i2, hi2, h⟩ := h
        obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
        have hi1' : i1 = core.num.U64.wrapping_add r.next_number 1#u64 := (ok_eq_ok.mp hi1).symm
        subst hi1'
        split at h
        · rename_i he
          ok_simp h
          obtain ⟨i3, hi3, h⟩ := h
          simp only [Prod.mk.injEq] at h
          exact .withError ‹_› at_ hslot ‹_› x hxv i hi i2 hi2 (by simpa using he) i3 hi3 h.1.symm h.2.symm
        · rename_i he
          simp only [ok_eq_ok, Prod.mk.injEq] at h
          exact .noError ‹_› at_ hslot ‹_› x hxv i hi i2 hi2 (by simpa using he) h.1.symm h.2.symm
  · intro h
    cases h with
    | full hge ho hr => simp [hge, ho, hr]
    | badSlot hlt at_ hslot hge ho hr =>
      simp only [hlt, ↓reduceIte]; rw [hslot]; simp only [bind_ok, hge, ↓reduceIte, ho, hr]
    | withError hlt at_ hslot hat old hold i hi i2 hi2 herr i3 hi3 ho hr =>
      simp only [hlt, ↓reduceIte]; rw [hslot]; simp only [bind_ok, hat, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hold]
      simp only [bind_ok]; rw [hi]; simp only [bind_ok, lift]; rw [hi2]; simp only [bind_ok]
      cases he : info.error <;> simp [he] at herr
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      rw [hi3]; simp [ho, hr]
    | noError hlt at_ hslot hat old hold i hi i2 hi2 herr ho hr =>
      simp only [hlt, ↓reduceIte]; rw [hslot]; simp only [bind_ok, hat, ↓reduceIte]
      rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hold]
      simp only [bind_ok]; rw [hi]; simp only [bind_ok, lift]; rw [hi2]; simp only [bind_ok]
      cases he : info.error <;> simp [he] at herr
      simp [core.option.Option.is_some, ho, hr]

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
  gate : r'.recovery_gate = r.recovery_gate
  rows_val : r'.rows.val = r.rows.val.set ((r.start.val + r.pending.val) % P.val) info
  rows : ∀ k < P.val, rowAt r' k = if k = r.pending.val then some info else rowAt r k

private theorem unrep_val_of {r : connection.Rules P} {info : connection.Info} {i2 : Usize}
    (hi2 : (if info.traits.idempotent then ok r.unrepeatable else r.unrepeatable + 1#usize) = ok i2) :
    i2.val = r.unrepeatable.val + (if info.traits.idempotent then 0 else 1) := by
  split at hi2
  · rename_i hid; rw [← ok_eq_ok.mp hi2]; simp [hid]
  · rename_i hid; rw [uadd_ok hi2]; simp [hid]

theorem insert_ok (r : connection.Rules P) (info : connection.Info) (o : Option U64)
    (r' : connection.Rules P) (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.insert r info = ok (o, r')) :
    (o = none ∧ r' = r) ∨ (o = some r.next_number ∧ Inserted r r' info) := by
  cases (insert_iff r info o r').mp h with
  | full _ ho hr => exact Or.inl ⟨ho, hr⟩
  | badSlot _ _ _ _ ho hr => exact Or.inl ⟨ho, hr⟩
  | withError hlt at_ hslot _ _ _ i hi i2 hi2 herr i3 hi3 ho hr =>
    have hlt' : r.pending.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
    have hsl := slot_ok r r.pending at_ hs hp hslot
    have hrows := fun k hk => rowAt_set r r' at_ info r.pending.val (by rw [hr]) (by rw [hr]) hs hsl.1 hlt' k hk
    subst ho; subst hr
    exact Or.inr ⟨rfl, {
      room := hlt', start := rfl, pending := by simp [uadd_ok hi], first := rfl
      next := by simp [u64_size']
      errors := by rw [herr]; simp [uadd_ok hi3]
      unrepeatable := unrep_val_of hi2
      limit := rfl, stopReq := rfl, stopProc := rfl, gate := rfl
      rows_val := by simp [Array.set_val_eq, hsl.1]
      rows := hrows
    }⟩
  | noError hlt at_ hslot _ _ _ i hi i2 hi2 herr ho hr =>
    have hlt' : r.pending.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
    have hsl := slot_ok r r.pending at_ hs hp hslot
    have hrows := fun k hk => rowAt_set r r' at_ info r.pending.val (by rw [hr]) (by rw [hr]) hs hsl.1 hlt' k hk
    subst ho; subst hr
    exact Or.inr ⟨rfl, {
      room := hlt', start := rfl, pending := by simp [uadd_ok hi], first := rfl
      next := by simp [u64_size']
      errors := by rw [herr]; simp
      unrepeatable := unrep_val_of hi2
      limit := rfl, stopReq := rfl, stopProc := rfl, gate := rfl
      rows_val := by simp [Array.set_val_eq, hsl.1]
      rows := hrows
    }⟩

/-- When `pending < P` and `start < P`, `insert` always records the request. -/
theorem insert_of_lt (r : connection.Rules P) (info : connection.Info)
    (p : Option U64 × connection.Rules P) (hs : r.start.val < P.val) (hp : r.pending.val < P.val)
    (h : connection.Rules.insert r info = ok p) :
    p.1 = some r.next_number ∧ Inserted r p.2 info := by
  have hne : p.1 ≠ none := by
    cases (insert_iff r info p.1 p.2).mp h with
    | full hge _ _ => have := (UScalar.le_equiv _ _).mp hge; omega
    | badSlot _ at_ hslot hge _ _ =>
      have hsl := slot_ok r r.pending at_ hs (by omega) hslot
      have := (UScalar.le_equiv _ _).mp hge; omega
    | withError _ _ _ _ _ _ _ _ _ _ _ _ _ ho _ => rw [ho]; simp
    | noError _ _ _ _ _ _ _ _ _ _ _ ho _ => rw [ho]; simp
  rcases insert_ok r info p.1 p.2 hs (by omega) h with ⟨h0, -⟩ | h1
  · exact absurd h0 hne
  · exact h1

/-- Unconditional numbering lemma for `connection.Rules.insert`. -/
theorem rules_insert_number (rs : connection.Rules P) (info : connection.Info) :
    Http1EngineLengthBody.Ok (connection.Rules.insert rs info) fun p =>
      ∀ n, p.1 = some n → n = rs.next_number := by
  intro p h n hn
  cases (insert_iff rs info p.1 p.2).mp h with
  | full _ ho _ | badSlot _ _ _ _ ho _ => rw [ho] at hn; cases hn
  | withError _ _ _ _ _ _ _ _ _ _ _ _ _ ho _ | noError _ _ _ _ _ _ _ _ _ _ _ ho _ =>
    rw [ho] at hn; exact (Option.some.inj hn).symm

/-- What `insert` did to the ring when it recorded a request. -/
structure client_Inserted (r r' : connection.Rules P) (info : connection.Info) : Prop where
  rows : r'.rows.val = r.rows.val.set ((r.start.val + r.pending.val) % P.val) info
  start : r'.start = r.start
  pending : r'.pending.val = r.pending.val + 1
  first : r'.first = r.first
  next : r'.next_number.val = (r.next_number.val + 1) % 2 ^ 64
  unrep : r'.unrepeatable.val = r.unrepeatable.val + (if info.traits.idempotent then 0 else 1)
  stop : r'.stop_requests = r.stop_requests
  gate : r'.recovery_gate = r.recovery_gate

theorem client_insert_ok {r : connection.Rules P} {info : connection.Info}
    {p : Option U64 × connection.Rules P} (hs : r.start.val < P.val) (hp : r.pending.val < P.val)
    (h : connection.Rules.insert r info = ok p) : p.1 = some r.next_number ∧ client_Inserted r p.2 info := by
  obtain ⟨ho, hI⟩ := insert_of_lt r info p hs hp h
  exact ⟨ho, {
    rows := hI.rows_val, start := hI.start, pending := hI.pending, first := hI.first
    next := hI.next, unrep := hI.unrepeatable, stop := hI.stopReq, gate := hI.gate
  }⟩

end Http1EngineRules
