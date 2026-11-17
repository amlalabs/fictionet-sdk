import FreshTid

/-! # Response matching on the client pending table

A response is looked up by connection AND transaction identifier, and
only a request already handed to TCP management can match it
[TCP 4.4.1.3; `Spec.Matches`]. Each row of `ClientPending` is keyed by its
connection and records whether its request was sent, so the table can
answer that lookup itself:

* `matching_spec`, `complete_spec`: the lookup returns, and completion
  retires, exactly a sent row on the response's connection;
* `complete_wrong_connection`, `complete_unsent`: any other response leaves
  the pending table as it was;
* `close_next_spec`, `close_next_keeps_others`: closing a connection
  returns its transactions one at a time, each once, and keeps every row
  of another connection;
* `sent_spec`: marking a send touches only that row;
* `holds_iff_matches`: the acceptance condition is `Spec.Matches` for the
  spec transaction the row represents. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus TableProofs

namespace ModbusMatching

variable {Q : Type}

/-- Row `tid` holds a sent transaction on `connection`, with request `q`. -/
def Holds (runtime : ClientPending Q) (connection : U64) (tid : U16) (q : Q) : Prop :=
  runtime.rows.rows.val[tid.val]? = some (some (connection, { request := q, sent := true }))

theorem cast_val (tid : U16) : (UScalar.cast .Usize tid).val = tid.val := by
  scalar_tac

theorem holds_spec (runtime : ClientPending Q) (at' : Usize) (connection : U64) :
    ClientPending.holds runtime at' connection =
      ok (decide ((runtime.rows.rows.val[at'.val]?).bind keyOf = some connection)) := by
  unfold ClientPending.holds
  rw [key_spec]
  simp only [bind_ok]
  cases (runtime.rows.rows.val[at'.val]?).bind keyOf with
  | none => simp
  | some k => simp

theorem was_sent_spec (runtime : ClientPending Q) (at' : Usize) :
    ClientPending.was_sent runtime at' =
      ok (((runtime.rows.rows.val[at'.val]?).bind valueOf).any (·.sent)) := by
  unfold ClientPending.was_sent
  rw [get_spec]
  simp only [bind_ok]
  cases (runtime.rows.rows.val[at'.val]?).bind valueOf <;> rfl

/-- The row an identifier names, read three ways. -/
theorem row_cases (o : Option (Option (U64 × Pending Q))) :
    o = none ∨ o = some none ∨ ∃ k p, o = some (some (k, p)) := by
  rcases o with _ | _ | ⟨k, p⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨k, p, rfl⟩)

theorem matched_spec (runtime : ClientPending Q) (connection : U64) (tid : U16) :
    ∃ b, ClientPending.matched runtime connection tid = ok b ∧
      (b = true ↔ ∃ q, Holds runtime connection tid q) := by
  unfold ClientPending.matched
  simp only [lift, bind_ok, holds_spec, was_sent_spec, cast_val, Holds]
  rcases row_cases (runtime.rows.rows.val[tid.val]?) with h | h | ⟨k, p, h⟩
  · simp [h]
  · simp [h, keyOf]
  · rw [h]
    by_cases hk : k = connection
    · subst hk
      cases p with
      | mk request sent => cases sent <;> simp [keyOf, valueOf]
    · simp [keyOf, hk]

theorem matching_spec (runtime : ClientPending Q) (connection : U64) (tid : U16) :
    ∃ r, ClientPending.matching runtime connection tid = ok r ∧
      ∀ q, r = some q ↔ Holds runtime connection tid q := by
  obtain ⟨b, hb, hiff⟩ := matched_spec runtime connection tid
  unfold ClientPending.matching
  rw [hb]
  cases b with
  | false =>
    refine ⟨none, by simp, fun q => ?_⟩
    simp only [reduceCtorEq, false_iff]
    intro hq
    exact absurd (hiff.mpr ⟨q, hq⟩) (by simp)
  | true =>
    obtain ⟨q0, hq0⟩ := hiff.mp rfl
    refine ⟨some q0, ?_, fun q => ?_⟩
    · simp only [↓reduceIte, lift, bind_ok, get_spec, cast_val]
      unfold Holds at hq0
      rw [hq0]
      rfl
    · constructor
      · intro h; cases h; exact hq0
      · intro hq
        unfold Holds at hq hq0
        rw [hq0] at hq
        simp only [Option.some.injEq, Prod.mk.injEq, Pending.mk.injEq, and_true, true_and] at hq
        rw [hq]

theorem complete_spec (runtime : ClientPending Q) (connection : U64) (tid : U16) :
    ∃ r next, ClientPending.complete runtime connection tid = ok (r, next) ∧
      (∀ q, r = some q ↔ Holds runtime connection tid q) ∧
      (r = none → next = runtime) ∧
      (∀ q, r = some q → next.rows.rows.val = runtime.rows.rows.val.set tid.val none) := by
  obtain ⟨b, hb, hiff⟩ := matched_spec runtime connection tid
  unfold ClientPending.complete
  rw [hb]
  cases b with
  | false =>
    refine ⟨none, runtime, by simp, fun q => ?_, fun _ => rfl, by simp⟩
    simp only [reduceCtorEq, false_iff]
    intro hq
    exact absurd (hiff.mpr ⟨q, hq⟩) (by simp)
  | true =>
    obtain ⟨q0, hq0⟩ := hiff.mp rfl
    obtain ⟨rows, hr, hrows⟩ := remove_spec runtime.rows (UScalar.cast .Usize tid)
    rw [cast_val] at hrows
    have hrow : (runtime.rows.rows.val[(UScalar.cast .Usize tid).val]?).bind id =
        some (connection, { request := q0, sent := true }) := by
      rw [cast_val]
      unfold Holds at hq0
      rw [hq0]
      rfl
    refine ⟨some q0, ⟨rows⟩, ?_, fun q => ?_, by simp, fun _ _ => hrows⟩
    · simp only [↓reduceIte, lift, bind_ok, hr, hrow]
      rfl
    · constructor
      · intro h; cases h; exact hq0
      · intro hq
        unfold Holds at hq hq0
        rw [hq0] at hq
        simp only [Option.some.injEq, Prod.mk.injEq, Pending.mk.injEq, and_true, true_and] at hq
        rw [hq]

/-- A response on another connection changes nothing [TCP 4.4.1.3]. -/
theorem complete_wrong_connection (runtime : ClientPending Q) (connection : U64) (tid : U16)
    (other : (runtime.rows.rows.val[tid.val]?).bind keyOf ≠ some connection) :
    ClientPending.complete runtime connection tid = ok (none, runtime) := by
  obtain ⟨r, next, hc, hiff, hnone, _⟩ := complete_spec runtime connection tid
  have hr : r = none := by
    cases r with
    | none => rfl
    | some q =>
      have h := (hiff q).mp rfl
      unfold Holds at h
      rw [h] at other
      exact absurd rfl other
  subst hr
  rw [hc, hnone rfl]

/-- A response to a request not yet handed to TCP changes nothing
[TCP 4.4.1.3]. -/
theorem complete_unsent (runtime : ClientPending Q) (connection : U64) (tid : U16)
    (unsent : ∀ k p, runtime.rows.rows.val[tid.val]? = some (some (k, p)) → p.sent = false) :
    ClientPending.complete runtime connection tid = ok (none, runtime) := by
  obtain ⟨r, next, hc, hiff, hnone, _⟩ := complete_spec runtime connection tid
  have hr : r = none := by
    cases r with
    | none => rfl
    | some q =>
      have h := unsent _ _ ((hiff q).mp rfl)
      simp at h
  subst hr
  rw [hc, hnone rfl]

theorem handle_pure (connection : U64) :
    Pure Handle.Insts.Fictionet_coreTableMatchesU64 connection (fun k => decide (connection = k)) :=
  fun k => ModbusDerived.handle_matches_spec connection k

/-- Closing returns one transaction of the connection and retires its row,
or, when the connection has none left, nothing and no change. -/
theorem close_next_spec (runtime : ClientPending Q) (connection : U64) :
    ∃ r next, ClientPending.close_next runtime connection = ok (r, next) ∧
      (r = none → next = runtime ∧
        ∀ i : Nat, (runtime.rows.rows.val[i]?).bind keyOf ≠ some connection) ∧
      (∀ tid q, r = some (tid, q) → ∃ sent,
        runtime.rows.rows.val[tid.val]? = some (some (connection, { request := q, sent })) ∧
        next.rows.rows.val = runtime.rows.rows.val.set tid.val none) := by
  obtain ⟨found, hf, hfv⟩ := find_spec Handle.Insts.Fictionet_coreTableMatchesU64 runtime.rows
    connection (fun k => decide (connection = k)) (handle_pure connection)
  unfold ClientPending.close_next
  rw [hf]
  simp only [bind_ok]
  cases found with
  | none =>
    refine ⟨none, runtime, rfl, fun _ => ⟨rfl, fun i hi => ?_⟩, by simp⟩
    have hnone : runtime.rows.rows.val.findIdx? (hit (fun k => decide (connection = k))) = none := by
      rw [← hfv]; rfl
    rw [List.findIdx?_eq_none_iff] at hnone
    cases hrow : runtime.rows.rows.val[i]? with
    | none => rw [hrow] at hi; simp at hi
    | some o =>
      have hmem := List.mem_of_getElem? hrow
      have := hnone o hmem
      cases o with
      | none => rw [hrow] at hi; simp [keyOf] at hi
      | some e =>
        rw [hrow] at hi
        simp only [Option.bind_some, keyOf, Option.some.injEq] at hi
        simp [hit, hi] at this
  | some at' =>
    have hj : runtime.rows.rows.val.findIdx? (hit (fun k => decide (connection = k))) =
        some at'.val := by rw [← hfv]; rfl
    obtain ⟨hlen, hhit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    obtain ⟨rows, hr, hrows⟩ := remove_spec runtime.rows at'
    have hat : at'.val < 16 := by simpa [rows_length] using hlen
    have hcast : (UScalar.cast .U16 at').val = at'.val := by scalar_tac
    cases hrow : runtime.rows.rows.val[at'.val] with
    | none => rw [hrow] at hhit; simp [hit] at hhit
    | some e =>
      obtain ⟨k, p⟩ := e
      rw [hrow] at hhit
      simp only [hit, decide_eq_true_eq] at hhit
      subst hhit
      have hget : runtime.rows.rows.val[at'.val]? = some (some (connection, p)) := by
        rw [List.getElem?_eq_getElem hlen, hrow]
      rw [hget] at hr
      simp only [Option.bind_some, id] at hr
      refine ⟨some (UScalar.cast .U16 at', p.request), ⟨rows⟩, ?_, by simp, ?_⟩
      · simp only [hr, bind_ok, lift]
        rfl
      · intro tid q heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨htid, hq⟩ := heq
        subst htid hq
        rw [hcast]
        exact ⟨p.sent, by rw [hget], hrows⟩

/-- Closing one connection keeps every row of another connection. -/
theorem close_next_keeps_others (runtime : ClientPending Q) (connection : U64)
    (r : Option (U16 × Q)) (next : ClientPending Q)
    (h : ClientPending.close_next runtime connection = ok (r, next))
    (i : Nat) (other : (runtime.rows.rows.val[i]?).bind keyOf ≠ some connection) :
    next.rows.rows.val[i]? = runtime.rows.rows.val[i]? := by
  obtain ⟨r', next', hc, hnone, hsome⟩ := close_next_spec runtime connection
  rw [hc] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases r' with
  | none => rw [(hnone rfl).1]
  | some e =>
    obtain ⟨tid, q⟩ := e
    obtain ⟨sent, hrow, hrows⟩ := hsome tid q rfl
    have hi : i ≠ tid.val := by
      intro hi
      subst hi
      rw [hrow] at other
      exact other rfl
    rw [hrows, List.getElem?_set_ne (Ne.symm hi)]

/-- Marking a send sets that row's `sent` and leaves every other row. -/
theorem sent_spec (runtime : ClientPending Q) (tid : U16) :
    ∃ b next, ClientPending.sent runtime tid = ok (b, next) ∧
      next.rows.rows.val = runtime.rows.rows.val.modify tid.val
        (fun o => match o with
          | some (k, p) => some (k, { p with sent := true })
          | none => none) := by
  obtain ⟨back, hg, hb⟩ := get_mut_spec runtime.rows (UScalar.cast .Usize tid)
  unfold ClientPending.sent
  simp only [lift, bind_ok, hg]
  rw [cast_val] at hb ⊢
  have hfun : ∀ x : Option (Pending Q),
      (∀ e, runtime.rows.rows.val[tid.val]? = some (some e) →
        putValue x (some e) = some (e.1, { e.2 with sent := true })) →
      (back x).rows.val = runtime.rows.rows.val.modify tid.val
        (fun o => match o with
          | some (k, p) => some (k, { p with sent := true })
          | none => none) := by
    intro x hx
    rw [hb x]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_modify]
      split
      · next hj =>
        subst hj
        have hl : tid.val < runtime.rows.rows.val.length := by simpa using h2
        cases ho : runtime.rows.rows.val[tid.val] with
        | none => rfl
        | some e =>
          rw [hx e (by rw [List.getElem?_eq_getElem hl, ho])]
      · rfl
  cases hv : (runtime.rows.rows.val[tid.val]?).bind valueOf with
  | none =>
    refine ⟨false, ⟨back none⟩, rfl, hfun none fun e he => ?_⟩
    rw [he] at hv
    simp [valueOf] at hv
  | some pending =>
    refine ⟨true, ⟨back (some { pending with sent := true })⟩, rfl, hfun _ fun e he => ?_⟩
    rw [he] at hv
    simp only [Option.bind_some, valueOf, Option.some.injEq] at hv
    subst hv
    rfl


/-- A response's transaction identifier, as the spec reads it. -/
def tidOf (tid : U16) : Fin 65536 := ⟨tid.val, by scalar_tac⟩

/-- A row that represents a spec transaction (same connection, identifier
and send flag) answers a response exactly when `Spec.Matches` does: the
response's connection and identifier name that transaction, and its
request has been sent [TCP 4.4.1.3]. -/
theorem holds_iff_matches (runtime : ClientPending Q) (p : Spec.Pending) (k : U64)
    (pending : Pending Q) (tid : U16)
    (hrow : runtime.rows.rows.val[tid.val]? = some (some (k, pending)))
    (hc : p.connection = k.val) (ht : p.tid.val = tid.val) (hs : p.everSent = pending.sent)
    (connection : U64) :
    Spec.Matches p connection.val (tidOf tid) ↔ ∃ q, Holds runtime connection tid q := by
  have htid : p.tid = tidOf tid := Fin.ext ht
  unfold Spec.Matches Holds
  rw [hrow]
  constructor
  · rintro ⟨hconn, -, hsent⟩
    have hk : k = connection := UScalar.eq_of_val_eq (hc.symm.trans hconn)
    subst hk
    refine ⟨pending.request, ?_⟩
    cases pending
    simp_all
  · rintro ⟨q, hq⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨hc, htid, hs⟩

#print axioms matched_spec
#print axioms matching_spec
#print axioms complete_spec
#print axioms complete_wrong_connection
#print axioms complete_unsent
#print axioms close_next_spec
#print axioms close_next_keeps_others
#print axioms sent_spec
#print axioms holds_iff_matches

end ModbusMatching
