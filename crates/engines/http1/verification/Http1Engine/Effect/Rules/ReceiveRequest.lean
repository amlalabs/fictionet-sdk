module
public import Http1Engine.Effect.Rules.Insert
import all FictionetEngineHttp1.Groups.connection_Rules_receive_request
@[expose] public section

/-! # Effect lemma for `connection.Rules.receive_request` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.receive_request`. -/
inductive ReceiveRequestRun (r : connection.Rules P) (info : connection.Info)
    (o : Option U64) (r' : connection.Rules P) : Prop where
  | stopped (hsr : r.stop_requests = true) (ho : o = none) (hr : r' = r)
  | insertNone (hsr : r.stop_requests = false) (r1 : connection.Rules P)
      (hins : connection.Rules.insert r info = ok (none, r1))
      (ho : o = none) (hr : r' = r1)
  | closeNoErr (hsr : r.stop_requests = false) (n : U64) (r1 : connection.Rules P)
      (hins : connection.Rules.insert r info = ok (some n, r1))
      (hcl : info.close = true) (herr : info.error = none)
      (ho : o = some n) (hr : r' = { r1 with process_limit := some n, stop_requests := true })
  | closeErr (hsr : r.stop_requests = false) (n : U64) (r1 : connection.Rules P)
      (hins : connection.Rules.insert r info = ok (some n, r1))
      (hcl : info.close = true) (herr : info.error ≠ none)
      (ho : o = some n) (hr : r' = { r1 with stop_requests := true })
  | open_ (hsr : r.stop_requests = false) (n : U64) (r1 : connection.Rules P)
      (hins : connection.Rules.insert r info = ok (some n, r1))
      (hcl : info.close = false) (ho : o = some n) (hr : r' = r1)

/-- Two-way effect lemma for `connection.Rules.receive_request`. -/
theorem receive_request_iff (r : connection.Rules P) (info : connection.Info)
    (o : Option U64) (r' : connection.Rules P) :
    connection.Rules.receive_request r info = ok (o, r') ↔ ReceiveRequestRun r info o r' := by
  unfold connection.Rules.receive_request
  constructor
  · intro h
    split at h
    · simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .stopped ‹_› h.1.symm h.2.symm
    · rename_i hsr
      have hsr' : r.stop_requests = false := by simpa using hsr
      ok_simp h
      obtain ⟨o1, h⟩ := h
      obtain ⟨r1, hins, h⟩ := h
      cases o1 with
      | none =>
        simp only [ok_eq_ok, Prod.mk.injEq] at h
        exact .insertNone hsr' r1 hins h.1.symm h.2.symm
      | some n =>
        dsimp only at h
        cases hcl : info.close with
        | true =>
          rw [hcl] at h; simp only [↓reduceIte] at h
          cases herr : info.error with
          | none =>
            rw [herr] at h; simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
              ok_eq_ok, Prod.mk.injEq] at h
            exact .closeNoErr hsr' n r1 hins hcl herr h.1.symm h.2.symm
          | some e =>
            rw [herr] at h; simp only [core.option.Option.is_none, Option.isNone_some,
              Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
            exact .closeErr hsr' n r1 hins hcl (by rw [herr]; simp) h.1.symm h.2.symm
        | false =>
          rw [hcl] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
          exact .open_ hsr' n r1 hins hcl h.1.symm h.2.symm
  · intro h
    cases h with
    | stopped hsr ho hr => simp [hsr, ho, hr]
    | insertNone hsr r1 hins ho hr => simp [hsr, hins, ho, hr]
    | closeNoErr hsr n r1 hins hcl herr ho hr =>
      simp [hsr, hins, hcl, core.option.Option.is_none, herr, ho, hr]
    | closeErr hsr n r1 hins hcl herr ho hr =>
      cases he : info.error with
      | none => exact absurd he herr
      | some _ => simp [hsr, hins, hcl, core.option.Option.is_none, ho, hr]
    | open_ hsr n r1 hins hcl ho hr => simp [hsr, hins, hcl, ho, hr]

/-- Postcondition when `receive_request` accepts a request. -/
structure ReceiveRequestPost (r r1 r' : connection.Rules P) (info : connection.Info)
    (num : Option U64) : Prop where
  was_open : r.stop_requests = false
  number : num = some r.next_number
  inserted : Inserted r r1 info
  rows : r'.rows = r1.rows
  start : r'.start = r1.start
  pending : r'.pending = r1.pending
  first : r'.first = r1.first
  next_number : r'.next_number = r1.next_number
  errors : r'.errors = r1.errors
  unrepeatable : r'.unrepeatable = r1.unrepeatable
  stop_requests : r'.stop_requests = info.close
  stop_processing : r'.stop_processing = r.stop_processing

theorem receive_request_ok (r : connection.Rules P) (info : connection.Info)
    (p : Option U64 × connection.Rules P) (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.receive_request r info = ok p) :
    (p.1 = none ∧ p.2 = r) ∨ ∃ r1, ReceiveRequestPost r r1 p.2 info p.1 := by
  cases (receive_request_iff r info p.1 p.2).mp h with
  | stopped _ ho hr => exact Or.inl ⟨ho, hr⟩
  | insertNone _ r1 hins ho hr =>
    rcases insert_ok r info none r1 hs hp hins with ⟨-, rfl⟩ | ⟨hc, -⟩
    · exact Or.inl ⟨ho, hr⟩
    · cases hc
  | closeNoErr hsr n r1 hins hcl _ ho hr =>
    rcases insert_ok r info (some n) r1 hs hp hins with ⟨hc, -⟩ | ⟨hn, hI⟩
    · cases hc
    · have hne := Option.some.inj hn; subst hne
      rw [hr]
      exact Or.inr ⟨r1, {
        was_open := hsr, number := ho, inserted := hI
        rows := rfl, start := rfl, pending := rfl, first := rfl
        next_number := rfl, errors := rfl, unrepeatable := rfl
        stop_requests := hcl.symm, stop_processing := hI.stopProc
      }⟩
  | closeErr hsr n r1 hins hcl _ ho hr =>
    rcases insert_ok r info (some n) r1 hs hp hins with ⟨hc, -⟩ | ⟨hn, hI⟩
    · cases hc
    · have hne := Option.some.inj hn; subst hne
      rw [hr]
      exact Or.inr ⟨r1, {
        was_open := hsr, number := ho, inserted := hI
        rows := rfl, start := rfl, pending := rfl, first := rfl
        next_number := rfl, errors := rfl, unrepeatable := rfl
        stop_requests := hcl.symm, stop_processing := hI.stopProc
      }⟩
  | open_ hsr n r1 hins hcl ho hr =>
    rcases insert_ok r info (some n) r1 hs hp hins with ⟨hc, -⟩ | ⟨hn, hI⟩
    · cases hc
    · have hne := Option.some.inj hn; subst hne
      rw [hr]
      exact Or.inr ⟨r1, {
        was_open := hsr, number := ho, inserted := hI
        rows := rfl, start := rfl, pending := rfl, first := rfl
        next_number := rfl, errors := rfl, unrepeatable := rfl
        stop_requests := by rw [hI.stopReq, hsr, hcl]
        stop_processing := hI.stopProc
      }⟩

/-- Unconditional numbering lemma for `connection.Rules.receive_request`. -/
theorem receive_request_number (rs : connection.Rules P) (info : connection.Info) :
    Http1EngineLengthBody.Ok (connection.Rules.receive_request rs info) fun p =>
      ∀ n, p.1 = some n → n = rs.next_number := by
  intro p h n hn
  cases (receive_request_iff rs info p.1 p.2).mp h with
  | stopped _ ho _ | insertNone _ _ _ ho _ => rw [ho] at hn; cases hn
  | closeNoErr _ n' r1 hins _ _ ho _ | closeErr _ n' r1 hins _ _ ho _ | open_ _ n' r1 hins _ ho _ =>
    have heq := Option.some.inj (ho.symm.trans hn); subst heq
    exact rules_insert_number rs info (some n', r1) hins n' rfl

/-- `receive_request` cannot return `none` when `stop_requests = false` and `pending < P`. -/
theorem receive_request_ne_none (r rr : connection.Rules P)
    (info : connection.Info) (hst : r.start.val < P.val) (_hpP : r.pending.val ≤ P.val)
    (hsr0 : r.stop_requests = false) (hlt : r.pending.val < P.val)
    (hrr : connection.Rules.receive_request r info = ok (none, rr)) : False := by
  cases (receive_request_iff r info none rr).mp hrr with
  | stopped hsr _ _ => rw [hsr0] at hsr; cases hsr
  | insertNone _ r1 hins _ _ =>
    obtain ⟨ho, -⟩ := insert_of_lt r info (none, r1) hst hlt hins
    cases ho
  | closeNoErr _ _ _ _ _ _ ho _ | closeErr _ _ _ _ _ _ ho _ | open_ _ _ _ _ _ ho _ => cases ho

/-- `receive_request` returns `(none, r)` when `stop_requests = true`. -/
theorem receive_request_stopped (r rr : connection.Rules P)
    (info : connection.Info) (o : Option U64) (hsr : r.stop_requests = true)
    (hrr : connection.Rules.receive_request r info = ok (o, rr)) :
    o = none ∧ rr = r := by
  cases (receive_request_iff r info o rr).mp hrr with
  | stopped _ ho hr => exact ⟨ho, hr⟩
  | insertNone hsr0 _ _ _ _ | closeNoErr hsr0 _ _ _ _ _ _ _
  | closeErr hsr0 _ _ _ _ _ _ _ | open_ hsr0 _ _ _ _ _ _ =>
    rw [hsr] at hsr0; cases hsr0

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

theorem rules_receive_request_ne_none {P : Usize} (r rr : connection.Rules P)
    (info : connection.Info) (hst : r.start.val < P.val) (hpP : r.pending.val ≤ P.val)
    (hsr0 : r.stop_requests = false) (hlt : r.pending.val < P.val)
    (hrr : connection.Rules.receive_request r info = ok (none, rr)) : False :=
  Http1EngineRules.receive_request_ne_none r rr info hst hpP hsr0 hlt hrr

theorem rules_receive_request_stopped {P : Usize} (r rr : connection.Rules P)
    (info : connection.Info) (o : Option U64) (hsr : r.stop_requests = true)
    (hrr : connection.Rules.receive_request r info = ok (o, rr)) :
    o = none ∧ rr = r :=
  Http1EngineRules.receive_request_stopped r rr info o hsr hrr

end Http1EngineRuns
