module
public import Http1Engine.Effect.Rules.Insert
import all FictionetEngineHttp1.Groups.connection_Rules_send_request
@[expose] public section

/-! # Effect lemma for `connection.Rules.send_request` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.send_request`. -/
inductive SendRequestRun (r : connection.Rules P) (info : connection.Info)
    (o : Option U64) (r' : connection.Rules P) : Prop where
  | none (r1 : connection.Rules P) (hins : connection.Rules.insert r info = ok (none, r1))
      (ho : o = none) (hr : r' = r1)
  | some (n : U64) (r1 : connection.Rules P) (hins : connection.Rules.insert r info = ok (some n, r1))
      (ho : o = some n) (hr : r' = { r1 with stop_requests := info.close })

/-- Two-way effect lemma for `connection.Rules.send_request`. -/
theorem send_request_iff (r : connection.Rules P) (info : connection.Info)
    (o : Option U64) (r' : connection.Rules P) :
    connection.Rules.send_request r info = ok (o, r') ↔ SendRequestRun r info o r' := by
  unfold connection.Rules.send_request
  constructor
  · intro h
    ok_simp h
    obtain ⟨o1, h⟩ := h
    obtain ⟨r1, hins, h⟩ := h
    cases o1 with
    | none =>
      simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .none r1 hins h.1.symm h.2.symm
    | some n =>
      simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .some n r1 hins h.1.symm h.2.symm
  · intro h
    cases h with
    | none r1 hins ho hr => rw [hins, Std.bind_ok]; simp [ho, hr]
    | some n r1 hins ho hr => rw [hins, Std.bind_ok]; simp [ho, hr]

/-- `send_request`: the request goes in its row; "close" stops requests. -/
theorem send_request_ok {r : connection.Rules P} {info : connection.Info}
    {p : Option U64 × connection.Rules P} (hs : r.start.val < P.val) (hp : r.pending.val < P.val)
    (h : connection.Rules.send_request r info = ok p) :
    p.1 = some r.next_number ∧ ∃ r1, client_Inserted r r1 info ∧ p.2 = { r1 with stop_requests := info.close } := by
  cases (send_request_iff r info p.1 p.2).mp h with
  | none r1 hins _ _ =>
    obtain ⟨ho, -⟩ := client_insert_ok hs hp hins
    cases ho
  | some n r1 hins ho hr =>
    obtain ⟨hn, hI⟩ := client_insert_ok hs hp hins
    have heq := Option.some.inj hn; subst heq
    exact ⟨ho, r1, hI, hr⟩

end Http1EngineRules
