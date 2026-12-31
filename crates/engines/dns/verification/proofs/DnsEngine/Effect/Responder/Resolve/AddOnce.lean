import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::add_once`, the one place proofs read it

Adds zone row `d` to the answer unless it is among the first `before` rows
there: it walks them and stops at the first that `same_as_row` says is row
`d`'s record; past the last, it `add`s the row with its own owner. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace AddOnce

/-- The walk over the first `before` rows from `n`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (before d : Usize) (row : responder.RecordRow) :
    Usize → core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | present {n : Usize} {r : fictionet_proto_dns.dns_message.Record}
      (lt : n.val < before.val) (read : responder.write.Server.row MI s n = ok r)
      (same : responder.resolve.Server.same_as_row MI s r row = ok true) :
      Walk MI s reply before d row n (.Ok ()) s reply
  | next {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record}
      {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
      {reply' : responder.write.Reply}
      (lt : n.val < before.val) (read : responder.write.Server.row MI s n = ok r)
      (same : responder.resolve.Server.same_as_row MI s r row = ok false)
      (step : n1.val = n.val + 1) (rest : Walk MI s reply before d row n1 res s' reply') :
      Walk MI s reply before d row n res s' reply'
  | added {n data : Usize} {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (past : before.val ≤ n.val)
      (add : responder.resolve.Server.add MI s reply .Answer d .Own = ok (.Ok data, s1, reply1)) :
      Walk MI s reply before d row n (.Ok ()) s1 reply1
  | full {n : Usize} {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (past : before.val ≤ n.val)
      (add : responder.resolve.Server.add MI s reply .Answer d .Own = ok (.Err (), s1, reply1)) :
      Walk MI s reply before d row n (.Err ()) s1 reply1

/-- What a run of `add_once` answered: row `d` read, then the walk from the
answer's first row. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (before d : Usize) :
    core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | mk {row : responder.RecordRow} {res : core.result.Result Unit responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (read : responder.store.Server.record MI s d = ok row)
      (walk : Walk MI s reply before d row 0#usize res s' reply') :
      Run MI s reply before d res s' reply'

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {before d : Usize}
    {row : responder.RecordRow} {n : Usize} {res : core.result.Result Unit responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (walk : Walk MI s reply before d row n res s' reply') :
    responder.resolve.Server.add_once_loop MI s reply before d row n = ok (res, s', reply') := by
  induction walk with
  | @present n r lt read same =>
    unfold responder.resolve.Server.add_once_loop
    have : n < before := by scalar_tac
    simp only [this, ↓reduceIte, read, same, bind_ok]
  | @next n n1 r res s' reply' lt read same step rest ih =>
    unfold responder.resolve.Server.add_once_loop
    have : n < before := by scalar_tac
    simp only [this, ↓reduceIte, read, same, bind_ok, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega), bind_ok, ih]
  | @added n data s1 reply1 past add =>
    unfold responder.resolve.Server.add_once_loop
    have : ¬ n < before := by scalar_tac
    simp only [this, ↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_ok]
  | @full n s1 reply1 past add =>
    unfold responder.resolve.Server.add_once_loop
    have : ¬ n < before := by scalar_tac
    simp only [this, ↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_err, residual_err]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {before d : Usize}
    {row : responder.RecordRow} {n : Usize} {res : core.result.Result Unit responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.add_once_loop MI s reply before d row n = ok (res, s', reply')) :
    Walk MI s reply before d row n res s' reply' := by
  unfold responder.resolve.Server.add_once_loop at h
  split at h
  · rename_i lt
    have lt' : n.val < before.val := by scalar_tac
    obtain ⟨r, read, h⟩ := bind_inv h
    obtain ⟨same, hsame, h⟩ := bind_inv h
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      have step : n1.val = n.val + 1 := by have := add_val hn1; simpa using this
      exact .next lt' read hsame step (to_walk h)
    · simp only [↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .present lt' read hsame
  · rename_i ge
    have past : before.val ≤ n.val := by scalar_tac
    obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
    have add := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases ra with
    | Ok data =>
      simp only [branch_ok, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .added past add
    | Err u =>
      cases u
      simp only [branch_err, bind_ok, residual_err] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .full past add
termination_by Usize.max + 1 - n.val
decreasing_by have := add_val hn1; have := n1.hBounds; simp at this; scalar_tac

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {before d : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (run : Run MI s reply before d res s' reply') :
    responder.resolve.Server.add_once MI s reply before d = ok (res, s', reply') := by
  cases run with
  | mk read walk =>
    unfold responder.resolve.Server.add_once
    rw [read, bind_ok, of_walk walk]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {before d : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.add_once MI s reply before d = ok (res, s', reply')) :
    Run MI s reply before d res s' reply' := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, read, h⟩ := bind_inv h
  exact .mk read (to_walk h)

end AddOnce

/-- The effect lemma of `add_once`. -/
theorem add_once_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (before d : Usize) (res : core.result.Result Unit responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.add_once MI s reply before d = ok (res, s', reply') ↔
      AddOnce.Run MI s reply before d res s' reply' :=
  ⟨AddOnce.to_run, AddOnce.of_run⟩

end DnsEffect.Responder.Resolve
