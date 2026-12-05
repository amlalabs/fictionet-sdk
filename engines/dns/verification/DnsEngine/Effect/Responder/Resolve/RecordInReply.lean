import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Resolve.Push

/-! # `Server::record_in_reply`, the one place proofs read it

Whether the additional section (the glue and the other additional records,
after the answers, the authorities and OPT's row) holds zone row `row`'s
record: it walks those rows in order and stops at the first that
`same_as_row` says is `row`'s.

`Walk` is the walk, one constructor per way a row ends it or passes it on;
callers read `record_in_reply_effect` and never the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace RecordInReply

/-- The walk over rows `n` up to `stop` of the sections. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (row : responder.RecordRow) (stop : Usize) : Usize → Bool → Prop
  | done {n : Usize} (past : stop.val ≤ n.val) : Walk MI s row stop n false
  | found {n : Usize} {r : fictionet_proto_dns.dns_message.Record} (lt : n.val < stop.val)
      (read : responder.write.Server.row MI s n = ok r)
      (same : responder.resolve.Server.same_as_row MI s r row = ok true) :
      Walk MI s row stop n true
  | next {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record} {b : Bool}
      (lt : n.val < stop.val) (read : responder.write.Server.row MI s n = ok r)
      (same : responder.resolve.Server.same_as_row MI s r row = ok false)
      (step : n1.val = n.val + 1) (rest : Walk MI s row stop n1 b) :
      Walk MI s row stop n b

/-- What a run of `record_in_reply` answered: the walk over the additional
section's rows. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (row : responder.RecordRow) : Bool → Prop
  | mk {start stop : Usize} {b : Bool}
      (start_ : start.val = reply.answers.val + reply.authorities.val + optRow reply)
      (stop_ : stop.val = start.val + reply.glue.val + reply.extra.val)
      (walk : Walk MI s row stop start b) : Run MI s reply row b

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk {s : responder.Server M Z R B O S X} {row : responder.RecordRow} {stop n : Usize}
    {b : Bool} (walk : Walk MI s row stop n b) :
    responder.resolve.Server.record_in_reply_loop MI s row stop n = ok b := by
  induction walk with
  | @done n past =>
    unfold responder.resolve.Server.record_in_reply_loop
    have : ¬ n < stop := by scalar_tac
    simp only [this, ↓reduceIte]
  | @found n r lt read same =>
    unfold responder.resolve.Server.record_in_reply_loop
    have : n < stop := by scalar_tac
    simp only [this, ↓reduceIte, read, same, bind_ok]
  | @next n n1 r b lt read same step rest ih =>
    unfold responder.resolve.Server.record_in_reply_loop
    have : n < stop := by scalar_tac
    simp only [this, ↓reduceIte, read, same, bind_ok, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega), bind_ok, ih]

theorem to_walk {s : responder.Server M Z R B O S X} {row : responder.RecordRow} {stop n : Usize}
    {b : Bool} (h : responder.resolve.Server.record_in_reply_loop MI s row stop n = ok b) :
    Walk MI s row stop n b := by
  unfold responder.resolve.Server.record_in_reply_loop at h
  split at h
  · rename_i lt
    have lt' : n.val < stop.val := by scalar_tac
    obtain ⟨r, read, h⟩ := bind_inv h
    obtain ⟨same, hsame, h⟩ := bind_inv h
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      have step : n1.val = n.val + 1 := by have := add_val hn1; simpa using this
      exact .next lt' read hsame step (to_walk h)
    · simp only [↓reduceIte] at h
      rw [← DnsEffect.Lib.ok_inj h]; exact .found lt' read hsame
  · rename_i ge
    rw [← DnsEffect.Lib.ok_inj h]; exact .done (by scalar_tac)
termination_by Usize.max + 1 - n.val
decreasing_by have := add_val hn1; have := n1.hBounds; simp at this; scalar_tac

private theorem opt_ok (reply : responder.write.Reply) :
    (if reply.opt then ok 1#usize else ok 0#usize : Result Usize) =
      ok (if reply.opt then 1#usize else 0#usize) := by
  split <;> rfl

private theorem opt_val' (reply : responder.write.Reply) :
    (if reply.opt then 1#usize else 0#usize).val = optRow reply := by
  unfold optRow; split <;> rfl

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {row : responder.RecordRow} {b : Bool} (run : Run MI s reply row b) :
    responder.resolve.Server.record_in_reply MI s reply row = ok b := by
  cases run with
  | @mk start stop b start_ stop_ walk =>
  have ho := opt_val' reply
  have hs := stop.hBounds
  obtain ⟨a, ha, hav⟩ := add_fits reply.answers reply.authorities (by scalar_tac)
  unfold responder.resolve.Server.record_in_reply
  simp only [opt_ok, bind_ok, ha]
  obtain ⟨c, hc, hcv⟩ := add_fits start reply.glue (by scalar_tac)
  rw [add_eq_of_val (z := start) (by omega), bind_ok, hc, bind_ok,
    add_eq_of_val (z := stop) (by omega), bind_ok, of_walk walk]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {row : responder.RecordRow} {b : Bool}
    (h : responder.resolve.Server.record_in_reply MI s reply row = ok b) : Run MI s reply row b := by
  have ho := opt_val' reply
  unfold responder.resolve.Server.record_in_reply at h
  obtain ⟨opt, hopt, h⟩ := bind_inv h
  rw [opt_ok] at hopt
  obtain rfl := DnsEffect.Lib.ok_inj hopt
  obtain ⟨i, hi, h⟩ := bind_inv h
  obtain ⟨start, hstart, h⟩ := bind_inv h
  obtain ⟨i1, hi1, h⟩ := bind_inv h
  obtain ⟨stop, hstop, h⟩ := bind_inv h
  have := add_val hi; have := add_val hstart; have := add_val hi1; have := add_val hstop
  exact .mk (by omega) (by omega) (to_walk h)

end RecordInReply

/-- The effect lemma of `record_in_reply`. -/
theorem record_in_reply_effect (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (row : responder.RecordRow)
    (b : Bool) :
    responder.resolve.Server.record_in_reply MI s reply row = ok b ↔ RecordInReply.Run MI s reply row b :=
  ⟨RecordInReply.to_run, RecordInReply.of_run⟩

end DnsEffect.Responder.Resolve
