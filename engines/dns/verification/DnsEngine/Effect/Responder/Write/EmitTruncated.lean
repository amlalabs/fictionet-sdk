import FictionetEngineDns

/-! # `Server::emit_truncated`, the one place proofs read it

`emit_truncated` answers a reply that does not fit: it moves the OPT row
(at `answers + authorities`) to row 0 with `put`, then emits the header and
question alone with TC set and that row as the only additional record
(`bare`). When `put` cannot place the row the reply is dropped.
`emit_truncated_effect` states each outcome as `Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

/-- The reply `emit_truncated` emits: no answer, authority, glue or extra
record, so only the OPT row (now row 0) as additional. -/
def bare (reply : responder.write.Reply) : responder.write.Reply :=
  { reply with answers := 0#usize, authorities := 0#usize, glue := 0#usize, extra := 0#usize }

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- A run of `emit_truncated` on `s`: the OPT row read at `at_` (the end of
the answer and authority sections) and put at row 0; dropped when `put`
cannot place it, else `emit` of `bare reply` with TC set and `records`
of it as the count. -/
inductive TruncatedRun (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (out : Slice Std.U8) :
    responder.Outcome → responder.Server M Z R B O S X → Slice Std.U8 → Prop
  | unplaced {at_ : Std.Usize} {opt : fictionet_proto_dns.dns_message.Record}
      {s1 : responder.Server M Z R B O S X}
      (optAt : at_.val = reply.answers.val + reply.authorities.val)
      (row : responder.write.Server.row mem s at_ = ok opt)
      (put : responder.write.Server.put mem s 0#usize opt = ok (false, s1)) :
      TruncatedRun s query reply out .Dropped s1 out
  | emitted {at_ count : Std.Usize} {opt : fictionet_proto_dns.dns_message.Record}
      {s1 s' : responder.Server M Z R B O S X} {res : responder.Outcome} {out' : Slice Std.U8}
      (optAt : at_.val = reply.answers.val + reply.authorities.val)
      (row : responder.write.Server.row mem s at_ = ok opt)
      (put : responder.write.Server.put mem s 0#usize opt = ok (true, s1))
      (records : responder.write.Reply.records (bare reply) = ok count)
      (emit : responder.write.Server.emit mem s1 query (bare reply) true count out =
        ok (res, s', out')) :
      TruncatedRun s query reply out res s' out'

theorem emit_truncated_to_run (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (out : Slice Std.U8) (res : responder.Outcome)
    (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : responder.write.Server.emit_truncated mem s query reply out = ok (res, s', out')) :
    TruncatedRun mem s query reply out res s' out' := by
  unfold responder.write.Server.emit_truncated at h
  obtain ⟨at_, hat, h⟩ := bind_eq_ok.mp h
  obtain ⟨opt, hrow, h⟩ := bind_eq_ok.mp h
  obtain ⟨⟨b, s1⟩, hput, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .unplaced ((add_iff _ _ _).mp hat) hrow hput
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨count, hcount, h⟩ := bind_eq_ok.mp h
    exact .emitted ((add_iff _ _ _).mp hat) hrow hput hcount h

theorem emit_truncated_of_run {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {reply : responder.write.Reply} {out : Slice Std.U8} {res : responder.Outcome}
    {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (run : TruncatedRun mem s query reply out res s' out') :
    responder.write.Server.emit_truncated mem s query reply out = ok (res, s', out') := by
  unfold responder.write.Server.emit_truncated
  cases run with
  | unplaced optAt row put =>
    rw [(add_iff _ _ _).mpr optAt, bind_ok, row, bind_ok, put, bind_ok]
    simp only [uncurry_apply_pair]
    simp
  | emitted optAt row put records emit =>
    rw [(add_iff _ _ _).mpr optAt, bind_ok, row, bind_ok, put, bind_ok]
    simp only [uncurry_apply_pair]
    unfold bare at records emit
    simp only [↓reduceIte, records, bind_ok, emit]

/-- The effect lemma of `Server::emit_truncated`. -/
theorem emit_truncated_effect (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (out : Slice Std.U8) (res : responder.Outcome)
    (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8) :
    responder.write.Server.emit_truncated mem s query reply out = ok (res, s', out') ↔
      TruncatedRun mem s query reply out res s' out' :=
  ⟨emit_truncated_to_run mem s query reply out res s' out', emit_truncated_of_run mem⟩

end DnsEffect.Responder.Write
