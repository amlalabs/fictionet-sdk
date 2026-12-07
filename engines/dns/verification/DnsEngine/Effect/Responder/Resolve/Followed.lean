import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::followed`, the one place proofs read it

Whether a CNAME in the answer is owned by the name at `at` in the stage: the
name was followed before (a CNAME loop, RFC 1034 3.6.2). It walks the
answer's rows and stops at the first CNAME whose owner is the name. The
translation hands the loop the server's fields one by one; `Walk` reads the
server whole. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace Followed

/-- The walk over the answer's rows from `n`, the stage read as `st`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ : Usize) (st : Slice U8) : Usize → Bool → Prop
  | done {n : Usize} (past : reply.answers.val ≤ n.val) : Walk MI s reply at_ st n false
  | other {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record} {b : Bool}
      (lt : n.val < reply.answers.val) (read : responder.write.Server.row MI s n = ok r)
      (notCname : r.kind ≠ responder.store.CNAME)
      (step : n1.val = n.val + 1) (rest : Walk MI s reply at_ st n1 b) :
      Walk MI s reply at_ st n b
  | elsewhere {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record} {b : Bool}
      (lt : n.val < reply.answers.val) (read : responder.write.Server.row MI s n = ok r)
      (isCname : r.kind = responder.store.CNAME)
      (owner : zones.same_name st r.name.wire.start st at_ = ok false)
      (step : n1.val = n.val + 1) (rest : Walk MI s reply at_ st n1 b) :
      Walk MI s reply at_ st n b
  | found {n : Usize} {r : fictionet_proto_dns.dns_message.Record}
      (lt : n.val < reply.answers.val) (read : responder.write.Server.row MI s n = ok r)
      (isCname : r.kind = responder.store.CNAME)
      (owner : zones.same_name st r.name.wire.start st at_ = ok true) :
      Walk MI s reply at_ st n true

/-- What a run of `followed` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ : Usize) : Bool → Prop
  | mk {st : Slice U8} {b : Bool}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (walk : Walk MI s reply at_ st 0#usize b) : Run MI s reply at_ b

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {at_ : Usize} {st : Slice U8} {n : Usize} {b : Bool} (walk : Walk MI s reply at_ st n b) :
    responder.resolve.Server.followed_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch reply at_ st n = ok b := by
  induction walk with
  | @done n past =>
    unfold responder.resolve.Server.followed_loop
    have : ¬ n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
  | @other n n1 r b lt read notCname step rest ih =>
    unfold responder.resolve.Server.followed_loop
    have : n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [read, bind_ok]
    simp only [eq_false notCname, ↓reduceIte]
    rw [add_eq_of_val (by simp; omega), bind_ok]
    exact ih
  | @elsewhere n n1 r b lt read isCname owner step rest ih =>
    unfold responder.resolve.Server.followed_loop
    have : n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [read, bind_ok]
    simp only [eq_true isCname, ↓reduceIte, owner, bind_ok, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega), bind_ok]
    exact ih
  | @found n r lt read isCname owner =>
    unfold responder.resolve.Server.followed_loop
    have : n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [read, bind_ok]
    simp only [eq_true isCname, ↓reduceIte, owner, bind_ok]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {at_ : Usize} {st : Slice U8} {n : Usize} {b : Bool}
    (h : responder.resolve.Server.followed_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch reply at_ st n = ok b) :
    Walk MI s reply at_ st n b := by
  unfold responder.resolve.Server.followed_loop at h
  split at h
  · rename_i lt
    have lt' : n.val < reply.answers.val := by scalar_tac
    obtain ⟨r, hread, h⟩ := bind_inv h
    have read : responder.write.Server.row MI s n = ok r := hread
    by_cases isCname : r.kind = responder.store.CNAME
    · simp only [eq_true isCname, ↓reduceIte] at h
      obtain ⟨bo, owner, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨n1, hn1, h⟩ := bind_inv h
        have step : n1.val = n.val + 1 := by have := add_val hn1; simpa using this
        exact .elsewhere lt' read isCname owner step (to_walk h)
      · simp only [↓reduceIte] at h
        rw [← DnsEffect.Lib.ok_inj h]; exact .found lt' read isCname owner
    · simp only [eq_false isCname, ↓reduceIte] at h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      have step : n1.val = n.val + 1 := by have := add_val hn1; simpa using this
      exact .other lt' read isCname step (to_walk h)
  · rename_i ge
    rw [← DnsEffect.Lib.ok_inj h]; exact .done (by scalar_tac)
termination_by Usize.max + 1 - n.val
decreasing_by all_goals (have := add_val hn1; have := n1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {at_ : Usize}
    {b : Bool} (run : Run MI s reply at_ b) :
    responder.resolve.Server.followed MI s reply at_ = ok b := by
  cases run with
  | mk view walk =>
    unfold responder.resolve.Server.followed
    rw [view, bind_ok]
    exact of_walk walk

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {at_ : Usize}
    {b : Bool} (h : responder.resolve.Server.followed MI s reply at_ = ok b) : Run MI s reply at_ b := by
  unfold responder.resolve.Server.followed at h
  obtain ⟨st, view, h⟩ := bind_inv h
  exact .mk view (to_walk h)

end Followed

/-- The effect lemma of `followed`. -/
theorem followed_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ : Usize) (b : Bool) :
    responder.resolve.Server.followed MI s reply at_ = ok b ↔ Followed.Run MI s reply at_ b :=
  ⟨Followed.to_run, Followed.of_run⟩

end DnsEffect.Responder.Resolve
