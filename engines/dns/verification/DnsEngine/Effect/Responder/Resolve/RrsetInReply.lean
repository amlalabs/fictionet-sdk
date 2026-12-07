import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::rrset_in_reply`, the one place proofs read it

Whether the answer holds a record of zone row `row`'s RRset (RFC 2181 5.5:
then all of it is there): it walks the answer's rows and stops at the first
of the same TYPE and CLASS whose owner is `row`'s (`zones::same_name` of the
stage and the zone octets). The translation hands the loop the server's
fields one by one; `Walk` reads the server whole. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace RrsetInReply

/-- The walk over the answer's rows from `n`, the stage read as `st`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (row : responder.RecordRow) (st : Slice U8) : Usize → Bool → Prop
  | done {n : Usize} (past : reply.answers.val ≤ n.val) : Walk MI s reply row st n false
  | otherType {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record} {b : Bool}
      (lt : n.val < reply.answers.val) (read : responder.write.Server.row MI s n = ok r)
      (differs : ¬ (r.kind = row.kind ∧ r.class = row.class))
      (step : n1.val = n.val + 1) (rest : Walk MI s reply row st n1 b) :
      Walk MI s reply row st n b
  | otherOwner {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record} {o : Slice U8} {b : Bool}
      (lt : n.val < reply.answers.val) (read : responder.write.Server.row MI s n = ok r)
      (kind : r.kind = row.kind) (class_ : r.class = row.class)
      (octets : responder.store.Server.octets MI s = ok o)
      (owner : zones.same_name st r.name.wire.start o row.owner = ok false)
      (step : n1.val = n.val + 1) (rest : Walk MI s reply row st n1 b) :
      Walk MI s reply row st n b
  | found {n : Usize} {r : fictionet_proto_dns.dns_message.Record} {o : Slice U8}
      (lt : n.val < reply.answers.val) (read : responder.write.Server.row MI s n = ok r)
      (kind : r.kind = row.kind) (class_ : r.class = row.class)
      (octets : responder.store.Server.octets MI s = ok o)
      (owner : zones.same_name st r.name.wire.start o row.owner = ok true) :
      Walk MI s reply row st n true

/-- What a run of `rrset_in_reply` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (row : responder.RecordRow) : Bool → Prop
  | mk {st : Slice U8} {b : Bool}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (walk : Walk MI s reply row st 0#usize b) : Run MI s reply row b

variable {MI : responder.Memory M Z R B O S X}

private theorem same_type_false {a b c d : Std.U16} (h : ¬ (a = b ∧ c = d)) :
    (decide (a = b) && decide (c = d)) = false := by
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp_all

private theorem same_type_true {a b c d : Std.U16} (h1 : a = b) (h2 : c = d) :
    (decide (a = b) && decide (c = d)) = true := by
  simp [h1, h2]

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {row : responder.RecordRow} {st : Slice U8} {n : Usize} {b : Bool}
    (walk : Walk MI s reply row st n b) :
    responder.resolve.Server.rrset_in_reply_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch reply row st n = ok b := by
  induction walk with
  | @done n past =>
    unfold responder.resolve.Server.rrset_in_reply_loop
    have : ¬ n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
  | @otherType n n1 r b lt read differs step rest ih =>
    unfold responder.resolve.Server.rrset_in_reply_loop
    have : n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [read, bind_ok]
    simp only [same_type_false differs, Bool.false_eq_true, ↓reduceIte]
    rw [add_eq_of_val (by simp; omega), bind_ok]
    exact ih
  | @otherOwner n n1 r o b lt read kind class_ octets owner step rest ih =>
    unfold responder.resolve.Server.rrset_in_reply_loop
    have : n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [read, bind_ok]
    simp only [same_type_true kind class_, ↓reduceIte]
    rw [octets, bind_ok, owner, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_eq_of_val (by simp; omega), bind_ok]
    exact ih
  | @found n r o lt read kind class_ octets owner =>
    unfold responder.resolve.Server.rrset_in_reply_loop
    have : n < reply.answers := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [read, bind_ok]
    simp only [same_type_true kind class_, ↓reduceIte]
    rw [octets, bind_ok, owner, bind_ok]
    simp only [↓reduceIte]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {row : responder.RecordRow} {st : Slice U8} {n : Usize} {b : Bool}
    (h : responder.resolve.Server.rrset_in_reply_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch reply row st n = ok b) :
    Walk MI s reply row st n b := by
  unfold responder.resolve.Server.rrset_in_reply_loop at h
  split at h
  · rename_i lt
    have lt' : n.val < reply.answers.val := by scalar_tac
    obtain ⟨r, hread, h⟩ := bind_inv h
    have read : responder.write.Server.row MI s n = ok r := hread
    by_cases same : r.kind = row.kind ∧ r.class = row.class
    · simp only [same_type_true same.1 same.2, ↓reduceIte] at h
      obtain ⟨o, hoct, h⟩ := bind_inv h
      have octets : responder.store.Server.octets MI s = ok o := hoct
      obtain ⟨bo, owner, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨n1, hn1, h⟩ := bind_inv h
        have step : n1.val = n.val + 1 := by have := add_val hn1; simpa using this
        exact .otherOwner lt' read same.1 same.2 octets owner step (to_walk h)
      · simp only [↓reduceIte] at h
        rw [← DnsEffect.Lib.ok_inj h]; exact .found lt' read same.1 same.2 octets owner
    · simp only [same_type_false same, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      have step : n1.val = n.val + 1 := by have := add_val hn1; simpa using this
      exact .otherType lt' read same step (to_walk h)
  · rename_i ge
    rw [← DnsEffect.Lib.ok_inj h]; exact .done (by scalar_tac)
termination_by Usize.max + 1 - n.val
decreasing_by all_goals (have := add_val hn1; have := n1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {row : responder.RecordRow} {b : Bool} (run : Run MI s reply row b) :
    responder.resolve.Server.rrset_in_reply MI s reply row = ok b := by
  cases run with
  | mk view walk =>
    unfold responder.resolve.Server.rrset_in_reply
    rw [view, bind_ok]
    exact of_walk walk

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {row : responder.RecordRow} {b : Bool}
    (h : responder.resolve.Server.rrset_in_reply MI s reply row = ok b) : Run MI s reply row b := by
  unfold responder.resolve.Server.rrset_in_reply at h
  obtain ⟨st, view, h⟩ := bind_inv h
  exact .mk view (to_walk h)

end RrsetInReply

/-- The effect lemma of `rrset_in_reply`. -/
theorem rrset_in_reply_effect (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (row : responder.RecordRow)
    (b : Bool) :
    responder.resolve.Server.rrset_in_reply MI s reply row = ok b ↔ RrsetInReply.Run MI s reply row b :=
  ⟨RrsetInReply.to_run, RrsetInReply.of_run⟩

end DnsEffect.Responder.Resolve
