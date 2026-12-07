import FictionetEngineDns
import DnsEngine.Effect.Responder.Write.Rcodes

/-! # `responder::write::Reply::empty`, the one place proofs read it

`empty opt` is the reply header with nothing in it: RCODE NOERROR, no flag,
no question echoed, no record, OPT as asked. `EmptyAt opt r` names each part of
the reply it answers. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- The reply `Reply::empty opt` answers, part by part. -/
structure EmptyAt (opt : Bool) (r : responder.write.Reply) : Prop where
  rcode : r.rcode = responder.write.NOERROR
  aa : r.aa = false
  echo : r.echo = false
  qname_len : r.qname_len = 0#usize
  qtype : r.qtype = 0#u16
  qclass : r.qclass = 0#u16
  answers : r.answers = 0#usize
  authorities : r.authorities = 0#usize
  opt : r.opt = opt
  glue : r.glue = 0#usize
  extra : r.extra = 0#usize
  blocked : r.blocked = false
  staged : r.staged = 0#usize
  any : r.any = responder.write.AnyAnswer.All

/-- The effect lemma of `Reply::empty`: it answers the one reply `EmptyAt` names. -/
theorem empty_effect (opt : Bool) (r : responder.write.Reply) :
    responder.write.Reply.empty opt = ok r ↔ EmptyAt opt r := by
  unfold responder.write.Reply.empty
  constructor
  · intro h
    rw [ok.injEq] at h
    subst h
    exact { rcode := rfl, aa := rfl, echo := rfl, qname_len := rfl, qtype := rfl, qclass := rfl,
            answers := rfl, authorities := rfl, opt := rfl, glue := rfl, extra := rfl,
            blocked := rfl, staged := rfl, any := rfl }
  · intro h
    cases r
    cases h
    simp_all

@[step] theorem empty_spec (opt : Bool) :
    responder.write.Reply.empty opt ⦃ r => EmptyAt opt r ⦄ := by
  unfold responder.write.Reply.empty
  simp only [WP.spec_ok]
  exact (empty_effect opt _).mp rfl

/-- `Reply::empty` always answers. -/
theorem empty_ok (opt : Bool) : ∃ r, responder.write.Reply.empty opt = ok r := by
  have h := empty_spec opt
  revert h
  generalize responder.write.Reply.empty opt = m
  cases m <;> simp_all

/-- The reply `Reply::empty` answers is `r` with the fields `EmptyAt` names
set: any reply with those fields is it. -/
theorem EmptyAt.eq {opt : Bool} {r r' : responder.write.Reply} (h : EmptyAt opt r)
    (h' : EmptyAt opt r') : r = r' := by
  cases r; cases r'; cases h; cases h'; simp_all

end DnsEffect.Responder.Write
