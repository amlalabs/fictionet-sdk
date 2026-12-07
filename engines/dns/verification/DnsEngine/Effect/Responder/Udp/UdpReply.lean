import FictionetEngineDns
import Library

/-! # `responder::udp::udp_reply`, the one place proofs read it

`udp_reply` picks the endpoints of the reply to a UDP query from `remote` to
`local`: no reply when `remote` is a group address (`group`) or `local`'s
address is not one of the server's (`own`), otherwise back to `remote` from
`local`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Udp

/-- What `udp_reply` answers, one constructor per outcome. -/
inductive Reply (local_ remote : Endpoint) (addresses : Slice Address) :
    Option responder.udp.UdpReply → Prop
  /-- The query came from a group address: no reply. -/
  | group (isGroup : responder.udp.group remote = ok true) :
      Reply local_ remote addresses none
  /-- The query is not from a group address and the server holds `local`'s
  address: the reply goes from `local` to `remote`. -/
  | own {r : responder.udp.UdpReply}
      (notGroup : responder.udp.group remote = ok false)
      (owned : responder.udp.own local_ addresses = ok true)
      (loc : r.«local» = local_) (rem : r.remote = remote) :
      Reply local_ remote addresses (some r)
  /-- The query is not from a group address and the server does not hold
  `local`'s address: no reply. -/
  | notOwned (notGroup : responder.udp.group remote = ok false)
      (notOwned : responder.udp.own local_ addresses = ok false) :
      Reply local_ remote addresses none

/-- The effect lemma of `udp::udp_reply`. -/
theorem udp_reply_effect (local_ remote : Endpoint) (addresses : Slice Address)
    (o : Option responder.udp.UdpReply) :
    responder.udp.udp_reply local_ remote addresses = ok o ↔ Reply local_ remote addresses o := by
  constructor
  · intro e
    unfold responder.udp.udp_reply at e
    obtain ⟨g, hg, e⟩ := Library.bind_eq_ok.mp e
    cases g with
    | true =>
      simp only [↓reduceIte, ok.injEq] at e
      subst e
      exact .group hg
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨b, hb, e⟩ := Library.bind_eq_ok.mp e
      cases b with
      | true =>
        simp only [↓reduceIte, ok.injEq] at e
        subst e
        exact .own hg hb rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
        subst e
        exact .notOwned hg hb
  · intro w
    unfold responder.udp.udp_reply
    match w with
    | .group (isGroup := isGroup) =>
      rw [isGroup, bind_ok]
      rfl
    | .own (r := r) (notGroup := notGroup) (owned := owned) (loc := loc) (rem := rem) =>
      rw [notGroup, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [owned, bind_ok]
      simp only [↓reduceIte, ok.injEq, Option.some.injEq]
      cases r
      simp only [responder.udp.UdpReply.mk.injEq]
      exact ⟨loc.symm, rem.symm⟩
    | .notOwned (notGroup := notGroup) (notOwned := notOwned) =>
      rw [notGroup, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [notOwned, bind_ok]
      rfl

end DnsEffect.Responder.Udp
