import FictionetEngineDns

/-! # `responder::udp::udp_reply`, the one place proofs read it

`udp_reply` picks the endpoints of the reply to a UDP query from `remote` to
`local`: back to `remote`, from `local` when the server holds its address
(`own`), else from `local`'s port on the first address of its family
(`same_family`), else no reply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Udp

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

/-- What `udp_reply` answers, one constructor per outcome. -/
inductive Reply (local_ remote : Endpoint) (addresses : Slice Address) :
    Option responder.udp.UdpReply → Prop
  /-- The server holds `local`'s address: the reply goes from `local`. -/
  | own {r : responder.udp.UdpReply} (owned : responder.udp.own local_ addresses = ok true)
      (loc : r.«local» = local_) (rem : r.remote = remote) : Reply local_ remote addresses (some r)
  /-- It does not, but holds an address of `local`'s family: the reply goes
  from that address, at `local`'s port. -/
  | family {own : Address} {r : responder.udp.UdpReply}
      (notOwned : responder.udp.own local_ addresses = ok false)
      (found : responder.udp.same_family local_ addresses = ok (some own))
      (loc : r.«local» = { local_ with addr := own.addr, wide := own.wide })
      (rem : r.remote = remote) : Reply local_ remote addresses (some r)
  /-- It holds neither: no reply. -/
  | none (notOwned : responder.udp.own local_ addresses = ok false)
      (found : responder.udp.same_family local_ addresses = ok none) :
      Reply local_ remote addresses none

/-- The effect lemma of `udp::udp_reply`. -/
theorem udp_reply_effect (local_ remote : Endpoint) (addresses : Slice Address)
    (o : Option responder.udp.UdpReply) :
    responder.udp.udp_reply local_ remote addresses = ok o ↔ Reply local_ remote addresses o := by
  constructor
  · intro e
    unfold responder.udp.udp_reply at e
    obtain ⟨b, hb, e⟩ := bind_eq_ok.mp e
    cases b with
    | true =>
      simp only [↓reduceIte, ok.injEq] at e
      subst e
      exact .own hb rfl rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨f, hf, e⟩ := bind_eq_ok.mp e
      cases f with
      | none =>
        simp only [ok.injEq] at e
        subst e
        exact .none hb hf
      | some own =>
        simp only [ok.injEq] at e
        subst e
        exact .family hb hf rfl rfl
  · intro w
    unfold responder.udp.udp_reply
    cases w with
    | @own r owned loc rem =>
      rw [owned, bind_ok]
      simp only [↓reduceIte, ok.injEq]
      cases r; simp_all
    | @family own r notOwned found loc rem =>
      rw [notOwned, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [found, bind_ok]
      simp only [ok.injEq]
      cases r; simp_all
    | none notOwned found =>
      rw [notOwned, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [found, bind_ok]

end DnsEffect.Responder.Udp

namespace DnsEffect.Responder.Udp

/-- `udp_reply` answers once `own` and `same_family` do. -/
theorem udp_reply_answers (local_ remote : Endpoint) (addresses : Slice Address) {b : Bool}
    {o : Option Address} (owned : responder.udp.own local_ addresses = ok b)
    (found : responder.udp.same_family local_ addresses = ok o) :
    ∃ r, responder.udp.udp_reply local_ remote addresses = ok r := by
  unfold responder.udp.udp_reply
  rw [owned, bind_ok]
  cases b with
  | true => exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [found, bind_ok]
    cases o <;> exact ⟨_, rfl⟩

end DnsEffect.Responder.Udp
