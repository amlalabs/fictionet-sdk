import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Receive.LeaseOf

/-! # `acknowledge::State::new_lease`, the one place proofs read it

`new_lease request offer auth`: a lease from the server's second
(`now_s`, `deadline_s`): the offer's lease when a SELECTING request
answers one; else, with authority, the policy's lease
(`policy_duration`); else none.

Form: branching (three outcomes). `NewLeaseRun` has one constructor per
outcome and `new_lease_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerView

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `new_lease`, one constructor per outcome. -/
inductive NewLeaseRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) :
    Option server.Offer → Bool → Option (Duration × Option U64) → Prop
  /-- An offer answered: its lease, from now. -/
  | offered {o : server.Offer} {auth : Bool} {t : U64} {e : Option U64}
      (now : server.receive.State.now_s inst s = ok t)
      (deadline : server.receive.deadline_s t (leaseOf o.lease_s) = ok e) :
      NewLeaseRun inst s config r (some o) auth (some (leaseOf o.lease_s, e))
  /-- No offer, no authority: none. -/
  | refused : NewLeaseRun inst s config r none false none
  /-- No offer, with authority: the policy's lease, from now. -/
  | policy {d : Duration} {t : U64} {e : Option U64}
      (policy : server.receive.policy_duration config r.lease = ok d)
      (now : server.receive.State.now_s inst s = ok t)
      (deadline : server.receive.deadline_s t d = ok e) :
      NewLeaseRun inst s config r none true (some (d, e))

/-- The effect lemma of `acknowledge::State::new_lease`. -/
theorem new_lease_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (offer : Option server.Offer) (auth : Bool)
    (res : Option (Duration × Option U64)) :
    server.acknowledge.State.new_lease inst s config r offer auth = ok res ↔
      NewLeaseRun inst s config r offer auth res := by
  unfold server.acknowledge.State.new_lease
  constructor
  · intro h
    cases offer with
    | some o =>
      simp only [lease_of_eq, bind_ok] at h
      obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
      obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .offered ht he
    | none =>
      cases auth with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .refused
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
        obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
        obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
        cases ok_inj h
        exact .policy hd ht he
  · intro hr
    cases hr with
    | offered ht he => simp only [lease_of_eq, ht, bind_ok, he]
    | refused => simp only [Bool.false_eq_true, ↓reduceIte]
    | policy hd ht he => simp only [↓reduceIte, hd, bind_ok, ht, he]

end DhcpServerAck
