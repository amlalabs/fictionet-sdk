import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::Server::ack_lease`, the one place proofs read it

`ack_lease request row offer a`: the lease an acknowledgement of `a`
gives. Without authority for `a` (`authority`), or for a SELECTING request
that asks for no lease (`keeps_expiry`), the client's live lease of `a`
(`live_binding`) is kept to the second (`now_s`, `remaining`); otherwise,
or with no such lease, a new one (`new_lease`).

Form: branching (three outcomes). `AckLeaseRun` has one constructor per
outcome and `ack_lease_effect` is the iff. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J : Type}

/-- A run of `ack_lease`, one constructor per outcome. -/
inductive AckLeaseRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (row : Option Usize) (offer : Option server.Offer) (a : U32) :
    Option (Duration × Option U64) → Prop
  /-- The client's live lease of `a` is kept to the second. -/
  | kept {auth keep : Bool} {b : server.Binding} {t : U64} {d : Duration}
      (authority : server.receive.authority s.config a = ok auth)
      (keeps : server.acknowledge.keeps_expiry r = ok keep)
      (asks : (!auth || keep) = true)
      (live : server.acknowledge.Server.live_binding inst s row a = ok (some b))
      (now : server.receive.Server.now_s inst s = ok t)
      (left : server.receive.remaining t b.expires_s = ok d) :
      AckLeaseRun inst s r row offer a (some (d, b.expires_s))
  /-- The lease would be kept, but the client holds no live lease of `a`:
  a new lease. -/
  | unkept {auth keep : Bool} {res : Option (Duration × Option U64)}
      (authority : server.receive.authority s.config a = ok auth)
      (keeps : server.acknowledge.keeps_expiry r = ok keep)
      (asks : (!auth || keep) = true)
      (live : server.acknowledge.Server.live_binding inst s row a = ok none)
      (fresh : server.acknowledge.Server.new_lease inst s r offer auth = ok res) :
      AckLeaseRun inst s r row offer a res
  /-- With authority, for a request that may ask for a lease: a new lease. -/
  | fresh {auth keep : Bool} {res : Option (Duration × Option U64)}
      (authority : server.receive.authority s.config a = ok auth)
      (keeps : server.acknowledge.keeps_expiry r = ok keep)
      (asks : (!auth || keep) = false)
      (fresh : server.acknowledge.Server.new_lease inst s r offer auth = ok res) :
      AckLeaseRun inst s r row offer a res

/-- The effect lemma of `acknowledge::Server::ack_lease`. -/
theorem ack_lease_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (row : Option Usize) (offer : Option server.Offer) (a : U32)
    (res : Option (Duration × Option U64)) :
    server.acknowledge.Server.ack_lease inst s r row offer a = ok res ↔
      AckLeaseRun inst s r row offer a res := by
  unfold server.acknowledge.Server.ack_lease
  constructor
  · intro h
    obtain ⟨auth, ha, h⟩ := bind_ok_iff.1 h
    obtain ⟨keep, hk, h⟩ := bind_ok_iff.1 h
    cases auth <;> cases keep <;> simp only [Bool.not_true, Bool.not_false, Bool.false_or,
      Bool.true_or, Bool.or_false, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
      not_true_eq_false, not_false_eq_true, Bool.or_true] at h
    all_goals first
      | exact .fresh ha hk rfl h
      | obtain ⟨kv, hkv, h⟩ := bind_ok_iff.1 h
        cases kv with
        | none => exact .unkept ha hk rfl hkv h
        | some b =>
          obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
          obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
          cases ok_inj h
          exact .kept ha hk rfl hkv ht hd
  · intro hr
    cases hr with
    | @kept auth keep b t d ha hk hc hkv ht hd =>
      rw [ha, bind_ok, hk, bind_ok]
      cases auth <;> cases keep <;> simp only [Bool.not_true, Bool.not_false, Bool.false_or,
        Bool.true_or, Bool.or_false, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
        not_true_eq_false, not_false_eq_true, Bool.or_true] <;>
        first | simp only [hkv, bind_ok, ht, hd] | simp at hc
    | @unkept auth keep res ha hk hc hkv hn =>
      rw [ha, bind_ok, hk, bind_ok]
      cases auth <;> cases keep <;> simp only [Bool.not_true, Bool.not_false, Bool.false_or,
        Bool.true_or, Bool.or_false, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
        not_true_eq_false, not_false_eq_true, Bool.or_true] <;>
        simp only [hkv, bind_ok, hn]
    | @fresh auth keep res ha hk hc hn =>
      rw [ha, bind_ok, hk, bind_ok]
      cases auth <;> cases keep <;> simp only [Bool.not_true, Bool.not_false, Bool.false_or,
        Bool.true_or, Bool.or_false, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
        not_true_eq_false, not_false_eq_true, Bool.or_true] <;>
        first | exact hn | simp at hc

end DhcpServerAck
