import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::ack_lease`, the one place proofs read it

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

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `ack_lease`, one constructor per outcome. -/
inductive AckLeaseRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (row : Option Usize) (offer : Option server.Offer) (a : U32) :
    Option (Duration × Option U64) → Prop
  /-- The client's live lease of `a` is kept to the second. -/
  | kept {auth keep : Bool} {b : server.Binding} {t : U64} {d : Duration}
      (authority : server.receive.authority config a = ok auth)
      (keeps : server.acknowledge.keeps_expiry r = ok keep)
      (asks : (!auth || keep) = true)
      (live : server.acknowledge.State.live_binding inst s row a = ok (some b))
      (now : server.receive.State.now_s inst s = ok t)
      (left : server.receive.remaining t b.expires_s = ok d) :
      AckLeaseRun inst s config r row offer a (some (d, b.expires_s))
  /-- The lease would be kept, but the client holds no live lease of `a`:
  a new lease. -/
  | unkept {auth keep : Bool} {res : Option (Duration × Option U64)}
      (authority : server.receive.authority config a = ok auth)
      (keeps : server.acknowledge.keeps_expiry r = ok keep)
      (asks : (!auth || keep) = true)
      (live : server.acknowledge.State.live_binding inst s row a = ok none)
      (fresh : server.acknowledge.State.new_lease inst s config r offer auth = ok res) :
      AckLeaseRun inst s config r row offer a res
  /-- With authority, for a request that may ask for a lease: a new lease. -/
  | fresh {auth keep : Bool} {res : Option (Duration × Option U64)}
      (authority : server.receive.authority config a = ok auth)
      (keeps : server.acknowledge.keeps_expiry r = ok keep)
      (asks : (!auth || keep) = false)
      (fresh : server.acknowledge.State.new_lease inst s config r offer auth = ok res) :
      AckLeaseRun inst s config r row offer a res

/-- The effect lemma of `acknowledge::State::ack_lease`. -/
theorem ack_lease_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (row : Option Usize) (offer : Option server.Offer) (a : U32)
    (res : Option (Duration × Option U64)) :
    server.acknowledge.State.ack_lease inst s config r row offer a = ok res ↔
      AckLeaseRun inst s config r row offer a res := by
  unfold server.acknowledge.State.ack_lease
  constructor
  · intro h
    obtain ⟨auth, ha, h⟩ := bind_ok_iff.1 h
    obtain ⟨keep, hk, h⟩ := bind_ok_iff.1 h
    obtain ⟨kv, hkv, h⟩ := bind_ok_iff.1 h
    cases auth <;> cases keep <;> simp only [Bool.not_true, Bool.not_false, Bool.false_or,
      Bool.true_or, Bool.or_false, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
      not_true_eq_false, not_false_eq_true, Bool.or_true] at hkv
    all_goals first
      | cases ok_inj hkv
        exact .fresh ha hk rfl h
      | cases kv with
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
        first | exact absurd hc (by decide) | simp only [hkv, bind_ok, ht, hd]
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
        not_true_eq_false, not_false_eq_true, Bool.or_true, bind_ok] <;>
        first | exact hn | simp at hc

end DhcpServerAck
