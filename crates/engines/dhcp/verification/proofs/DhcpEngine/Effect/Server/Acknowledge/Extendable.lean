import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::extendable`, the one place proofs read it

`extendable pool key a`: the server may lease `a` of pool `pool` on its
own authority (`authority`, `in_range`), or the client's row
(`binding_of`, `Server::row`) is a lease of `a` active at the server's
second (`now_s`, `active`).

Form: branching (three outcomes). `ExtendableRun` has one constructor per
outcome and `extendable_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `extendable`, one constructor per outcome. -/
inductive ExtendableRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (a : U32) : Bool → Prop
  /-- On the server's own authority, in the pool's range: yes. -/
  | authorized {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (authority : server.receive.authority config a = ok true)
      (range : server.receive.in_range p a = ok true) :
      ExtendableRun inst s config pool key a true
  /-- Not on its own authority, and the client has no row: no. -/
  | no_row {p : server.config.PoolRow} {auth inRange : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (authority : server.receive.authority config a = ok auth)
      (range : server.receive.in_range p a = ok inRange)
      (notOwn : (auth && inRange) = false)
      (binding : server.receive.State.binding_of inst s pool key = ok none) :
      ExtendableRun inst s config pool key a false
  /-- Not on its own authority: whether the client's row is an active lease
  of `a`. -/
  | row {p : server.config.PoolRow} {auth inRange : Bool} {j : Usize} {b : server.Binding}
      {t : U64} {act : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (authority : server.receive.authority config a = ok auth)
      (range : server.receive.in_range p a = ok inRange)
      (notOwn : (auth && inRange) = false)
      (binding : server.receive.State.binding_of inst s pool key = ok (some j))
      (read : server.receive.State.row inst s j = ok b)
      (now : server.receive.State.now_s inst s = ok t)
      (active : server.table.active b t = ok act) :
      ExtendableRun inst s config pool key a (act && decide (num b.address = a))

/-- The effect lemma of `acknowledge::State::extendable`. -/
theorem extendable_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (a : U32) (res : Bool) :
    server.acknowledge.State.extendable inst s config pool key a = ok res ↔
      ExtendableRun inst s config pool key a res := by
  unfold server.acknowledge.State.extendable
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
    obtain ⟨auth, ha, h⟩ := bind_ok_iff.1 h
    obtain ⟨rng, hr, h⟩ := bind_ok_iff.1 h
    cases hc : (auth && rng)
    · rw [hc] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
      cases o with
      | none => cases ok_inj h; exact .no_row hp ha hr hc ho
      | some j =>
        simp only at h
        obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
        obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
        obtain ⟨act, hact, h⟩ := bind_ok_iff.1 h
        cases ok_inj h
        exact .row hp ha hr hc ho hb ht hact
    · rw [hc] at h
      simp only [↓reduceIte] at h
      cases ok_inj h
      cases auth <;> cases rng <;> simp at hc
      exact .authorized hp ha hr
  · intro hr
    cases hr with
    | authorized hp ha hr => simp only [hp, bind_ok, ha, hr, Bool.and_self, ↓reduceIte]
    | no_row hp ha hr hc ho => simp only [hp, bind_ok, ha, hr, hc, Bool.false_eq_true,
        ↓reduceIte, ho]
    | row hp ha hr hc ho hb ht hact => simp only [hp, bind_ok, ha, hr, hc, Bool.false_eq_true,
        ↓reduceIte, ho, hb, ht, hact]

end DhcpServerAck
