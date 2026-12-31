import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::may_acknowledge`, the one place proofs read it

`may_acknowledge pool key kind`: the form's test of a DHCPREQUEST (RFC
2131 sections 3.1, 3.2 and 4.3.2). SELECTING: `a` is available to the
client (`available`). INIT-REBOOT: `a` is on the pool
(`on_pool`), the client's row (`Server::row`) holds it, and it is
available. RENEWING or REBINDING: `a` is on the pool, `extendable`, and
available.

Form: branching (seven outcomes). `MayAckRun` has one constructor per
outcome and `may_acknowledge_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `may_acknowledge`, one constructor per outcome. -/
inductive MayAckRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) : server.receive.RequestKind → Bool → Prop
  /-- SELECTING checks availability before attempting the grant. -/
  | sel {q a : U32} {p : server.config.PoolRow} {v : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (available : server.receive.State.available inst s pool key a = ok v) :
      MayAckRun inst s config pool key (.Selecting q a) v
  /-- INIT-REBOOT, `a` off the pool: no. -/
  | reboot_off {a : U32} {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok false) :
      MayAckRun inst s config pool key (.Rebooting a) false
  /-- INIT-REBOOT, the client has no row: no. -/
  | reboot_no_row {a : U32} {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.State.binding_of inst s pool key = ok none) :
      MayAckRun inst s config pool key (.Rebooting a) false
  /-- INIT-REBOOT: whether the client's row holds `a` and `a` is available. -/
  | reboot_row {a : U32} {p : server.config.PoolRow} {j : Usize} {b : server.Binding} {v : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.State.binding_of inst s pool key = ok (some j))
      (read : server.receive.State.row inst s j = ok b)
      (available : server.receive.State.available inst s pool key a = ok v) :
      MayAckRun inst s config pool key (.Rebooting a) (decide (num b.address = a) && v)
  /-- RENEWING or REBINDING, `a` off the pool: no. -/
  | extend_off {a : U32} {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok false) :
      MayAckRun inst s config pool key (.Extending a) false
  /-- RENEWING or REBINDING, `a` not `extendable`: no. -/
  | extend_refused {a : U32} {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (extendable : server.acknowledge.State.extendable inst s config pool key a = ok false) :
      MayAckRun inst s config pool key (.Extending a) false
  /-- RENEWING or REBINDING, `a` `extendable`: whether it is available. -/
  | extend {a : U32} {p : server.config.PoolRow} {v : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (extendable : server.acknowledge.State.extendable inst s config pool key a = ok true)
      (available : server.receive.State.available inst s pool key a = ok v) :
      MayAckRun inst s config pool key (.Extending a) v

/-- The effect lemma of `acknowledge::State::may_acknowledge`. -/
theorem may_acknowledge_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (kind : server.receive.RequestKind)
    (res : Bool) :
    server.acknowledge.State.may_acknowledge inst s config pool key kind = ok res ↔
      MayAckRun inst s config pool key kind res := by
  unfold server.acknowledge.State.may_acknowledge
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
    cases kind with
    | Selecting q a => exact .sel hp h
    | Rebooting a =>
      simp only at h
      obtain ⟨on, hon, h⟩ := bind_ok_iff.1 h
      cases on
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .reboot_off hp hon
      simp only [↓reduceIte] at h
      obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
      cases row with
      | none => cases ok_inj h; exact .reboot_no_row hp hon hrow
      | some j =>
        simp only at h
        obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
        obtain ⟨v, hv, h⟩ := bind_ok_iff.1 h
        cases ok_inj h; exact .reboot_row hp hon hrow hb hv
    | Extending a =>
      simp only at h
      obtain ⟨on, hon, h⟩ := bind_ok_iff.1 h
      cases on
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .extend_off hp hon
      simp only [↓reduceIte] at h
      obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
      cases e
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .extend_refused hp hon he
      simp only [↓reduceIte] at h
      exact .extend hp hon he h
  · intro hr
    cases hr with
    | sel hp hv => simp only [hp, bind_ok, hv]
    | reboot_off hp hon => simp only [hp, bind_ok, hon, Bool.false_eq_true, ↓reduceIte]
    | reboot_no_row hp hon hrow => simp only [hp, bind_ok, hon, ↓reduceIte, hrow]
    | reboot_row hp hon hrow hb hv => simp only [hp, bind_ok, hon, ↓reduceIte, hrow, hb, hv]
    | extend_off hp hon => simp only [hp, bind_ok, hon, Bool.false_eq_true, ↓reduceIte]
    | extend_refused hp hon he =>
      simp only [hp, bind_ok, hon, ↓reduceIte, he, Bool.false_eq_true]
    | extend hp hon he hv => simp only [hp, bind_ok, hon, ↓reduceIte, he, hv]

end DhcpServerAck
