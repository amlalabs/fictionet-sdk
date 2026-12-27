import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::Server::may_acknowledge`, the one place proofs read it

`may_acknowledge pool key kind xid`: the form's test of a DHCPREQUEST (RFC
2131 sections 3.1, 3.2 and 4.3.2). SELECTING: `a` is available to the
client (`available`), in the pool's range (`in_range`) or the client's
live lease (`binding_of`, `live_binding`), and the server holds an offer
the request answers (`answered`). INIT-REBOOT: `a` is on the pool
(`on_pool`), the client's row (`Server::row`) holds it, and it is
available. RENEWING or REBINDING: `a` is on the pool, `extendable`, and
available.

Form: branching (nine outcomes). `MayAckRun` has one constructor per
outcome and `may_acknowledge_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J : Type}

/-- A run of `may_acknowledge`, one constructor per outcome. -/
inductive MayAckRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (xid : U32) : server.receive.RequestKind → Bool → Prop
  /-- SELECTING, `a` not available to the client: no. -/
  | sel_unavailable {q a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (available : server.receive.Server.available inst s pool key a = ok false) :
      MayAckRun inst s pool key xid (.Selecting q a) false
  /-- SELECTING, `a` neither in the pool's range nor the client's live
  lease: no. -/
  | sel_outside {q a : U32} {p : server.config.Pool} {row : Option Usize}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (available : server.receive.Server.available inst s pool key a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok row)
      (live : server.acknowledge.Server.live_binding inst s row a = ok none)
      (range : server.receive.in_range p a = ok false) :
      MayAckRun inst s pool key xid (.Selecting q a) false
  /-- SELECTING, `a` available, in range or the client's live lease:
  whether the server holds an offer the request answers. -/
  | sel {q a : U32} {p : server.config.Pool} {row : Option Usize}
      {lv : Option server.Binding} {inRange : Bool} {o : Option server.Offer}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (available : server.receive.Server.available inst s pool key a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok row)
      (live : server.acknowledge.Server.live_binding inst s row a = ok lv)
      (range : server.receive.in_range p a = ok inRange)
      (inside : inRange = true ∨ lv ≠ none)
      (answered : server.acknowledge.Server.answered inst s pool key (.Selecting q a) xid =
        ok o) :
      MayAckRun inst s pool key xid (.Selecting q a) o.isSome
  /-- INIT-REBOOT, `a` off the pool: no. -/
  | reboot_off {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok false) :
      MayAckRun inst s pool key xid (.Rebooting a) false
  /-- INIT-REBOOT, the client has no row: no. -/
  | reboot_no_row {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok none) :
      MayAckRun inst s pool key xid (.Rebooting a) false
  /-- INIT-REBOOT: whether the client's row holds `a` and `a` is available. -/
  | reboot_row {a : U32} {p : server.config.Pool} {j : Usize} {b : server.Binding} {v : Bool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok (some j))
      (read : server.receive.Server.row inst s j = ok b)
      (available : server.receive.Server.available inst s pool key a = ok v) :
      MayAckRun inst s pool key xid (.Rebooting a) (decide (b.address = a) && v)
  /-- RENEWING or REBINDING, `a` off the pool: no. -/
  | extend_off {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok false) :
      MayAckRun inst s pool key xid (.Extending a) false
  /-- RENEWING or REBINDING, `a` not `extendable`: no. -/
  | extend_refused {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (extendable : server.acknowledge.Server.extendable inst s pool key a = ok false) :
      MayAckRun inst s pool key xid (.Extending a) false
  /-- RENEWING or REBINDING, `a` `extendable`: whether it is available. -/
  | extend {a : U32} {p : server.config.Pool} {v : Bool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (extendable : server.acknowledge.Server.extendable inst s pool key a = ok true)
      (available : server.receive.Server.available inst s pool key a = ok v) :
      MayAckRun inst s pool key xid (.Extending a) v

/-- The effect lemma of `acknowledge::Server::may_acknowledge`. -/
theorem may_acknowledge_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (kind : server.receive.RequestKind) (xid : U32)
    (res : Bool) :
    server.acknowledge.Server.may_acknowledge inst s pool key kind xid = ok res ↔
      MayAckRun inst s pool key xid kind res := by
  unfold server.acknowledge.Server.may_acknowledge
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
    cases kind with
    | Selecting q a =>
      simp only at h
      obtain ⟨v, hv, h⟩ := bind_ok_iff.1 h
      cases v
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .sel_unavailable hp hv
      simp only [↓reduceIte] at h
      obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
      obtain ⟨lv, hlv, h⟩ := bind_ok_iff.1 h
      cases lv with
      | none =>
        simp only at h
        obtain ⟨rng, hr, h⟩ := bind_ok_iff.1 h
        cases rng
        · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
          cases ok_inj h; exact .sel_outside hp hv hrow hlv hr
        simp only [Bool.or_false, ↓reduceIte] at h
        obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
        cases o <;> (simp only at h; cases ok_inj h; exact .sel hp hv hrow hlv hr (Or.inl rfl) ho)
      | some b =>
        simp only at h
        obtain ⟨rng, hr, h⟩ := bind_ok_iff.1 h
        simp only [Bool.or_true, ↓reduceIte] at h
        obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
        cases o <;> (simp only at h; cases ok_inj h
                     exact .sel hp hv hrow hlv hr (Or.inr (by simp)) ho)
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
    | sel_unavailable hp hv => simp only [hp, bind_ok, hv, Bool.false_eq_true, ↓reduceIte]
    | sel_outside hp hv hrow hlv hr =>
      simp only [hp, bind_ok, hv, ↓reduceIte, hrow, hlv, hr, Bool.or_false, Bool.false_eq_true]
    | @sel q a p row lv rng o hp hv hrow hlv hr hin ho =>
      simp only [hp, bind_ok, hv, ↓reduceIte, hrow, hlv]
      cases lv with
      | none =>
        have hrng : rng = true := by simpa using hin
        subst hrng
        simp only [hr, bind_ok, Bool.or_false, ↓reduceIte, ho]
        cases o <;> rfl
      | some b =>
        simp only [hr, bind_ok, Bool.or_true, ↓reduceIte, ho]
        cases o <;> rfl
    | reboot_off hp hon => simp only [hp, bind_ok, hon, Bool.false_eq_true, ↓reduceIte]
    | reboot_no_row hp hon hrow => simp only [hp, bind_ok, hon, ↓reduceIte, hrow]
    | reboot_row hp hon hrow hb hv => simp only [hp, bind_ok, hon, ↓reduceIte, hrow, hb, hv]
    | extend_off hp hon => simp only [hp, bind_ok, hon, Bool.false_eq_true, ↓reduceIte]
    | extend_refused hp hon he =>
      simp only [hp, bind_ok, hon, ↓reduceIte, he, Bool.false_eq_true]
    | extend hp hon he hv => simp only [hp, bind_ok, hon, ↓reduceIte, he, hv]

end DhcpServerAck
