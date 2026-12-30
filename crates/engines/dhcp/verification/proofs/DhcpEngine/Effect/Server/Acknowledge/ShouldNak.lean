import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::Server::should_nak`, the one place proofs read it

`should_nak pool key kind`: whether the client's notion is wrong (RFC 2131
sections 3.2 and 4.3.2). SELECTING: yes. INIT-REBOOT: `a` off the pool
(`on_pool`), or the client's row (`binding_of`) says so (`notion_wrong`).
RENEWING or REBINDING, only with authority for the pool: `a` off the pool,
or the client's row (`Server::row`) holds another address.

Form: branching (eight outcomes). `ShouldNakRun` has one constructor per
outcome and `should_nak_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J : Type}

/-- A run of `should_nak`, one constructor per outcome. -/
inductive ShouldNakRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) : server.receive.RequestKind → Bool → Prop
  /-- SELECTING: yes. -/
  | selecting {q a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p) :
      ShouldNakRun inst s pool key (.Selecting q a) true
  /-- INIT-REBOOT, `a` off the pool: yes. -/
  | reboot_off {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok false) :
      ShouldNakRun inst s pool key (.Rebooting a) true
  /-- INIT-REBOOT, the client has no row: no. -/
  | reboot_no_row {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok none) :
      ShouldNakRun inst s pool key (.Rebooting a) false
  /-- INIT-REBOOT, the client's row `j`: what `notion_wrong` says. -/
  | reboot_row {a : U32} {p : server.config.Pool} {j : Usize} {w : Bool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok (some j))
      (notion : server.acknowledge.Server.notion_wrong inst s pool key j a = ok w) :
      ShouldNakRun inst s pool key (.Rebooting a) w
  /-- RENEWING or REBINDING without authority for the pool: no. -/
  | extend_defers {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (defers : p.authority = .Defers) :
      ShouldNakRun inst s pool key (.Extending a) false
  /-- RENEWING or REBINDING with authority, `a` off the pool: yes. -/
  | extend_off {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (extends_ : p.authority = .Extends)
      (onPool : server.config.on_pool p a = ok false) :
      ShouldNakRun inst s pool key (.Extending a) true
  /-- RENEWING or REBINDING with authority, the client has no row: no. -/
  | extend_no_row {a : U32} {p : server.config.Pool}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (extends_ : p.authority = .Extends)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok none) :
      ShouldNakRun inst s pool key (.Extending a) false
  /-- RENEWING or REBINDING with authority: whether the client's row holds
  another address. -/
  | extend_row {a : U32} {p : server.config.Pool} {j : Usize} {b : server.Binding}
      (pool_ : Slice.index_usize s.config.pools pool = ok p)
      (extends_ : p.authority = .Extends)
      (onPool : server.config.on_pool p a = ok true)
      (binding : server.receive.Server.binding_of inst s pool key = ok (some j))
      (read : server.receive.Server.row inst s j = ok b) :
      ShouldNakRun inst s pool key (.Extending a) (DhcpAddress.num b.address != a)

/-- The effect lemma of `acknowledge::Server::should_nak`. -/
theorem should_nak_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (kind : server.receive.RequestKind) (res : Bool) :
    server.acknowledge.Server.should_nak inst s pool key kind = ok res ↔
      ShouldNakRun inst s pool key kind res := by
  unfold server.acknowledge.Server.should_nak
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
    cases kind with
    | Selecting q a => cases ok_inj h; exact .selecting hp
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
      | some j => exact .reboot_row hp hon hrow h
    | Extending a =>
      simp only at h
      cases hauth : p.authority with
      | Defers =>
        rw [hauth] at h
        cases ok_inj h; exact .extend_defers hp hauth
      | Extends =>
        rw [hauth] at h
        simp only at h
        obtain ⟨on, hon, h⟩ := bind_ok_iff.1 h
        cases on
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases ok_inj h; exact .extend_off hp hauth hon
        simp only [↓reduceIte] at h
        obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
        cases row with
        | none => cases ok_inj h; exact .extend_no_row hp hauth hon hrow
        | some j =>
          simp only at h
          obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
          cases ok_inj h; exact .extend_row hp hauth hon hrow hb
  · intro hr
    cases hr with
    | selecting hp => simp only [hp, bind_ok]
    | reboot_off hp hon => simp only [hp, bind_ok, hon, Bool.false_eq_true, ↓reduceIte]
    | reboot_no_row hp hon hrow => simp only [hp, bind_ok, hon, ↓reduceIte, hrow]
    | reboot_row hp hon hrow hn => simp only [hp, bind_ok, hon, ↓reduceIte, hrow, hn]
    | extend_defers hp hd => simp only [hp, bind_ok, hd]
    | extend_off hp he hon => simp only [hp, bind_ok, he, hon, Bool.false_eq_true, ↓reduceIte]
    | extend_no_row hp he hon hrow => simp only [hp, bind_ok, he, hon, ↓reduceIte, hrow]
    | extend_row hp he hon hrow hb => simp only [hp, bind_ok, he, hon, ↓reduceIte, hrow, hb]

end DhcpServerAck
