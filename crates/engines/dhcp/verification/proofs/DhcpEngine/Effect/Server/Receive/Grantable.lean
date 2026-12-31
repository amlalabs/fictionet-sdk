import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::State::grantable`, the one place proofs read it

`grantable pool key row a`: `a` is on pool `pool`'s subnet (`on_pool`), in
its range (`in_range`) or the client's lease of row `row` active at the
server's second (`Server::row`, `now_s`, `active`), and the server may
give it (`Server::may_give`).

Form: branching (five outcomes). `GrantableRun` has one constructor per
outcome and `grantable_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `grantable`, one constructor per outcome. -/
inductive GrantableRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (a : U32) : Option Usize → Bool → Prop
  /-- `a` off the pool's subnet: no. -/
  | off_pool {row : Option Usize} {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok false) :
      GrantableRun inst s config pool key a row false
  /-- No row, `a` outside the range: no. -/
  | new_out {p : server.config.PoolRow}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (range : server.receive.in_range p a = ok false) :
      GrantableRun inst s config pool key a none false
  /-- No row, `a` in the range: whether the server may give it. -/
  | new_in {p : server.config.PoolRow} {v : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (range : server.receive.in_range p a = ok true)
      (may : server.receive.State.may_give inst s pool key a = ok v) :
      GrantableRun inst s config pool key a none v
  /-- Row `j`, `a` neither in the range nor its active lease: no. -/
  | row_out {j : Usize} {p : server.config.PoolRow} {b : server.Binding} {t : U64}
      {act inRange : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (read : server.receive.State.row inst s j = ok b)
      (now : server.receive.State.now_s inst s = ok t)
      (active : server.table.active b t = ok act)
      (range : server.receive.in_range p a = ok inRange)
      (out : (inRange || (act && decide (num b.address = a))) = false) :
      GrantableRun inst s config pool key a (some j) false
  /-- Row `j`, `a` in the range or its active lease: whether the server may
  give it. -/
  | row_in {j : Usize} {p : server.config.PoolRow} {b : server.Binding} {t : U64}
      {act inRange v : Bool}
      (pool_ : Slice.index_usize config.pools pool = ok p)
      (onPool : server.config.on_pool p a = ok true)
      (read : server.receive.State.row inst s j = ok b)
      (now : server.receive.State.now_s inst s = ok t)
      (active : server.table.active b t = ok act)
      (range : server.receive.in_range p a = ok inRange)
      (in_ : (inRange || (act && decide (num b.address = a))) = true)
      (may : server.receive.State.may_give inst s pool key a = ok v) :
      GrantableRun inst s config pool key a (some j) v

/-- The effect lemma of `receive::State::grantable`. -/
theorem grantable_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (row : Option Usize) (a : U32) (res : Bool) :
    server.receive.State.grantable inst s config pool key row a = ok res ↔
      GrantableRun inst s config pool key a row res := by
  unfold server.receive.State.grantable
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
    obtain ⟨on, hon, h⟩ := bind_ok_iff.1 h
    cases on
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .off_pool hp hon
    simp only [↓reduceIte] at h
    cases row with
    | none =>
      simp only [bind_ok] at h
      obtain ⟨rng, hr, h⟩ := bind_ok_iff.1 h
      cases rng
      · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .new_out hp hon hr
      · simp only [Bool.or_false, ↓reduceIte] at h
        exact .new_in hp hon hr h
    | some j =>
      obtain ⟨held, hh, h⟩ := bind_ok_iff.1 h
      obtain ⟨b, hb, hh⟩ := bind_ok_iff.1 hh
      obtain ⟨t, ht, hh⟩ := bind_ok_iff.1 hh
      obtain ⟨act, hact, hh⟩ := bind_ok_iff.1 hh
      cases ok_inj hh
      obtain ⟨rng, hr, h⟩ := bind_ok_iff.1 h
      cases hc : (rng || (act && decide (num b.address = a)))
      · rw [hc] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .row_out hp hon hb ht hact hr hc
      · rw [hc] at h
        simp only [↓reduceIte] at h
        exact .row_in hp hon hb ht hact hr hc h
  · intro hr
    cases hr with
    | off_pool hp hon => simp only [hp, bind_ok, hon, Bool.false_eq_true, ↓reduceIte]
    | new_out hp hon hr =>
      simp only [hp, bind_ok, hon, ↓reduceIte, hr, Bool.or_false, Bool.false_eq_true]
    | new_in hp hon hr hm => simp only [hp, bind_ok, hon, ↓reduceIte, hr, Bool.or_false, hm]
    | row_out hp hon hb ht hact hr hc =>
      simp only [hp, bind_ok, hon, ↓reduceIte, hb, ht, hact, hr, hc, Bool.false_eq_true]
    | row_in hp hon hb ht hact hr hc hm =>
      simp only [hp, bind_ok, hon, ↓reduceIte, hb, ht, hact, hr, hc, hm]

end DhcpServerRecv
