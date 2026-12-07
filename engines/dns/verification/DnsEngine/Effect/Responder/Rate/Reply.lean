import FictionetEngineDns.Groups.responder_rate_RateLimit_prefix_of_loop
import Library

/-! # `RateLimit::reply`, the one place proofs read it

`reply` decides whether a UDP reply to `client` at time `now_ms` should be
sent, slipped (truncated), or dropped. When `responses_per_second = 0` it
returns `Send` immediately. Otherwise it computes the client's prefix via
`prefix_of`, converts `now_ms` to seconds, locates or claims an account row via
`row_for`, credits elapsed seconds via `credit`, debits one token via `debit`,
and writes the updated account back. `reply_effect` states each outcome as
`ReplyRun`; this file is the only one that unfolds
`responder.rate.RateLimit.reply`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- A run of `RateLimit::reply` on `self`, `client`, and `now_ms`. -/
inductive ReplyRun {T : Type _}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (self : responder.rate.RateLimit T) (client : Endpoint) (now_ms : Std.U64) :
    responder.rate.Verdict → responder.rate.RateLimit T → Prop
  /-- Rate limiting is off (`responses_per_second = 0`): `Send`, unchanged. -/
  | off (disabled : self.config.responses_per_second = 0#u32) :
      ReplyRun asRef asMut self client now_ms .Send self
  /-- Enabled, but `row_for` returned an index out of bounds (empty table):
  `Send` with table written back unchanged. -/
  | noRow {prefix_ : Array Std.U8 16#usize} {now_s : Std.U64} {row : Std.Usize}
      {self1 : responder.rate.RateLimit T} {rows : Slice responder.rate.Account}
      {back : Slice responder.rate.Account → T}
      (enabled : self.config.responses_per_second ≠ 0#u32)
      (prefix_eq : responder.rate.RateLimit.prefix_of asRef asMut self client = ok prefix_)
      (sec_eq : now_ms / 1000#u64 = ok now_s)
      (row_eq : responder.rate.RateLimit.row_for asRef asMut self prefix_ client.wide now_s =
        ok (row, self1))
      (view : asMut.as_mut self1.accounts = ok (rows, back))
      (past : row ≥ Slice.len rows) :
      ReplyRun asRef asMut self client now_ms .Send { self1 with accounts := back rows }
  /-- Enabled with a valid account row: credit, debit, and write back. -/
  | counted {prefix_ : Array Std.U8 16#usize} {now_s : Std.U64} {row : Std.Usize}
      {self1 : responder.rate.RateLimit T} {rows rows' : Slice responder.rate.Account}
      {back : Slice responder.rate.Account → T}
      {account account1 account2 : responder.rate.Account}
      {verdict : responder.rate.Verdict}
      (enabled : self.config.responses_per_second ≠ 0#u32)
      (prefix_eq : responder.rate.RateLimit.prefix_of asRef asMut self client = ok prefix_)
      (sec_eq : now_ms / 1000#u64 = ok now_s)
      (row_eq : responder.rate.RateLimit.row_for asRef asMut self prefix_ client.wide now_s =
        ok (row, self1))
      (view : asMut.as_mut self1.accounts = ok (rows, back))
      (in_bounds : ¬ row ≥ Slice.len rows)
      (read : Slice.index_usize rows row = ok account)
      (credited : responder.rate.credit account self1.config now_s = ok account1)
      (debited : responder.rate.debit account1 self1.config = ok (verdict, account2))
      (updated : Slice.update rows row account2 = ok rows') :
      ReplyRun asRef asMut self client now_ms verdict { self1 with accounts := back rows' }

/-- The effect lemma of `RateLimit::reply`. -/
theorem reply_effect {T : Type _}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (self : responder.rate.RateLimit T) (client : Endpoint) (now_ms : Std.U64)
    (verdict : responder.rate.Verdict) (self' : responder.rate.RateLimit T) :
    responder.rate.RateLimit.reply asRef asMut self client now_ms = ok (verdict, self') ↔
      ReplyRun asRef asMut self client now_ms verdict self' := by
  unfold responder.rate.RateLimit.reply
  constructor
  · intro h
    by_cases hoff : self.config.responses_per_second = 0#u32
    · simp only [hoff, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
      exact .off hoff
    · simp only [hoff, ↓reduceIte] at h
      obtain ⟨prefix_, hpref, h⟩ := Library.bind_ok_inv h
      obtain ⟨now_s, hsec, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨row, self1⟩, hrow, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨rows, back⟩, hview, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      by_cases hpast : row ≥ Slice.len rows
      · simp only [hpast, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
        exact .noRow hoff hpref hsec hrow hview hpast
      · simp only [hpast, ↓reduceIte] at h
        obtain ⟨account, hread, h⟩ := Library.bind_ok_inv h
        obtain ⟨account1, hcred, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨v, account2⟩, hdeb, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨rows', hupd, h⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
        exact .counted hoff hpref hsec hrow hview hpast hread hcred hdeb hupd
  · intro run
    cases run with
    | off disabled =>
      simp only [disabled, ↓reduceIte]
    | noRow enabled prefix_eq sec_eq row_eq view past =>
      simp only [enabled, ↓reduceIte, prefix_eq, sec_eq, row_eq, view, bind_ok,
        uncurry_apply_pair, past]
    | counted enabled prefix_eq sec_eq row_eq view in_bounds read credited debited updated =>
      simp only [enabled, ↓reduceIte, prefix_eq, sec_eq, row_eq, view, bind_ok,
        uncurry_apply_pair, in_bounds, read, credited, debited, updated]

end DnsEffect.Responder.Rate
