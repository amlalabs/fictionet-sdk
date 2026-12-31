import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax

/-! # `budget::fits`, the one place proofs read it

`fits config`: the worst reply (`reply_bytes`) is no longer than `REPLY_BYTES_MAX`, and every
broadcast address a reply can carry is legal (`illegal_broadcast`).

Form: `FitsRun`, one constructor per answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- What `fits` answers, and why. -/
inductive FitsRun (c : server.config.Config) :
    core.result.Result Unit server.builder.BuildError → Prop
  | long (n) (bytes : server.budget.reply_bytes c = ok n) (h : 548 < n.val) :
      FitsRun c (.Err (.ReplyTooLong n server.budget.REPLY_BYTES_MAX))
  | broadcast (p) (h : server.budget.illegal_broadcast c = ok (some p)) :
      FitsRun c (.Err (.Broadcast p))
  | fits (n) (bytes : server.budget.reply_bytes c = ok n) (short : n.val ≤ 548)
      (legal : server.budget.illegal_broadcast c = ok none) : FitsRun c (.Ok ())

/-- The effect lemma of `budget::fits`. -/
theorem fits_run {c : server.config.Config} {r} (h : server.budget.fits c = ok r) :
    FitsRun c r := by
  unfold server.budget.fits at h
  obtain ⟨n, hn, h⟩ := bind_ok_iff.1 h
  split at h
  · rename_i hl
    cases ok_inj h
    exact .long n hn (REPLY_BYTES_MAX_val ▸ hl)
  rename_i hl
  obtain ⟨_ | p, ho, h⟩ := bind_ok_iff.1 h
  · cases ok_inj h
    exact .fits n hn (REPLY_BYTES_MAX_val ▸ Nat.le_of_not_lt hl) ho
  · cases ok_inj h
    exact .broadcast p ho

end DhcpServerBudget
