import FictionetEngineDns

/-! # `Dns::idle_ms`, the one place proofs read it

`idle_ms` is how long an idle TCP connection stays open: none for a client
connection, and for a server connection the idle time the last server set
(`server_idle`), or the configured one. `idle_ms_eq` states it as
`idleMs`; it is the only proof that unfolds `wake.Dns.idle_ms`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Wake

variable {L S A C Q P X : Usize}

/-- The idle time of a connection, client or not. -/
def idleMs (s : Dns L S A C Q P X) (client : Bool) : U64 :=
  if client then 0#u64 else s.server_idle.getD s.config.server_idle

/-- The effect lemma of `Dns::idle_ms`. -/
theorem idle_ms_eq (s : Dns L S A C Q P X) (client : Bool) :
    wake.Dns.idle_ms s client = ok (idleMs s client) := by
  unfold wake.Dns.idle_ms idleMs
  cases client with
  | true => rfl
  | false =>
    cases h : s.server_idle with
    | none => simp only [Bool.false_eq_true, ↓reduceIte, h, Option.getD_none]
    | some ms => simp only [Bool.false_eq_true, ↓reduceIte, h, Option.getD_some]

/-- `idle_ms` for Aeneas's `step`: it answers `idleMs`. -/
@[step] theorem idle_ms_spec (s : Dns L S A C Q P X) (client : Bool) :
    wake.Dns.idle_ms s client ⦃ v => v = idleMs s client ⦄ := by
  rw [idle_ms_eq, WP.spec_ok]

theorem idleMs_client (s : Dns L S A C Q P X) : idleMs s true = 0#u64 := rfl

theorem idleMs_server (s : Dns L S A C Q P X) :
    idleMs s false = s.server_idle.getD s.config.server_idle := rfl

end DnsEffect.Wake
