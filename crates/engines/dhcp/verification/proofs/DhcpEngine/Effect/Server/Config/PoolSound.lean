import DhcpEngine.Lemmas.Server.Lib

/-! # `config::pool_sound`, the one place proofs read it

`pool_sound pool`: the server's address is one a host may have (`host_address`), and the leased
addresses are in order, on the subnet and usable under its mask (`on_pool`, `usable`).

Form: `PoolRun`, one constructor per answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `pool_sound` answers, and why. -/
inductive PoolRun (p : server.config.PoolRow) :
    core.result.Result Unit server.builder.PoolError → Prop
  | server (h : host_address p.server_address = ok false) : PoolRun p (.Err .ServerAddress)
  | order (h : p.last.val < p.first.val) : PoolRun p (.Err .Range)
  | off (a) (ha : a = p.first ∨ a = p.last) (h : server.config.on_pool p a = ok false) :
      PoolRun p (.Err .Range)
  | unusable (a) (ha : a = p.first ∨ a = p.last) (h : usable a (some p.mask) = ok false) :
      PoolRun p (.Err .Range)
  | sound (host : host_address p.server_address = ok true) (order : p.first.val ≤ p.last.val)
      (firstOn : server.config.on_pool p p.first = ok true)
      (lastOn : server.config.on_pool p p.last = ok true)
      (firstUsable : usable p.first (some p.mask) = ok true)
      (lastUsable : usable p.last (some p.mask) = ok true) : PoolRun p (.Ok ())

/-- The effect lemma of `config::pool_sound`. -/
theorem pool_sound_run {p : server.config.PoolRow} {r} (h : server.config.pool_sound p = ok r) :
    PoolRun p r := by
  unfold server.config.pool_sound at h
  obtain ⟨b, hs, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .server hs
  simp only [↓reduceIte] at h
  split at h
  · rename_i ho
    cases ok_inj h
    exact .order ho
  rename_i ho
  obtain ⟨b, h1, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .off _ (.inl rfl) h1
  obtain ⟨b, h2, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .off _ (.inr rfl) h2
  obtain ⟨b, h3, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .unusable _ (.inl rfl) h3
  obtain ⟨b, h4, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .unusable _ (.inr rfl) h4
  cases ok_inj h
  exact .sound hs (Nat.le_of_not_lt ho) h1 h2 h3 h4

end DhcpServerEffect
