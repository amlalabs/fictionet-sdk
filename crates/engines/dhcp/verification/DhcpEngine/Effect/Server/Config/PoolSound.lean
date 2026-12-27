import DhcpEngine.Lemmas.Server.Lib

/-! # `config::pool_sound`, the one place proofs read it

`pool_sound pool`: the pool's mask is contiguous and its subnet number lies
under it; the server's address is a host address; the first and last
leased addresses are in order, on the subnet and usable; the advertised
timers are below the 32-bit infinity. `PoolSoundRun` names each check by
the call that makes it.

Form: a check answering a `Bool`. `pool_sound_true` is the iff for `true`;
every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What a pool `pool_sound` accepts answered to each check. -/
structure PoolSoundRun (p : server.config.Pool) : Prop where
  contiguous : server.config.contiguous p.mask = ok true
  network : p.network &&& p.mask = p.network
  host : host_address p.server_address = ok true
  order : ¬ p.first > p.last
  firstOn : server.config.on_pool p p.first = ok true
  lastOn : server.config.on_pool p p.last = ok true
  firstUsable : usable p.first (some p.mask) = ok true
  lastUsable : usable p.last (some p.mask) = ok true
  renewal : server.config.timer_sound p.renewal_time = ok true
  rebinding : server.config.timer_sound p.rebinding_time = ok true

/-- The effect lemma of `config::pool_sound`. -/
theorem pool_sound_true (p : server.config.Pool) :
    server.config.pool_sound p = ok true ↔ PoolSoundRun p := by
  unfold server.config.pool_sound
  simp only [lift, bind_ok, guard_true, ite_false_true, bne_iff_ne, ne_eq, not_not]
  constructor
  · intro h
    obtain ⟨contiguous, h⟩ := h
    obtain ⟨network, h⟩ := h
    obtain ⟨host, h⟩ := h
    obtain ⟨order, h⟩ := h
    obtain ⟨firstOn, h⟩ := h
    obtain ⟨lastOn, h⟩ := h
    obtain ⟨firstUsable, h⟩ := h
    obtain ⟨lastUsable, h⟩ := h
    obtain ⟨renewal, rebinding⟩ := h
    exact { contiguous, network, host, order, firstOn, lastOn, firstUsable, lastUsable,
            renewal, rebinding }
  · intro r
    exact And.intro r.contiguous (And.intro r.network (And.intro r.host (And.intro r.order
      (And.intro r.firstOn (And.intro r.lastOn (And.intro r.firstUsable (And.intro r.lastUsable
        (And.intro r.renewal r.rebinding))))))))

end DhcpServerEffect
