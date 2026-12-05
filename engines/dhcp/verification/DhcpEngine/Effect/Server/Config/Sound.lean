import DhcpEngine.Lemmas.Server.Lib

/-! # `config::sound`, the one place proofs read it

`sound config`: the pools (`pools_sound`), the settings
(`settings_sound`), 'sname' and 'file' (`boot_sound`), the four parameter
tables (`explicit_sound`, `clients_sound`, `classes_sound`,
`subnets_sound`), the vendor rules (`vendor_sound`) and the reply budget
(`budget::fits`) all pass.

Form: a check answering a `Bool`. `sound_true` is the iff for `true`; every
other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `sound` checks. -/
structure SoundRun (c : server.config.Config) : Prop where
  pools : server.config.pools_sound c.pools = ok true
  settings : server.config.settings_sound c = ok true
  boot : server.config.boot_sound c = ok true
  explicit : server.config.explicit_sound c = ok true
  clients : server.config.clients_sound c = ok true
  classes : server.config.classes_sound c = ok true
  subnets : server.config.subnets_sound c = ok true
  vendor : server.config.vendor_sound c = ok true
  fits : server.budget.fits c = ok true

/-- The effect lemma of `config::sound`. -/
theorem sound_true (c : server.config.Config) :
    server.config.sound c = ok true ↔ SoundRun c := by
  unfold server.config.sound
  simp only [guard_true]
  constructor
  · intro h
    obtain ⟨pools, h⟩ := h
    obtain ⟨settings, h⟩ := h
    obtain ⟨boot, h⟩ := h
    obtain ⟨explicit, h⟩ := h
    obtain ⟨clients, h⟩ := h
    obtain ⟨classes, h⟩ := h
    obtain ⟨subnets, h⟩ := h
    obtain ⟨vendor, fits⟩ := h
    exact { pools, settings, boot, explicit, clients, classes, subnets, vendor, fits }
  · intro r
    exact And.intro r.pools (And.intro r.settings (And.intro r.boot (And.intro r.explicit
      (And.intro r.clients (And.intro r.classes (And.intro r.subnets
        (And.intro r.vendor r.fits)))))))

end DhcpServerEffect
