import DhcpEngine.Lemmas.Server.Lib

/-! # `config::vendor_sound`, the one place proofs read it

`vendor_sound config`: the explicit, per-client, per-class and per-subnet
parameters meet the vendor rules (`explicit_vendor`, `clients_vendor`,
`classes_vendor`, `subnets_vendor`).

Form: a check answering a `Bool`. `vendor_sound_true` is the iff for `true`;
every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `vendor_sound` checks. -/
structure VendorRun (c : server.config.Config) : Prop where
  explicit : server.config.explicit_vendor c.values c.vendor_items c.explicit = ok true
  clients : server.config.clients_vendor c.values c.vendor_items c.clients = ok true
  classes : server.config.classes_vendor c.values c.vendor_items c.classes = ok true
  subnets : server.config.subnets_vendor c.values c.vendor_items c.subnets = ok true

/-- The effect lemma of `config::vendor_sound`. -/
theorem vendor_sound_true (c : server.config.Config) :
    server.config.vendor_sound c = ok true ↔ VendorRun c := by
  unfold server.config.vendor_sound
  simp only [guard_true]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact { explicit := h1, clients := h2, classes := h3, subnets := h4 }
  · intro r
    exact ⟨r.explicit, r.clients, r.classes, r.subnets⟩

end DhcpServerEffect
