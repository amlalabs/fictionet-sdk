import FictionetEngineDhcp.Groups.Client_vendor_notices
import DhcpEngine.Effect.Result

/-! # `Client::vendor_notices`, the one place proofs read it

Form: Run + iff (`VendorNoticesRun`, `vendor_notices_effect`).

A client with no vendor class changes nothing. Otherwise it looks for
option 43 (`Client.parameter`); when present, it checks the vendor is
recognized (`Client.vendor_recognized`). An absent or unrecognized vendor
queues the `VendorUnavailable` notice (`Client.notice`).
`vendor_notices_effect` states a run as `VendorNoticesRun`. It is the only
proof that unfolds `Client.vendor_notices`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::vendor_notices`: one constructor per outcome. -/
inductive VendorNoticesRun (c : Client B M V D W S OFFERS OUT) (m : Received B) :
    Client B M V D W S OFFERS OUT → Prop
  | no_class (vendor : c.config.vendor_class = none) : VendorNoticesRun c m c
  | recognized {v : server.config.Span} {c₁ c₂ : Client B M V D W S OFFERS OUT}
      (vendor : c.config.vendor_class = some v)
      (param : Client.parameter asRef cl inst c m 43#u8 = ok (true, c₁))
      (check : Client.vendor_recognized asRef cl inst c₁ m = ok (true, c₂)) :
      VendorNoticesRun c m c₂
  | unrecognized {v : server.config.Span} {c₁ c₂ c₃ : Client B M V D W S OFFERS OUT}
      (vendor : c.config.vendor_class = some v)
      (param : Client.parameter asRef cl inst c m 43#u8 = ok (true, c₁))
      (check : Client.vendor_recognized asRef cl inst c₁ m = ok (false, c₂))
      (notice : Client.notice asRef cl inst c₂ .VendorUnavailable = ok c₃) :
      VendorNoticesRun c m c₃
  | absent {v : server.config.Span} {c₁ c₃ : Client B M V D W S OFFERS OUT}
      (vendor : c.config.vendor_class = some v)
      (param : Client.parameter asRef cl inst c m 43#u8 = ok (false, c₁))
      (notice : Client.notice asRef cl inst c₁ .VendorUnavailable = ok c₃) :
      VendorNoticesRun c m c₃

/-- The effect lemma of `Client::vendor_notices`. -/
theorem vendor_notices_effect (c c' : Client B M V D W S OFFERS OUT) (m : Received B) :
    Client.vendor_notices asRef cl inst c m = ok c' ↔
      VendorNoticesRun asRef cl inst c m c' := by
  unfold Client.vendor_notices
  constructor
  · intro h
    cases hv : c.config.vendor_class with
    | none =>
      rw [hv] at h
      rw [← ok_inj h]
      exact .no_class hv
    | some v =>
      rw [hv] at h
      obtain ⟨⟨b, c₁⟩, hp, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨c₂, ok1⟩, hb, h⟩ := bind_eq_ok.mp h
      cases b with
      | true =>
        obtain ⟨⟨ok2, c₃⟩, hr, hb⟩ := bind_eq_ok.mp hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb)
        cases ok2 with
        | true => rw [← ok_inj h]; exact .recognized hv hp hr
        | false => exact .unrecognized hv hp hr h
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb)
        exact .absent hv hp h
  · intro run
    cases run with
    | no_class hv => rw [hv]
    | recognized hv hp hr =>
      rw [hv]
      exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, bind_eq_ok.mpr ⟨_, hr, rfl⟩, rfl⟩⟩
    | unrecognized hv hp hr hn =>
      rw [hv]
      exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, bind_eq_ok.mpr ⟨_, hr, rfl⟩, hn⟩⟩
    | absent hv hp hn =>
      rw [hv]
      exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, rfl, hn⟩⟩

end DhcpEffect
