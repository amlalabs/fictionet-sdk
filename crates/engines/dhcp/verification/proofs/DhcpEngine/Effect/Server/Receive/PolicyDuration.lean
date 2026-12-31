import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::policy_duration`, the one place proofs read it

`policy_duration config wanted`: the lease the server's policy gives a
client that asks for `wanted` (RFC 2131 section 4.3.1): the default lease
when it asks for none, when the server ignores asks or the ask is of no
seconds (`zero_seconds`); else the ask, at most the maximum lease
(`dur_le`).

Form: branching (five outcomes). `PolicyRun` has one constructor per
outcome and `policy_duration_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `policy_duration`, one constructor per outcome. -/
inductive PolicyRun (c : server.config.Config) : Option Duration → Duration → Prop
  /-- No ask: the default lease. -/
  | no_ask : PolicyRun c none c.rules.default_lease
  /-- Asks ignored: the default lease. -/
  | ignored {w : Duration} (asks : c.rules.honors_requested_lease = false) :
      PolicyRun c (some w) c.rules.default_lease
  /-- An ask of no seconds: the default lease. -/
  | zero {w : Duration} (asks : c.rules.honors_requested_lease = true)
      (zero : server.receive.zero_seconds w = ok true) :
      PolicyRun c (some w) c.rules.default_lease
  /-- An ask within the maximum: the ask. -/
  | within {w : Duration} (asks : c.rules.honors_requested_lease = true)
      (zero : server.receive.zero_seconds w = ok false)
      (le : dur_le w c.rules.maximum_lease = ok true) :
      PolicyRun c (some w) w
  /-- An ask over the maximum: the maximum lease. -/
  | capped {w : Duration} (asks : c.rules.honors_requested_lease = true)
      (zero : server.receive.zero_seconds w = ok false)
      (le : dur_le w c.rules.maximum_lease = ok false) :
      PolicyRun c (some w) c.rules.maximum_lease

/-- The effect lemma of `receive::policy_duration`. -/
theorem policy_duration_effect (c : server.config.Config) (w : Option Duration) (res : Duration) :
    server.receive.policy_duration c w = ok res ↔ PolicyRun c w res := by
  unfold server.receive.policy_duration
  constructor
  · intro h
    cases w with
    | none => cases ok_inj h; exact .no_ask
    | some w =>
      simp only at h
      cases hlr : c.rules.honors_requested_lease with
      | false => simp only [hlr, Bool.false_eq_true,
        ↓reduceIte] at h; cases ok_inj h; exact .ignored hlr
      | true =>
        simp only [hlr, ↓reduceIte] at h
        obtain ⟨z, hz, h⟩ := bind_ok_iff.1 h
        cases z
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases ok_inj h; exact .capped hlr hz hb
          · simp only [↓reduceIte] at h
            cases ok_inj h; exact .within hlr hz hb
        · simp only [↓reduceIte] at h
          cases ok_inj h; exact .zero hlr hz
  · intro hr
    cases hr with
    | no_ask => rfl
    | ignored hlr => simp only [hlr, Bool.false_eq_true, ↓reduceIte]
    | zero hlr hz => simp only [hlr, hz, bind_ok, ↓reduceIte]
    | within hlr hz hb => simp only [hlr, hz, bind_ok, Bool.false_eq_true, ↓reduceIte, hb]
    | capped hlr hz hb => simp only [hlr, hz, bind_ok, Bool.false_eq_true, ↓reduceIte, hb]

end DhcpServerRecv
