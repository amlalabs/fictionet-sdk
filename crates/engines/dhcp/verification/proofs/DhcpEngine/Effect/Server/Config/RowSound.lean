import DhcpEngine.Lemmas.Server.Lib

/-! # The checks of one row (`config::client_sound`, `class_sound`, `subnet_sound`)

A row of a parameter table is on a pool, in a code RFC 2132 defines and of a client whose
messages the server answers, as its table asks, and its parameter is one `param_sound` takes.

Form: one inductive per function, one constructor per answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The longest key of a client the server answers. -/
def keyMost (c : server.config.Config) : server.config.KeyKind → Nat
  | .ClientId => c.rules.client_id_bytes.val
  | .Hardware => 16

/-- What `client_sound` answers, and why. -/
inductive ClientRun (c : server.config.Config) (p : server.config.ClientParamRow) :
    core.result.Result Unit server.builder.ParameterError → Prop
  | pool (h : c.pools.val.length ≤ p.pool.val) : ClientRun c p (.Err .Pool)
  | client (h : keyMost c p.key.kind < p.key.octets.length.val) : ClientRun c p (.Err .Client)
  | param {r} (pool : p.pool.val < c.pools.val.length)
      (h : server.config.param_sound c p.code p.value = ok r) : ClientRun c p r

/-- The effect lemma of `config::client_sound`. -/
theorem client_sound_run {c : server.config.Config} {p : server.config.ClientParamRow} {r}
    (h : server.config.client_sound c p = ok r) : ClientRun c p r := by
  have hw : builder.HARDWARE_MOST.val = 16 := by simp [builder.HARDWARE_MOST]
  unfold server.config.client_sound at h
  dsimp only at h
  by_cases hp : p.pool ≥ c.pools.len
  · rw [ite_eq_left hp] at h
    cases ok_inj h
    exact .pool ((len_le c.pools p.pool).1 hp)
  rw [ite_eq_right hp] at h
  have hp' : p.pool.val < c.pools.val.length := Nat.lt_of_not_le fun hl => hp ((len_le _ _).2 hl)
  have run : ∀ most : Usize, most.val = keyMost c p.key.kind →
      (if p.key.octets.length > most then ok (.Err .Client)
        else server.config.param_sound c p.code p.value) = ok r → ClientRun c p r := by
    intro most hm h
    split at h
    · rename_i hl
      cases ok_inj h
      exact .client (hm ▸ hl)
    · exact .param hp' h
  cases hk : p.key.kind <;> rw [hk] at h run <;> simp only [bind_ok] at h
  · exact run _ rfl h
  · exact run _ hw h

/-- What `class_sound` answers, and why. -/
inductive ClassRun (c : server.config.Config) (p : server.config.ClassParamRow) :
    core.result.Result Unit server.builder.ParameterError → Prop
  | code (h : dhcp.option_defined p.code = ok false) : ClassRun c p (.Err .Code)
  | param {r} (defined : dhcp.option_defined p.code = ok true)
      (h : server.config.param_sound c p.code p.value = ok r) : ClassRun c p r

/-- The effect lemma of `config::class_sound`. -/
theorem class_sound_run {c : server.config.Config} {p : server.config.ClassParamRow} {r}
    (h : server.config.class_sound c p = ok r) : ClassRun c p r := by
  unfold server.config.class_sound at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  cases b
  · cases ok_inj h
    exact .code hb
  · exact .param hb h

/-- What `subnet_sound` answers, and why. -/
inductive SubnetRun (c : server.config.Config) (p : server.config.SubnetParamRow) :
    core.result.Result Unit server.builder.ParameterError → Prop
  | pool (h : c.pools.val.length ≤ p.pool.val) : SubnetRun c p (.Err .Pool)
  | param {r} (pool : p.pool.val < c.pools.val.length)
      (h : server.config.param_sound c p.code p.value = ok r) : SubnetRun c p r

/-- The effect lemma of `config::subnet_sound`. -/
theorem subnet_sound_run {c : server.config.Config} {p : server.config.SubnetParamRow} {r}
    (h : server.config.subnet_sound c p = ok r) : SubnetRun c p r := by
  unfold server.config.subnet_sound at h
  dsimp only at h
  split at h
  · rename_i hp
    cases ok_inj h
    exact .pool ((len_le c.pools p.pool).1 hp)
  · rename_i hp
    exact .param (Nat.lt_of_not_le fun hl => hp ((len_le _ _).2 hl)) h

end DhcpServerEffect
