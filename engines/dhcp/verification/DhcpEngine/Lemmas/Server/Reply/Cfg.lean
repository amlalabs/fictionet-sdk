import DhcpEngine.Lemmas.Server.Draft
import DhcpEngine.Effect.Server.Config.BootSound
import DhcpEngine.Effect.Server.Config.ClassesSound
import DhcpEngine.Effect.Server.Config.ClientsSound
import DhcpEngine.Effect.Server.Config.ExplicitSound
import DhcpEngine.Effect.Server.Config.Inside
import DhcpEngine.Effect.Server.Config.ParamSound
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.SettingsSound
import DhcpEngine.Effect.Server.Config.Sound
import DhcpEngine.Effect.Server.Config.SubnetsSound

/-! # What `config::sound` establishes (`engines/dhcp/src/server/config.rs`)

`Server::new` runs only on a configuration `sound` accepts. `cfg_of_sound`
reads its checks back as `CfgOk`: every pool's subnet number is its own
under its mask and no two pools overlap, every configured parameter is a
configuration code other than T1 and T2 whose value lies in `values`, is at
most 255 octets and meets RFC 2132 (`option_valid`), the keys and classes
lie in `values`, the client identifiers the server keeps are at most 255
octets, the keepalive interval is at least two hours, 'sname' and 'file'
fit their fields with no NUL, the vendor rules (`vendor_sound`) and
`budget::fits` hold. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft

namespace DhcpServerReplyCfg

/-- A span lies in `values`. -/
def SpanIn (values : Slice U8) (sp : server.config.Span) : Prop :=
  sp.start.val + sp.length.val ≤ values.val.length

/-- What `param_sound` checks of a configured parameter. -/
structure ParamOk (values : Slice U8) (code : U8) (sp : server.config.Span) : Prop where
  config : Dhcp.isConfigParam (oct code) = true
  not58 : code ≠ 58#u8
  not59 : code ≠ 59#u8
  inside : SpanIn values sp
  len : sp.length.val ≤ 255
  valid : ∀ s, server.config.octets values sp = ok s → dhcp.option_valid code s = ok true

/-- The facts `sound` establishes. -/
structure CfgOk (c : server.config.Config) : Prop where
  network : ∀ i (hi : i < c.pools.val.length),
    (c.pools.val[i].network &&& c.pools.val[i].mask) = c.pools.val[i].network
  disjoint : ∀ i j (hi : i < c.pools.val.length) (hj : j < c.pools.val.length), i < j →
    (c.pools.val[i].network &&& c.pools.val[j].mask) ≠ c.pools.val[j].network ∧
    (c.pools.val[j].network &&& c.pools.val[i].mask) ≠ c.pools.val[i].network
  explicit : ∀ r ∈ c.explicit.val, ParamOk c.values r.code r.value
  clients : ∀ r ∈ c.clients.val, r.pool.val < c.pools.val.length ∧
    SpanIn c.values r.key.octets ∧ ParamOk c.values r.code r.value
  classes : ∀ r ∈ c.classes.val, SpanIn c.values r.class ∧ ParamOk c.values r.code r.value
  subnets : ∀ r ∈ c.subnets.val, r.pool.val < c.pools.val.length ∧
    ParamOk c.values r.code r.value
  idmax : c.client_id_bytes_max.val ≤ 255
  keepalive : 7200 ≤ c.host.keepalive_interval_seconds.val
  sname : c.server_name.val.length ≤ 63 ∧ ∀ x ∈ c.server_name.val, x ≠ 0#u8
  file : c.boot_file.val.length ≤ 127 ∧ ∀ x ∈ c.boot_file.val, x ≠ 0#u8
  vendor : server.config.vendor_sound c = ok true
  fits : server.budget.fits c = ok true

/-! ## The checks, one by one -/

theorem lt_len {α : Type} (i : Usize) (s : Slice α) (h : i.val < s.val.length) :
    i < Slice.len s := by
  change i.val < (Slice.len s).val; simp; omega

theorem not_lt_len {α : Type} (i : Usize) (s : Slice α) (h : ¬ i.val < s.val.length) :
    ¬ i < Slice.len s := by
  change ¬ i.val < (Slice.len s).val; simp; omega

theorem succ_ok (i : Usize) (s : Nat) (h : i.val < s) (hs : s ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
    (by simp; omega))
  exact ⟨j, hj, by rw [hjv]; simp⟩

theorem slice_max {α : Type} (s : Slice α) : s.val.length ≤ Usize.max := by
  scalar_tac

theorem inside_spec (arena : Slice U8) (sp : server.config.Span)
    (h : server.config.inside arena sp = ok true) : SpanIn arena sp := by
  rw [DhcpServerEffect.inside_eq, ok.injEq, decide_eq_true_eq] at h
  exact h

theorem param_sound_spec (values : Slice U8) (code : U8) (sp : server.config.Span)
    (h : server.config.param_sound values code sp = ok true) : ParamOk values code sp := by
  have r := (DhcpServerEffect.param_sound_true values code sp).1 h
  have hb := r.config
  rw [DhcpEngineValues.configuration_code_spec, Result.ok.injEq] at hb
  have hcfg : Dhcp.isConfigParam (oct code) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true] at hb
    exact hb.1.1
  refine {
    config := hcfg
    not58 := r.not58
    not59 := r.not59
    inside := inside_spec _ _ r.inside
    len := r.short
    valid := fun s hs => ?_ }
  obtain ⟨s', hs', hv⟩ := r.valid
  rw [hs, ok.injEq] at hs'
  subst hs'
  exact hv

theorem no_nul_spec (text : Slice U8) (h : server.config.no_nul text = ok true) :
    ∀ x ∈ text.val, x ≠ 0#u8 :=
  DhcpServerEffect.no_nul_true h

theorem pool_sound_network (p : server.config.Pool) (h : server.config.pool_sound p = ok true) :
    (p.network &&& p.mask) = p.network :=
  ((DhcpServerEffect.pool_sound_true p).1 h).network

theorem overlap_false (a b : server.config.Pool) (h : server.config.overlap a b = ok false) :
    (a.network &&& b.mask) ≠ b.network ∧ (b.network &&& a.mask) ≠ a.network :=
  DhcpServerEffect.overlap_false h

theorem settings_spec (c : server.config.Config) (h : server.config.settings_sound c = ok true) :
    c.client_id_bytes_max.val ≤ 255 ∧ 7200 ≤ c.host.keepalive_interval_seconds.val :=
  ⟨((DhcpServerEffect.settings_sound_true c).1 h).clientIdMax,
    ((DhcpServerEffect.settings_sound_true c).1 h).keepalive⟩

theorem boot_spec (c : server.config.Config) (h : server.config.boot_sound c = ok true) :
    (c.server_name.val.length ≤ 63 ∧ ∀ x ∈ c.server_name.val, x ≠ 0#u8) ∧
    (c.boot_file.val.length ≤ 127 ∧ ∀ x ∈ c.boot_file.val, x ≠ 0#u8) :=
  DhcpServerEffect.boot_sound_facts h

/-- `sound` establishes `CfgOk`. -/
theorem cfg_of_sound (c : server.config.Config) (h : server.config.sound c = ok true) : CfgOk c := by
  have r := (DhcpServerEffect.sound_true c).1 h
  have hex := (DhcpServerEffect.explicit_sound_true c).1 r.explicit
  have hcl := (DhcpServerEffect.clients_sound_true c).1 r.clients
  have hcs := (DhcpServerEffect.classes_sound_true c).1 r.classes
  have hsb := (DhcpServerEffect.subnets_sound_true c).1 r.subnets
  have hp := DhcpServerEffect.pools_sound_rows r.pools
  obtain ⟨hid, hka⟩ := settings_spec c r.settings
  obtain ⟨hsn, hfl⟩ := boot_spec c r.boot
  refine {
    network := fun i hi => pool_sound_network _ (hp i hi).1,
    disjoint := fun i j hi hj hij => overlap_false _ _ ((hp i hi).2 j hj hij),
    explicit := ?_, clients := ?_, classes := ?_, subnets := ?_,
    idmax := hid, keepalive := hka, sname := hsn, file := hfl, vendor := r.vendor, fits := r.fits }
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact param_sound_spec _ _ _ (hex j hj)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have row := hcl j hj
    have hpl : ¬ ((Slice.len c.pools).val ≤ c.clients.val[j].pool.val) := row.pool
    simp at hpl
    exact ⟨by omega, inside_spec _ _ row.key, param_sound_spec _ _ _ row.param⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨inside_spec _ _ (hcs j hj).class_, param_sound_spec _ _ _ (hcs j hj).param⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have row := hsb j hj
    have hpl : ¬ ((Slice.len c.pools).val ≤ c.subnets.val[j].pool.val) := row.pool
    simp at hpl
    exact ⟨by omega, param_sound_spec _ _ _ row.param⟩

end DhcpServerReplyCfg
