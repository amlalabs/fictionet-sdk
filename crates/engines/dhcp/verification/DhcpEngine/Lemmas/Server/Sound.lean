import DhcpEngine.Record.Server.View
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Server.Config.Contiguous
import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Effect.Server.Config.TimerSound
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.SettingsSound
import DhcpEngine.Effect.Server.Config.Sound

/-! # What a sound configuration is

`Server::new` runs only on a configuration `config::sound` accepts
(`crates/engines/dhcp/src/server/config.rs`). This module reads that test back
from the effect lemmas of `config.rs` (`Effect/Server/Config/`):

* `pool_sound_ok`: each pool's subnet number lies under its mask, which is
  contiguous; the server's address and the first and last leased
  addresses are on the subnet, in order and usable; the advertised timers
  are below the 32-bit infinity.
* `pools_sound_ok`, `sound_pools`: every pool is sound and no two pools
  overlap (`Disjoint`).
* `sound_network_ne`, `sound_networkOf_inj`: distinct pool rows have
  distinct subnet numbers, so a pool row and its subnet name each other.
* `sound_settings`: the scalar settings (`settings_sound`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerEffect

namespace DhcpServerSound

/-- A computation that returned through a bind returned at its first step. -/
theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A comparison that failed, on values. -/
theorem val_le_of_not_lt {ty : UScalarTy} {a b : UScalar ty} (h : ¬ b < a) : a.val ≤ b.val := by
  have : ¬ b.val < a.val := fun h' => h ((UScalar.lt_equiv _ _).2 h')
  omega

/-- A comparison that failed, on values. -/
theorem val_lt_of_not_le {ty : UScalarTy} {a b : UScalar ty} (h : ¬ b ≤ a) : a.val < b.val := by
  have : ¬ b.val ≤ a.val := fun h' => h ((UScalar.le_equiv _ _).2 h')
  omega

/-- `ip` is injective. -/
theorem ip_inj {a b : U32} (h : ip a = ip b) : a = b := by
  have := congrArg UInt32.toNat h
  simp only [ip, DhcpEngineValues.u32_ofNat_toNat] at this
  exact UScalar.eq_of_val_eq this

/-! ## One pool -/

/-- What `pool_sound` checks of one pool. -/
structure PoolOk (p : server.config.Pool) : Prop where
  contiguous : ((~~~ p.mask) &&& core.num.U32.wrapping_add (~~~ p.mask) 1#u32) = 0#u32
  network : p.network &&& p.mask = p.network
  server : Dhcp.hostAddress (ip p.server_address) = true
  order : p.first.val ≤ p.last.val
  first : p.first &&& p.mask = p.network
  last : p.last &&& p.mask = p.network
  firstUsable : Dhcp.usableAddress (ip p.first) (some (ip p.mask)) = true
  lastUsable : Dhcp.usableAddress (ip p.last) (some (ip p.mask)) = true
  renewal : ∀ n, p.renewal_time = some (.Seconds n) → n.val < 4294967295
  rebinding : ∀ n, p.rebinding_time = some (.Seconds n) → n.val < 4294967295

theorem pool_sound_ok (p : server.config.Pool) (h : server.config.pool_sound p = ok true) :
    PoolOk p := by
  have r := (pool_sound_true p).1 h
  have hc := r.contiguous
  rw [contiguous_eq] at hc
  have hh := r.host
  rw [DhcpEngineValues.host_address_spec] at hh
  have hf := r.firstOn
  rw [on_pool_eq] at hf
  have hl := r.lastOn
  rw [on_pool_eq] at hl
  have hfu := r.firstUsable
  rw [DhcpEngineValues.usable_spec] at hfu
  have hlu := r.lastUsable
  rw [DhcpEngineValues.usable_spec] at hlu
  have hr := r.renewal
  rw [timer_sound_eq] at hr
  have hb := r.rebinding
  rw [timer_sound_eq] at hb
  exact {
      contiguous := by simpa using hc
      network := r.network
      server := by simpa [ip] using hh
      order := val_le_of_not_lt r.order
      first := by simpa using hf
      last := by simpa using hl
      firstUsable := by simpa [ip] using hfu
      lastUsable := by simpa [ip] using hlu
      renewal := timerOk_lt (by simpa using hr)
      rebinding := timerOk_lt (by simpa using hb) }

/-- An arena's view, from what its `as_ref` returned. -/
theorem viewOf_of {X T : Type} (r : core.convert.AsRef X (Slice T)) (x : X) (sl : Slice T)
    (h : core.convert.AsRef.as_ref r x = ok sl) : viewOf r x = sl.val := by
  simp [viewOf, h]

/-- A slice read in bounds. -/
theorem index_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-! ## The pools -/

/-- Two pools with no address in common (`overlap` is false). -/
def Disjoint (a b : server.config.Pool) : Prop :=
  a.network &&& b.mask ≠ b.network ∧ b.network &&& a.mask ≠ a.network

/-- `pools_sound`: every pool sound, no two overlapping. -/
theorem pools_sound_ok (pools : Slice server.config.Pool)
    (h : server.config.pools_sound pools = ok true) :
    (∀ j (hj : j < pools.val.length), PoolOk pools.val[j]) ∧
      ∀ j k (hj : j < pools.val.length) (hk : k < pools.val.length), j < k →
        Disjoint pools.val[j] pools.val[k] :=
  ⟨fun j hj => pool_sound_ok _ (pools_sound_rows h j hj).1,
    fun j k hj hk hjk => overlap_false ((pools_sound_rows h j hj).2 k hk hjk)⟩

/-! ## The whole configuration -/

/-- What `settings_sound` checks. -/
abbrev SettingsOk (c : server.config.Config) : Prop := SettingsRun c

theorem settings_sound_ok (c : server.config.Config)
    (h : server.config.settings_sound c = ok true) : SettingsOk c :=
  (settings_sound_true c).1 h

/-- `config::sound` checked the pools and the settings. -/
theorem sound_parts (c : server.config.Config) (h : server.config.sound c = ok true) :
    server.config.pools_sound c.pools = ok true ∧ server.config.settings_sound c = ok true :=
  ⟨((sound_true c).1 h).pools, ((sound_true c).1 h).settings⟩

/-- A sound configuration's pools: each sound, no two overlapping. -/
theorem sound_pools (c : server.config.Config) (h : server.config.sound c = ok true) :
    (∀ j (hj : j < c.pools.val.length), PoolOk c.pools.val[j]) ∧
      ∀ j k (hj : j < c.pools.val.length) (hk : k < c.pools.val.length), j < k →
        Disjoint c.pools.val[j] c.pools.val[k] :=
  pools_sound_ok c.pools (sound_parts c h).1

/-- A sound configuration's settings. -/
theorem sound_settings (c : server.config.Config) (h : server.config.sound c = ok true) :
    SettingsOk c :=
  settings_sound_ok c (sound_parts c h).2

/-- Distinct pool rows of a sound configuration are on distinct subnets. -/
theorem sound_network_ne (c : server.config.Config) (h : server.config.sound c = ok true)
    (j k : Nat) (hj : j < c.pools.val.length) (hk : k < c.pools.val.length) (hne : j ≠ k) :
    c.pools.val[j].network ≠ c.pools.val[k].network := by
  obtain ⟨hp, hd⟩ := sound_pools c h
  intro heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (hd j k hj hk hlt).1 (by rw [heq]; exact (hp k hk).network)
  · exact (hd k j hk hj hlt).2 (by rw [heq]; exact (hp k hk).network)

/-- In a sound configuration a pool row is named by its subnet number. -/
theorem sound_networkOf_inj (c : server.config.Config) (h : server.config.sound c = ok true)
    (i j : Usize) (hi : i.val < c.pools.val.length) (hj : j.val < c.pools.val.length)
    (heq : networkOf c.pools.val i = networkOf c.pools.val j) : i = j := by
  simp only [networkOf, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at heq
  by_contra hne
  exact sound_network_ne c h i.val j.val hi hj
    (fun e => hne (UScalar.eq_of_val_eq e)) (ip_inj heq)

end DhcpServerSound
