import DhcpEngine.Record.Server.View
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Effect.Client.Base

/-! # What a sound configuration is

`Server::new` runs only on a configuration `config::sound` accepts
(`engines/dhcp/src/server/config.rs`). This module reads that test back:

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
open DhcpServerView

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

theorem on_pool_eq (p : server.config.Pool) (a : U32) :
    server.config.on_pool p a = ok (decide (a &&& p.mask = p.network)) := by
  simp only [server.config.on_pool, lift, bind_ok]

theorem contiguous_eq (m : U32) :
    server.config.contiguous m =
      ok (decide (((~~~ m) &&& core.num.U32.wrapping_add (~~~ m) 1#u32) = 0#u32)) := by
  simp only [server.config.contiguous, lift, bind_ok]

/-- What `timer_sound` accepts. -/
def timerOk : Option Duration → Bool
  | some (.Seconds n) => decide (n.val < 4294967295)
  | _ => true

theorem timer_sound_eq (d : Option Duration) :
    server.config.timer_sound d = ok (timerOk d) := by
  rcases d with _ | ⟨n⟩ | _
  · rfl
  · simp [server.config.timer_sound, timerOk, UScalar.lt_equiv]
  · rfl

theorem timerOk_lt {d : Option Duration} (h : timerOk d = true) :
    ∀ n, d = some (.Seconds n) → n.val < 4294967295 := by
  intro n hn
  subst hn
  simpa [timerOk] using h

theorem pool_sound_ok (p : server.config.Pool) (h : server.config.pool_sound p = ok true) :
    PoolOk p := by
  unfold server.config.pool_sound at h
  simp only [contiguous_eq, on_pool_eq, DhcpEngineValues.usable_spec,
    DhcpEngineValues.host_address_spec, timer_sound_eq, lift,
    bind_ok] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
    simp only [Result.ok.injEq, Bool.false_eq_true] at h
  exact {
      contiguous := by simpa using h1
      network := by by_contra hc; exact h2 (bne_iff_ne.2 hc)
      server := by simpa [ip] using h3
      order := val_le_of_not_lt h4
      first := by simpa using h5
      last := by simpa using h6
      firstUsable := by simpa [ip] using h7
      lastUsable := by simpa [ip] using h8
      renewal := timerOk_lt h9
      rebinding := timerOk_lt h }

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

theorem overlap_eq (a b : server.config.Pool) :
    server.config.overlap a b =
      ok (decide (a.network &&& b.mask = b.network) || decide (b.network &&& a.mask = a.network)) := by
  simp only [server.config.overlap, lift, bind_ok]

theorem overlaps_later_loop_ok (pools : Slice server.config.Pool) (i : Usize)
    (hi : i.val < pools.val.length) :
    ∀ (n : Nat) (j : Usize), pools.val.length - j.val = n →
      server.config.overlaps_later_loop pools i j = ok false →
      ∀ k (hk : k < pools.val.length), j.val ≤ k → Disjoint pools.val[i.val] pools.val[k] := by
  intro n
  induction n with
  | zero =>
    intro j hn _ k hk hjk
    omega
  | succ m ih =>
    intro j hn h k hk hjk
    have hj : j.val < pools.val.length := by omega
    have hmax : pools.val.length ≤ Usize.max := pools.property
    have hlt : j < Slice.len pools := (UScalar.lt_equiv _ _).2 (by simp [Slice.len]; omega)
    rw [server.config.overlaps_later_loop] at h
    simp only [hlt, ↓reduceIte, index_ok pools i hi, index_ok pools j hj, overlap_eq,
      bind_ok] at h
    split_ifs at h with hov
    · simp at h
    · obtain ⟨j1, hj1, hj1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [hj1, bind_ok] at h
      rcases Nat.lt_or_eq_of_le hjk with hlt' | heq
      · exact ih j1 (by omega) h k hk (by omega)
      · subst heq
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hov
        exact hov

theorem pools_sound_loop_ok (pools : Slice server.config.Pool) :
    ∀ (n : Nat) (i : Usize), pools.val.length - i.val = n →
      server.config.pools_sound_loop pools i = ok true →
      ∀ j (hj : j < pools.val.length), i.val ≤ j →
        PoolOk pools.val[j] ∧ ∀ k (hk : k < pools.val.length), j < k →
          Disjoint pools.val[j] pools.val[k] := by
  intro n
  induction n with
  | zero =>
    intro i hn _ j hj hij
    omega
  | succ m ih =>
    intro i hn h j hj hij
    have hi : i.val < pools.val.length := by omega
    have hmax : pools.val.length ≤ Usize.max := pools.property
    have hlt : i < Slice.len pools := (UScalar.lt_equiv _ _).2 (by simp [Slice.len]; omega)
    rw [server.config.pools_sound_loop] at h
    simp only [hlt, ↓reduceIte, index_ok pools i hi, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      cases b1 with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b2, -, h⟩ := bind_ok_inv h
        cases b2
        case true => simp at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize).val = 1 := rfl
        rw [hi2, bind_ok] at h
        rcases Nat.lt_or_eq_of_le hij with hlt' | heq
        · exact ih i2 (by omega) h j hj (by omega)
        · subst heq
          refine ⟨pool_sound_ok _ hb, fun k hk hjk => ?_⟩
          unfold server.config.overlaps_later at hb1
          obtain ⟨j1, hj1, hj1v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          rw [hj1, bind_ok] at hb1
          exact overlaps_later_loop_ok pools i hi _ j1 rfl hb1 k hk (by omega)

/-- `pools_sound`: every pool sound, no two overlapping. -/
theorem pools_sound_ok (pools : Slice server.config.Pool)
    (h : server.config.pools_sound pools = ok true) :
    (∀ j (hj : j < pools.val.length), PoolOk pools.val[j]) ∧
      ∀ j k (hj : j < pools.val.length) (hk : k < pools.val.length), j < k →
        Disjoint pools.val[j] pools.val[k] := by
  have := pools_sound_loop_ok pools _ 0#usize rfl h
  exact ⟨fun j hj => (this j hj (by simp)).1, fun j k hj hk hjk => (this j hj (by simp)).2 k hk hjk⟩

/-! ## The whole configuration -/

/-- What `settings_sound` checks. -/
structure SettingsOk (c : server.config.Config) : Prop where
  defaultLease : server.config.lease_sound c.default_lease = ok true
  maximumLease : server.config.lease_sound c.maximum_lease = ok true
  leaseOrder : dur_le c.default_lease c.maximum_lease = ok true
  offerHold : c.offer_hold_ms.val ≤ 2 ^ 62
  clientIdMax : c.client_id_bytes_max.val ≤ 255
  keepalive : 7200 ≤ c.host.keepalive_interval_seconds.val
  probation : ∀ p, c.decline_probation_s = some p → p.val ≤ 2 ^ 62

theorem settings_sound_ok (c : server.config.Config)
    (h : server.config.settings_sound c = ok true) : SettingsOk c := by
  unfold server.config.settings_sound at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  cases b1 with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  cases b2 with
  | false => simp at h
  | true =>
  simp only [↓reduceIte, DhcpEngineClient.limit_eq, bind_ok] at h
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  split_ifs at h with h1 h2 h3
  · simp at h
  · simp at h
  · simp at h
  · refine {
      defaultLease := hb, maximumLease := hb1, leaseOrder := hb2,
      offerHold := ?_, clientIdMax := ?_, keepalive := ?_, probation := ?_ }
    · have := val_le_of_not_lt h1; omega
    · have := val_le_of_not_lt h2; simpa using this
    · have := val_le_of_not_lt h3; simpa using this
    · intro p hp
      rw [hp] at h
      simp only [Result.ok.injEq, decide_eq_true_eq] at h
      have := (UScalar.le_equiv _ _).1 h; omega

/-- `config::sound` checked the pools and the settings. -/
theorem sound_parts (c : server.config.Config) (h : server.config.sound c = ok true) :
    server.config.pools_sound c.pools = ok true ∧ server.config.settings_sound c = ok true := by
  unfold server.config.sound at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
    cases b1 with
    | false => simp at h
    | true => exact ⟨hb, hb1⟩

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
