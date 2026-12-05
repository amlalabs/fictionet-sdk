import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Effect.Server.Config.Contiguous
import DhcpEngine.Effect.Server.Config.LeaseSound
import DhcpEngine.Effect.Server.Config.PoolOf
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.SettingsSound
import DhcpEngine.Effect.Server.Config.Sound

/-! # The server's pools, as `config::sound` leaves them

`Server::new` runs only on a configuration `config::sound` accepts
(`Inv.sound`). These lemmas read what that test gives the receive path:

* the default and the maximum lease are never zero seconds
  (`lease_sound`);
* no two pools have one subnet number, and no address is on two pools
  (`pools_sound`: each mask contiguous, each subnet number under its mask,
  no two pools `overlap`);
* `pool_of` finds the pool `poolAt` names (the spec's `subnetOf` pool), and
  an address on pool row `p` has `poolAt` row `p`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

namespace DhcpServerPoolsD

/-! ## Addresses -/

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hmax
  simpa [UScalarTy.numBits] using this

theorem ip_toNat (x : U32) : (ip x).toNat = x.val := by
  simp only [ip, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (u32_lt x)

theorem ip_inj {x y : U32} (h : ip x = ip y) : x = y := by
  apply UScalar.eq_of_val_eq
  rw [← ip_toNat x, ← ip_toNat y, h]

theorem ip_eq_iff (x y : U32) : ip x = ip y ↔ x = y :=
  ⟨ip_inj, fun h => h ▸ rfl⟩

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {t : β}
    (h : (x >>= f) = ok t) : ∃ a, x = ok a ∧ f a = ok t := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp [vis_not_ok] at h
  | div => simp at h

theorem len_lt {T : Type} (s : Slice T) (i : Usize) : i < Slice.len s ↔ i.val < s.val.length := by
  show i.val < (Slice.len s).val ↔ _
  rw [Slice.len_val]

theorem ip_zero : ip 0#u32 = 0 := rfl

theorem ip_and (x y : U32) : ip (x &&& y) = ip x &&& ip y := by
  apply UInt32.toNat.inj
  rw [ip_toNat, UInt32.toNat_and, ip_toNat, ip_toNat, UScalar.val_and]

/-! ## Contiguous masks -/

theorem and_div_two (a b : Nat) : (a &&& b) / 2 = a / 2 &&& b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two, Nat.testBit_and]

/-- `n &&& (n + 1)` is zero only below a power of two. -/
theorem and_succ_eq_zero : ∀ n : Nat, n &&& (n + 1) = 0 → ∃ k, n = 2 ^ k - 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    have hd := and_div_two n (n + 1)
    rw [h] at hd
    rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
    · have e1 : n / 2 = q := by omega
      have e2 : (n + 1) / 2 = q := by omega
      rw [e1, e2, Nat.and_self] at hd
      exact ⟨0, by omega⟩
    · have e1 : n / 2 = q := by omega
      have e2 : (n + 1) / 2 = q + 1 := by omega
      rw [e1, e2] at hd
      obtain ⟨k, hk⟩ := ih q (by omega) hd.symm
      refine ⟨k + 1, ?_⟩
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

/-- A mask `contiguous` accepts is ones from some bit `k` up to bit 31. -/
theorem contiguous_bits (m : U32) (h : server.config.contiguous m = ok true) :
    ∃ k, ∀ i, m.val.testBit i = (decide (i < 32) && !decide (i < k)) := by
  simp only [DhcpServerEffect.contiguous_eq, Result.ok.injEq, decide_eq_true_eq] at h
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, core.num.U32.wrapping_add_val_eq] at hv
  have hone : (1#u32).val = 1 := by simp
  have hzero : (0#u32).val = 0 := by simp
  have hsize : UScalar.size UScalarTy.U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
  rw [hone, hzero, hsize] at hv
  have hpow : ∃ k, (~~~ m).val = 2 ^ k - 1 := by
    by_cases hall : (~~~ m).val + 1 = 2 ^ 32
    · exact ⟨32, by omega⟩
    · have hlt := u32_lt (~~~ m)
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      exact and_succ_eq_zero _ hv
  obtain ⟨k, hk⟩ := hpow
  refine ⟨k, fun i => ?_⟩
  have hmb : m.bv = ~~~ (~~~ m).bv := by simp
  have ht : m.val.testBit i = m.bv.getLsbD i := by
    rw [BitVec.getLsbD, UScalar.bv_toNat]
  rw [ht, hmb, BitVec.getLsbD_not, BitVec.getLsbD, UScalar.bv_toNat, hk,
    Nat.testBit_two_pow_sub_one]

/-! ## `config::sound` -/

theorem sound_pools {c : server.config.Config} (h : server.config.sound c = ok true) :
    server.config.pools_sound c.pools = ok true :=
  ((DhcpServerEffect.sound_true c).1 h).pools

theorem sound_settings {c : server.config.Config} (h : server.config.sound c = ok true) :
    server.config.settings_sound c = ok true :=
  ((DhcpServerEffect.sound_true c).1 h).settings

/-- A lease `lease_sound` accepts is not zero seconds. -/
theorem lease_sound_ne {d : Duration} (h : server.config.lease_sound d = ok true) :
    d ≠ .Seconds 0#u32 := by
  rw [DhcpServerEffect.lease_sound_eq, ok.injEq] at h
  exact DhcpServerEffect.leaseOk_ne_zero h

/-- The default and the maximum lease `config::sound` accepts. -/
theorem sound_leases {c : server.config.Config} (h : server.config.sound c = ok true) :
    c.default_lease ≠ .Seconds 0#u32 ∧ c.maximum_lease ≠ .Seconds 0#u32 := by
  have r := (DhcpServerEffect.settings_sound_true c).1 (sound_settings h)
  exact ⟨lease_sound_ne r.defaultLease, lease_sound_ne r.maximumLease⟩

/-- What `config::sound` gives of each pool and each pair of pools. -/
theorem sound_pool {c : server.config.Config} (h : server.config.sound c = ok true)
    (l : Nat) (hl : l < c.pools.val.length) :
    server.config.pool_sound c.pools.val[l] = ok true ∧
    ∀ l', l < l' → (hl' : l' < c.pools.val.length) →
      server.config.overlap c.pools.val[l] c.pools.val[l'] = ok false := by
  obtain ⟨h1, h2⟩ := DhcpServerEffect.pools_sound_rows (sound_pools h) l hl
  exact ⟨h1, fun l' hll' hl' => h2 l' hl' hll'⟩

/-- A pool `pool_sound` accepts: a contiguous mask, its subnet number under
it. -/
theorem pool_sound_parts {p : server.config.Pool} (h : server.config.pool_sound p = ok true) :
    server.config.contiguous p.mask = ok true ∧ (p.network &&& p.mask) = p.network :=
  ⟨((DhcpServerEffect.pool_sound_true p).1 h).contiguous,
    ((DhcpServerEffect.pool_sound_true p).1 h).network⟩

theorem overlap_false {a b : server.config.Pool} (h : server.config.overlap a b = ok false) :
    (a.network &&& b.mask) ≠ b.network ∧ (b.network &&& a.mask) ≠ a.network :=
  DhcpServerEffect.overlap_false h

/-- Two pools `overlap` does not join have no address in common. -/
theorem not_on_both {a b : server.config.Pool} (ha : server.config.pool_sound a = ok true)
    (hb : server.config.pool_sound b = ok true) (hov : server.config.overlap a b = ok false)
    (x : U32) (hxa : (x &&& a.mask) = a.network) (hxb : (x &&& b.mask) = b.network) : False := by
  obtain ⟨ka, hka⟩ := contiguous_bits a.mask (pool_sound_parts ha).1
  obtain ⟨kb, hkb⟩ := contiguous_bits b.mask (pool_sound_parts hb).1
  obtain ⟨h1, h2⟩ := overlap_false hov
  have va := congrArg UScalar.val hxa
  have vb := congrArg UScalar.val hxb
  rw [UScalar.val_and] at va vb
  rcases Nat.le_total ka kb with hk | hk
  · apply h1
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, ← va, ← vb]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases hb' : b.mask.val.testBit i
    · simp
    · have ha' : a.mask.val.testBit i = true := by
        rw [hkb] at hb'
        rw [hka]
        simp at hb' ⊢
        omega
      simp [ha']
  · apply h2
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, ← va, ← vb]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases ha' : a.mask.val.testBit i
    · simp
    · have hb' : b.mask.val.testBit i = true := by
        rw [hka] at ha'
        rw [hkb]
        simp at ha' ⊢
        omega
      simp [hb']

/-- No address is on two pools of a sound configuration. -/
theorem on_one_pool {c : server.config.Config} (h : server.config.sound c = ok true)
    (i j : Nat) (hi : i < c.pools.val.length) (hj : j < c.pools.val.length) (x : U32)
    (hxi : (x &&& c.pools.val[i].mask) = c.pools.val[i].network)
    (hxj : (x &&& c.pools.val[j].mask) = c.pools.val[j].network) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · obtain ⟨hsi, hov⟩ := sound_pool h i hi
    exact (not_on_both hsi (sound_pool h j hj).1 (hov j hij hj) x hxi hxj).elim
  · exact hij
  · obtain ⟨hsj, hov⟩ := sound_pool h j hj
    exact (not_on_both hsj (sound_pool h i hi).1 (hov i hij hi) x hxj hxi).elim

/-- No two pools of a sound configuration have one subnet number. -/
theorem network_inj {c : server.config.Config} (h : server.config.sound c = ok true)
    (i j : Nat) (hi : i < c.pools.val.length) (hj : j < c.pools.val.length)
    (he : c.pools.val[i].network = c.pools.val[j].network) : i = j := by
  apply on_one_pool h i j hi hj c.pools.val[i].network
  · exact (pool_sound_parts (sound_pool h i hi).1).2
  · rw [he]; exact (pool_sound_parts (sound_pool h j hj).1).2

/-- The subnet number of pool row `i` names that row. -/
theorem networkOf_inj {c : server.config.Config} (h : server.config.sound c = ok true)
    (i j : Usize) (hi : i.val < c.pools.val.length) (hj : j.val < c.pools.val.length)
    (he : (networkOf c.pools.val i).getD 0 = (networkOf c.pools.val j).getD 0) : i = j := by
  simp only [networkOf, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some] at he
  exact UScalar.eq_of_val_eq (network_inj h i.val j.val hi hj (ip_inj he))

/-! ## `pool_of` and `poolAt` -/

/-- `on_pool`: the address under the pool's mask is its subnet number. -/
theorem on_pool_spec (p : server.config.Pool) (a : U32) :
    server.config.on_pool p a = ok (decide ((a &&& p.mask) = p.network)) :=
  DhcpServerEffect.on_pool_eq p a

theorem onPool_ip (p : server.config.Pool) (a : U32) :
    ((ip a &&& ip p.mask) == ip p.network) = decide ((a &&& p.mask) = p.network) := by
  rw [← ip_and, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ip_eq_iff]

theorem poolAt_eq (pools : List server.config.Pool) (a : U32) :
    poolAt pools (ip a) = pools.find? (fun p => decide ((a &&& p.mask) = p.network)) := by
  unfold poolAt
  congr 1
  funext p
  exact onPool_ip p a

/-- `pool_of` finds the pool `poolAt` names. -/
theorem pool_of_spec (pools : Slice server.config.Pool) (a : U32) :
    ∃ r, server.config.pool_of pools a = ok r ∧
      (r.bind fun j => pools.val[j.val]?) = poolAt pools.val (ip a) ∧
      ∀ j, r = some j → j.val < pools.val.length := by
  obtain ⟨r, hr, hf⟩ := DhcpServerEffect.pool_of_ok pools a
  refine ⟨r, hr, hf.find.trans (poolAt_eq pools.val a).symm, fun j hj => ?_⟩
  subst hj
  exact hf.lt

/-- An address on pool row `p` of a sound configuration has `poolAt` row
`p`: no earlier pool holds it. -/
theorem poolAt_of_on {c : server.config.Config} (h : server.config.sound c = ok true)
    (p : Nat) (hp : p < c.pools.val.length) (a : U32)
    (hon : (a &&& c.pools.val[p].mask) = c.pools.val[p].network) :
    poolAt c.pools.val (ip a) = some c.pools.val[p] := by
  rw [poolAt_eq, List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hon, p, hp, ⟨rfl, fun j hj => ?_⟩⟩
  have hne : (a &&& c.pools.val[j].mask) ≠ c.pools.val[j].network := by
    intro hj'
    have := on_one_pool h j p (by omega) hp a hj' hon
    omega
  simpa using hne

/-- The subnet number of an address on pool row `p`. -/
theorem subnetOf_of_on {c : server.config.Config} (h : server.config.sound c = ok true)
    (p : Nat) (hp : p < c.pools.val.length) (a : U32)
    (hon : (a &&& c.pools.val[p].mask) = c.pools.val[p].network) :
    subnetOf c.pools.val (ip a) = ip c.pools.val[p].network := by
  simp [subnetOf, poolAt_of_on h p hp a hon]

end DhcpServerPoolsD
