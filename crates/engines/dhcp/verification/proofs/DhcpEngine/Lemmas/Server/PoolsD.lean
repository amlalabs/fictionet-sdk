import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Lemmas.Server.MaskR
import DhcpEngine.Effect.Server.Config.PoolOf

/-! # The pools of a sound configuration

`pool_of` finds the pool `poolAt` names (the spec's `subnetOf` pool); an address on pool row
`p` has `poolAt` row `p` (`poolAt_of_on`), and a subnet number names its row
(`networkOf_inj`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerReplyCfg DhcpServerMaskR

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

/-! ## Pools of a sound configuration -/

/-- The subnet number of pool row `i` names that row. -/
theorem networkOf_inj {c : server.config.Config} (h : CfgOk c)
    (i j : Usize) (hi : i.val < c.pools.val.length) (hj : j.val < c.pools.val.length)
    (he : (networkOf c.pools.val i).getD 0 = (networkOf c.pools.val j).getD 0) : i = j := by
  simp only [networkOf, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some] at he
  exact UScalar.eq_of_val_eq (h.network_inj hi hj (ip_inj he))

/-! ## `pool_of` and `poolAt` -/

/-- `on_pool`: the address under the pool's mask is its subnet number. -/
theorem on_pool_spec (p : server.config.PoolRow) (a : U32) :
    server.config.on_pool p a = ok (decide ((a &&& p.mask) = p.network)) :=
  DhcpServerEffect.on_pool_eq p a

theorem onPool_ip (p : server.config.PoolRow) (a : U32) :
    ((ip a &&& ip p.mask) == ip p.network) = decide ((a &&& p.mask) = p.network) := by
  rw [← ip_and, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ip_eq_iff]

theorem poolAt_eq (pools : List server.config.PoolRow) (a : U32) :
    poolAt pools (ip a) = pools.find? (fun p => decide ((a &&& p.mask) = p.network)) := by
  unfold poolAt
  congr 1
  funext p
  exact onPool_ip p a

/-- `pool_of` finds the pool `poolAt` names. -/
theorem pool_of_spec (pools : Slice server.config.PoolRow) (a : U32) :
    ∃ r, server.config.pool_of pools a = ok r ∧
      (r.bind fun j => pools.val[j.val]?) = poolAt pools.val (ip a) ∧
      ∀ j, r = some j → j.val < pools.val.length := by
  obtain ⟨r, hr, hf⟩ := DhcpServerEffect.pool_of_ok pools a
  refine ⟨r, hr, hf.find.trans (poolAt_eq pools.val a).symm, fun j hj => ?_⟩
  subst hj
  exact hf.lt

/-- An address on pool row `p` of a sound configuration has `poolAt` row
`p`: no earlier pool holds it. -/
theorem poolAt_of_on {c : server.config.Config} (h : CfgOk c)
    (p : Nat) (hp : p < c.pools.val.length) (a : U32)
    (hon : (a &&& c.pools.val[p].mask) = c.pools.val[p].network) :
    poolAt c.pools.val (ip a) = some c.pools.val[p] := by
  rw [poolAt_eq, List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hon, p, hp, ⟨rfl, fun j hj => ?_⟩⟩
  have hne : (a &&& c.pools.val[j].mask) ≠ c.pools.val[j].network := by
    intro hj'
    have := on_one_pool h (by omega) hp hj' hon
    omega
  simpa using hne

/-- The subnet number of an address on pool row `p`. -/
theorem subnetOf_of_on {c : server.config.Config} (h : CfgOk c)
    (p : Nat) (hp : p < c.pools.val.length) (a : U32)
    (hon : (a &&& c.pools.val[p].mask) = c.pools.val[p].network) :
    subnetOf c.pools.val (ip a) = ip c.pools.val[p].network := by
  simp [subnetOf, poolAt_of_on h p hp a hon]

end DhcpServerPoolsD
