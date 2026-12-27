import DhcpEngine.Effect.Server.Select.Or

/-! # `select::subnet_pick`, the one place proofs read it

`subnet_pick config pool code`: the first parameter of `code` for `pool`'s
subnet, else for the subnet mask (option 1) the pool's own (`address_octets`).

Form: straight-line (one outcome). `subnet_pick_eq` is its equation lemma,
through `subnet_pick_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerSelect

theorem subnet_pick_loop_eq (c : server.config.Config) (pool : Usize) (code : U8)
    (hp : pool.val < c.pools.val.length) (a : Array U8 4#usize)
    (ha : server.select.address_octets c.pools.val[pool.val].mask = ok a) :
    ∀ n (i : Usize), c.subnets.val.length - i.val = n → i.val ≤ c.subnets.val.length →
      server.select.subnet_pick_loop c.pools c.subnets pool code i =
        ok (orPick (firstPick (c.subnets.val.drop i.val)
          (fun r => r.pool == pool && r.code == code) (·.value))
          (if code = 1#u8 then .Default 4#usize a else .Nothing)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hn' : ¬ i < Slice.len c.subnets := fun h => by have := (len_lt c.subnets i).1 h; omega
    rw [server.select.subnet_pick_loop]
    simp only [hn', ↓reduceIte, index_ok c.pools pool hp, bind_ok, ha]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
    split <;> rfl
  | succ n ih =>
    intro i hn hle
    have hi : i.val < c.subnets.val.length := by omega
    rw [server.select.subnet_pick_loop]
    simp only [(len_lt c.subnets i).2 hi, ↓reduceIte, index_ok c.subnets i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    by_cases hc : (c.subnets.val[i.val].pool == pool && c.subnets.val[i.val].code == code) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc, orPick]
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := next i (by have := c.subnets.property; omega)
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]

/-- The effect lemma of `select::subnet_pick`. -/
theorem subnet_pick_eq (c : server.config.Config) (pool : Usize) (code : U8)
    (hp : pool.val < c.pools.val.length) (a : Array U8 4#usize)
    (ha : server.select.address_octets c.pools.val[pool.val].mask = ok a) :
    server.select.subnet_pick c pool code =
      ok (orPick (firstPick c.subnets.val (fun r => r.pool == pool && r.code == code) (·.value))
        (if code = 1#u8 then .Default 4#usize a else .Nothing)) := by
  unfold server.select.subnet_pick
  rw [subnet_pick_loop_eq c pool code hp a ha _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
