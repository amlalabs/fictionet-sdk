import DhcpEngine.Record.Server.View
import DhcpEngine.Effect.Server.Config.Addresses
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::pool_addresses`, the one place proofs read it

`pool_addresses pools`: the number of addresses the pools lease, at most
`ADDRESSES` (`poolCount`).

Form: a loop with one outcome. `pool_addresses_spec` (through
`pool_addresses_loop_spec`) states its answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- A computation that returns `t` with `Q t`, followed by one that
returns `r` with `P r` from every such `t`. -/
private theorem bind_ex {α β : Type} {X : Result α} {f : α → Result β} {P : β → Prop}
    {Q : α → Prop} (hX : ∃ t, X = ok t ∧ Q t) (hf : ∀ t, Q t → ∃ r, f t = ok r ∧ P r) :
    ∃ r, (X >>= f) = ok r ∧ P r := by
  obtain ⟨t, rfl, hq⟩ := hX
  obtain ⟨r, hr, hp⟩ := hf t hq
  exact ⟨r, by simp [hr], hp⟩

/-- One pool's addresses added to `total`. -/
private theorem pool_step (p : server.config.Pool) (total : U64) (ht : total.val < 2 ^ 32) :
    ∃ t1 : U64, (if p.first ≤ p.last then do
          let i2 ← p.last - p.first
          let i3 ← lift (UScalar.cast .U64 i2)
          let i4 ← i3 + 1#u64
          total + i4
        else ok total) = ok t1 ∧ t1.val = total.val + (p.last.val + 1 - p.first.val) := by
    by_cases hle : p.first ≤ p.last
    · have hle' : p.first.val ≤ p.last.val := (UScalar.le_equiv _ _).1 hle
      simp only [hle, ↓reduceIte]
      obtain ⟨d, hd, hdv⟩ := ok_of_spec
        (U32.sub_spec (x := p.last) (y := p.first) (by scalar_tac))
      rw [hd, bind_ok]
      simp only [lift, bind_ok]
      have hdv' : d.val = p.last.val - p.first.val := hdv.1
      have hcast : (UScalar.cast .U64 d : U64).val = d.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have := d.hBounds
        simp [UScalarTy.numBits] at this ⊢
        omega
      obtain ⟨e, he, hev⟩ := ok_of_spec
        (U64.add_spec (x := UScalar.cast .U64 d) (y := 1#u64) (by
          have := d.hBounds; scalar_tac))
      rw [he, bind_ok]
      have hev' : e.val = d.val + 1 := by simpa [hcast] using hev
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec
        (U64.add_spec (x := total) (y := e) (by
          have := d.hBounds; scalar_tac))
      refine ⟨t1, ht1, ?_⟩
      have : t1.val = total.val + e.val := by simpa using ht1v
      omega
    · have hle' : ¬ p.first.val ≤ p.last.val := fun h => hle ((UScalar.le_equiv _ _).2 h)
      simp only [hle, ↓reduceIte]
      exact ⟨total, rfl, by omega⟩

private theorem pool_addresses_loop_spec (pools : Slice server.config.Pool) :
    ∀ k (total : U64) (i : Usize), pools.val.length - i.val = k → i.val ≤ pools.val.length →
      total.val < 2 ^ 32 →
      ∃ r : U64, server.config.pool_addresses_loop pools total i = ok r ∧
        r.val = min (total.val + ((pools.val.drop i.val).map
          (fun p => p.last.val + 1 - p.first.val)).sum) (2 ^ 32) := by
  intro k
  induction k with
  | zero =>
    intro total i hk hi ht
    rw [server.config.pool_addresses_loop]
    have hnot : ¬ (i < Slice.len pools) := fun h => by have := (len_lt pools i).1 h; omega
    simp only [hnot, ↓reduceIte]
    refine ⟨total, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
    omega
  | succ k ih =>
    intro total i hk hi ht
    have hlt : i.val < pools.val.length := by omega
    rw [server.config.pool_addresses_loop]
    simp only [(len_lt pools i).2 hlt, ↓reduceIte]
    rw [index_ok pools i hlt, bind_ok, List.drop_eq_getElem_cons hlt]
    apply bind_ex (pool_step pools.val[i.val] total ht)
    intro t1 ht1v
    by_cases hbig : t1 ≥ server.config.ADDRESSES
    · have hbig' : 4294967296 ≤ t1.val := by
        have := (UScalar.le_equiv _ _).1 hbig; rw [ADDRESSES_val] at this; exact this
      simp only [hbig, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [ADDRESSES_val]
      omega
    · have hbig' : t1.val < 4294967296 := by
        have : ¬ server.config.ADDRESSES.val ≤ t1.val := fun h => hbig ((UScalar.le_equiv _ _).2 h)
        rw [ADDRESSES_val] at this
        omega
      simp only [hbig, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := next i (by have := pools.property; omega)
      rw [hi2, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih t1 i2 (by omega) (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hi2v, ht1v]
      simp only [List.map_cons, List.sum_cons]
      congr 1
      omega

/-- The effect lemma of `config::pool_addresses`: `poolCount`. -/
theorem pool_addresses_spec (pools : Slice server.config.Pool) :
    ∃ r : U64, server.config.pool_addresses pools = ok r ∧ r.val = poolCount pools.val := by
  obtain ⟨r, hr, hrv⟩ := pool_addresses_loop_spec pools _ 0#u64 0#usize rfl (by simp) (by simp)
  exact ⟨r, hr, by rw [hrv]; simp [poolCount]⟩

end DhcpServerEffect
