import DhcpEngine.Effect.Server.Config.OverlapsLater
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::pools_sound`, the one place proofs read it

`pools_sound pools`: every pool row is sound (`pool_sound`), no later pool
overlaps it (`overlaps_later`), and its server address is leased by no
pool (`leased`). `pools_sound_rows` reads it by row: every pool sound and
no two overlapping.

Form: a check answering a `Bool`. `pools_sound_true` is the iff for `true`
(`PoolsRow` per row); every other run answers `false`. `pools_sound_rows`
reads a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `pools_sound` checks of pool row `j`. -/
structure PoolsRow (pools : Slice server.config.Pool) (j : Nat) (hj : j < pools.val.length) :
    Prop where
  sound : server.config.pool_sound pools.val[j] = ok true
  alone : ∀ u : Usize, u.val = j → server.config.overlaps_later pools u = ok false
  free : server.config.leased pools pools.val[j].server_address = ok false

/-- The effect lemma of `config::pools_sound`. -/
theorem pools_sound_true (pools : Slice server.config.Pool) :
    server.config.pools_sound pools = ok true ↔
      ∀ j (hj : j < pools.val.length), PoolsRow pools j hj := by
  have h := all_loop pools.val.length pools.property (server.config.pools_sound_loop pools)
    (PoolsRow pools)
    (by
      intro i z hi hz
      rw [server.config.pools_sound_loop]
      simp only [(len_lt pools i).2 hi, ↓reduceIte, index_ok pools i hi, bind_ok, guard_true,
        guard_false, hz]
      constructor
      · rintro ⟨hs, ho, hl, hr⟩
        refine ⟨{ sound := hs, alone := fun u hu => ?_, free := hl }, hr⟩
        rw [show u = i from UScalar.eq_of_val_eq hu]
        exact ho
      · rintro ⟨row, hr⟩
        exact ⟨row.sound, row.alone i rfl, row.free, hr⟩)
    (by
      intro i hi
      have hn : ¬ i < Slice.len pools := fun h => by have := (len_lt pools i).1 h; omega
      rw [server.config.pools_sound_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  unfold server.config.pools_sound
  rw [h]
  exact ⟨fun hall j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall j hj⟩

/-- Sound pools by row: each `pool_sound`, and no later pool overlapping it. -/
theorem pools_sound_rows {pools : Slice server.config.Pool}
    (h : server.config.pools_sound pools = ok true) (j : Nat) (hj : j < pools.val.length) :
    server.config.pool_sound pools.val[j] = ok true ∧
      ∀ k (hk : k < pools.val.length), j < k →
        server.config.overlap pools.val[j] pools.val[k] = ok false := by
  have row := (pools_sound_true pools).1 h j hj
  refine ⟨row.sound, fun k hk hjk => ?_⟩
  obtain ⟨u, hu⟩ := usize_of pools j hj
  have ho := row.alone u hu
  subst hu
  exact overlaps_later_false hj ho k hk hjk

end DhcpServerEffect
