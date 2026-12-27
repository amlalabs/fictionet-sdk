import DhcpEngine.Effect.Server.Config.Overlap
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::overlaps_later`, the one place proofs read it

`overlaps_later pools i`: some pool after row `i` overlaps pool `i`
(`overlap`).

Form: straight-line (one outcome). `overlaps_later_eq` is its equation
lemma; `overlaps_later_false` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::overlaps_later`, for a row of the pools. -/
theorem overlaps_later_eq (pools : Slice server.config.Pool) (i : Usize)
    (hi : i.val < pools.val.length) :
    server.config.overlaps_later pools i =
      ok ((pools.val.drop (i.val + 1)).any fun q =>
        decide (pools.val[i.val].network &&& q.mask = q.network) ||
          decide (q.network &&& pools.val[i.val].mask = pools.val[i.val].network)) := by
  have hmax := pools.property
  unfold server.config.overlaps_later
  obtain ⟨z, hz, hzv⟩ := next i (by omega)
  rw [hz, bind_ok]
  have h := any_loop pools.val pools.property (fun q =>
      decide (pools.val[i.val].network &&& q.mask = q.network) ||
        decide (q.network &&& pools.val[i.val].mask = pools.val[i.val].network))
    (server.config.overlaps_later_loop pools i)
    (by
      intro j z' hj hz'
      rw [server.config.overlaps_later_loop]
      simp only [(len_lt pools j).2 hj, ↓reduceIte, index_ok pools i hi, index_ok pools j hj,
        bind_ok, overlap_eq, hz'])
    (by
      intro j hj
      have hn : ¬ j < Slice.len pools := fun h => by have := (len_lt pools j).1 h; omega
      rw [server.config.overlaps_later_loop]
      simp only [hn, ↓reduceIte])
    z
  rw [h, hzv]

/-- No pool after row `i` overlaps pool `i` when `overlaps_later` answers false. -/
theorem overlaps_later_false {pools : Slice server.config.Pool} {i : Usize}
    (hi : i.val < pools.val.length) (h : server.config.overlaps_later pools i = ok false)
    (k : Nat) (hk : k < pools.val.length) (hik : i.val < k) :
    server.config.overlap pools.val[i.val] pools.val[k] = ok false := by
  rw [overlaps_later_eq pools i hi, ok.injEq, List.any_eq_false] at h
  have hik' : i.val + 1 ≤ k := hik
  have hmem : pools.val[k] ∈ pools.val.drop (i.val + 1) := by
    rw [List.mem_iff_getElem]
    refine ⟨k - (i.val + 1), by simp only [List.length_drop]; omega, ?_⟩
    simp only [List.getElem_drop, Nat.add_sub_cancel' hik']
  have := h _ hmem
  rw [overlap_eq]
  simpa using this

end DhcpServerEffect
