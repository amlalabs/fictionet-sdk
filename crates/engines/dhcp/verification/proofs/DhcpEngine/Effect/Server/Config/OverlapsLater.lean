import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Config.Overlap

/-! # `config::overlaps_later`, the one place proofs read it

`overlaps_later pools i`: the first pool after row `i` that overlaps it (`overlap`).

Form: `overlaps_later_find` says which row it answers. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether two pools share an address, as `overlap` tests it. -/
def overlapping (p q : server.config.PoolRow) : Bool :=
  decide (p.network &&& q.mask = q.network) || decide (q.network &&& p.mask = p.network)

/-- The effect lemma of `config::overlaps_later`, for a row of the pools. -/
theorem overlaps_later_find (pools : Slice server.config.PoolRow) (i : Usize)
    (hi : i.val < pools.val.length) :
    ∃ r, server.config.overlaps_later pools i = ok r ∧
      FirstAt pools.val (overlapping pools.val[i.val]) (i.val + 1) r := by
  have hmax := pools.property
  unfold server.config.overlaps_later
  obtain ⟨z, hz, hzv⟩ := next i (by omega)
  rw [hz, bind_ok, ← hzv]
  exact find_loop pools.val pools.property (overlapping pools.val[i.val])
    (server.config.overlaps_later_loop pools i)
    (by
      intro j z' hj hz'
      rw [server.config.overlaps_later_loop]
      simp only [(len_lt pools j).2 hj, ↓reduceIte, index_ok pools i hi, index_ok pools j hj,
        bind_ok, overlap_eq, hz']
      rfl)
    (by
      intro j hj
      have hn : ¬ j < Slice.len pools := fun h => by have := (len_lt pools j).1 h; omega
      rw [server.config.overlaps_later_loop]
      simp only [hn, ↓reduceIte])
    z

end DhcpServerEffect
