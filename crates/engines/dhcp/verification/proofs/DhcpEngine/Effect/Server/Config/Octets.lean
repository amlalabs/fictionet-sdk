import DhcpEngine.Lemmas.Server.Lib

/-! # `config::octets`, the one place proofs read it

`octets arena span`: the octets of the span, read from the arena.

Form: straight-line (one outcome). `octets_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::octets`: a span inside the arena reads its
octets. -/
theorem octets_eq (arena : Slice U8) (sp : server.config.Span)
    (h : sp.start.val + sp.length.val ≤ arena.val.length) :
    ∃ s, server.config.octets arena sp = ok s ∧
      s.val = (arena.val.drop sp.start.val).take sp.length.val := by
  unfold server.config.octets
  have hmax : arena.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := sp.start) (y := sp.length)
    (by omega))
  rw [hi, bind_ok]
  obtain ⟨s, hs, hsv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sp.start, «end» := i }
      arena (by change sp.start.val ≤ i.val; omega) (by change i.val ≤ arena.val.length; omega))
  refine ⟨s, hs, ?_⟩
  rw [hsv.1]
  simp only [List.slice, hiv]
  congr 1
  omega

end DhcpServerEffect
