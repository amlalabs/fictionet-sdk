import DhcpEngine.Effect.Server.Config.Octets
import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::span_is_key`, the one place proofs read it

`span_is_key arena span key`: the configured identity (`span`, read from
the arena) is the client's key: the same kind, the same 'htype' for a
hardware key, the same octets.

Form: straight-line (one outcome). `span_is_key_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::span_is_key`, for a span inside the arena and
a key of at most 255 octets. -/
theorem span_is_key_eq (arena : Slice U8) (sp : server.config.KeySpan) (k : server.Key)
    (hin : sp.octets.start.val + sp.octets.length.val ≤ arena.val.length) (hk : k.length.val ≤ 255)
        :
    server.table.span_is_key arena sp k = ok (keySpanOf arena.val sp == keyOf k) := by
  obtain ⟨s, hs, hsv⟩ := octets_eq arena sp.octets hin
  have hkl : k.octets.val.length = 255 := by simp
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k.length }
      k.octets.to_slice (by change k.length.val ≤ k.octets.to_slice.val.length; simp; omega))
  have hs1t : s1.val = k.octets.val.take k.length.val := by
    rw [hs1v.1]; simp [List.slice, Array.to_slice]
  have hsame : ∀ (x : Result Bool), x = server.table.same_octets s s1 →
      x = ok (decide ((arena.val.drop sp.octets.start.val).take sp.octets.length.val =
        k.octets.val.take k.length.val)) := by
    intro x hx; rw [hx, same_octets_eq, hsv, hs1t]
  have hocts : ∀ l l' : List U8, (octs l = octs l') ↔ l = l' :=
    fun l l' => ⟨octs_inj, fun h => h ▸ rfl⟩
  unfold server.table.span_is_key
  cases hsk : sp.kind <;> cases hkk : k.kind
  · simp only [same_kind_eq, sameKind, bind_ok, ↓reduceIte, Bool.false_and, Bool.false_eq_true, hs,
      Array.index_SliceIndexRangeToUsizeSlice, hs1]
    rw [hsame _ rfl]
    simp only [keySpanOf, keyOf, hsk, hkk, spanOf]
    rw [Result.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Dhcp.ClientKey.clientId.injEq, hocts]
    exact decide_eq_true_iff
  · simp [same_kind_eq, sameKind, keySpanOf, keyOf, hsk, hkk]
  · simp [same_kind_eq, sameKind, keySpanOf, keyOf, hsk, hkk]
  · simp only [same_kind_eq, sameKind, bind_ok, ↓reduceIte, Bool.true_and]
    by_cases hh : sp.htype = k.htype
    · have hne : (sp.htype != k.htype) = false := by simp [hh]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hs, bind_ok,
        Array.index_SliceIndexRangeToUsizeSlice, hs1]
      rw [hsame _ rfl]
      simp only [keySpanOf, keyOf, hsk, hkk, spanOf, hh]
      rw [Result.ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Dhcp.ClientKey.hw.injEq, true_and,
        hocts]
      exact decide_eq_true_iff
    · have hne : (sp.htype != k.htype) = true := by simp [hh]
      simp only [hne, ↓reduceIte]
      have : oct sp.htype ≠ oct k.htype := fun h => hh (oct_inj h)
      simp [keySpanOf, keyOf, hsk, hkk, this]

end DhcpServerEffect
