import DhcpEngine.Record.Server.View
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Server.Table.SameKind
import DhcpEngine.Effect.Server.Table.SameOctets

/-! # `table::same_key`, the one place proofs read it

`same_key a b` compares two identities the server keeps (RFC 2131 section
4.2, RFC 2132 section 9.14: identities are opaque, compared octet for
octet). `same_key_eq`: on keys of at most 255 octets (every key a row
holds, `KEY_BYTES_MAX`), it answers whether the spec's readings `keyOf`
are equal.

Form: straight-line (one outcome). `same_key_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

theorem oct_inj {x y : U8} (h : oct x = oct y) : x = y := DhcpEngineClient.ofU8_inj h

theorem octs_inj {a b : List U8} (h : octs a = octs b) : a = b :=
  (DhcpEngineClient.ofBytes_eq_iff a b).1 h

/-- The first `n ≤ 255` octets of a key's array, as a slice. -/
theorem key_prefix (k : server.Key) (hk : k.length.val ≤ 255) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } = ok s ∧
      s.val = k.octets.val.take k.length.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have hl : k.octets.to_slice.val.length = 255 := by simp [Array.to_slice]
  obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k.length }
      k.octets.to_slice (by simp only [Slice.length, hl]; exact hk))
  refine ⟨s, hs, ?_⟩
  rw [hsv]
  simp [Array.to_slice]

theorem take_length_key (k : server.Key) (hk : k.length.val ≤ 255) :
    (k.octets.val.take k.length.val).length = k.length.val := by
  simp [hk]

theorem octs_eq_iff (a b : List U8) : octs a = octs b ↔ a = b :=
  DhcpEngineClient.ofBytes_eq_iff a b

/-- The effect lemma of `table::same_key`: on keys of at most 255 octets, the
equality of the spec's readings. -/
theorem same_key_eq (a b : server.Key) (ha : a.length.val ≤ 255) (hb : b.length.val ≤ 255) :
    server.table.same_key a b = ok (decide (keyOf a = keyOf b)) := by
  obtain ⟨sa, hsa, hsav⟩ := key_prefix a ha
  obtain ⟨sb, hsb, hsbv⟩ := key_prefix b hb
  have hlen : a.octets.val.take a.length.val = b.octets.val.take b.length.val →
      a.length = b.length := by
    intro h
    have := congrArg List.length h
    rw [take_length_key a ha, take_length_key b hb] at this
    exact UScalar.eq_of_val_eq this
  -- the octet comparison, once kinds and 'htype' agree
  have hcmp : ∀ (P : Prop) [Decidable P],
      (P ↔ a.octets.val.take a.length.val = b.octets.val.take b.length.val) →
      (if (a.length != b.length) = true then ok false else do
        let s ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a.octets { «end» := a.length }
        let s1 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b.octets { «end» := b.length }
        server.table.same_octets s s1) = ok (decide P) := by
    intro P _ hP
    by_cases hl : a.length = b.length
    · have hne : (a.length != b.length) = false := by simp [hl]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hsa, hsb, bind_ok, same_octets_eq, hsav,
        hsbv]
      exact congrArg ok (decide_eq_decide.2 hP.symm)
    · have hne : (a.length != b.length) = true := by simpa using hl
      simp only [hne, ↓reduceIte]
      exact congrArg ok (decide_eq_false (fun h => hl (hlen (hP.1 h)))).symm
  unfold server.table.same_key
  cases hka : a.kind <;> cases hkb : b.kind <;>
    simp only [same_kind_eq, sameKind, bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.false_and]
  · exact hcmp _ (by simp only [keyOf, hka, hkb, Dhcp.ClientKey.clientId.injEq, octs_eq_iff])
  · simp [keyOf, hka, hkb]
  · simp [keyOf, hka, hkb]
  · by_cases ht : a.htype = b.htype
    · have hne : (a.htype != b.htype) = false := by simp [ht]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hcmp _ (by simp only [keyOf, hka, hkb, Dhcp.ClientKey.hw.injEq, octs_eq_iff, ht,
        true_and])
    · have hne : (a.htype != b.htype) = true := by simpa using ht
      simp only [hne, ↓reduceIte]
      refine congrArg ok (decide_eq_false (fun h => ht ?_)).symm
      simp only [keyOf, hka, hkb, Dhcp.ClientKey.hw.injEq] at h
      exact oct_inj h.1

end DhcpServerEffect
