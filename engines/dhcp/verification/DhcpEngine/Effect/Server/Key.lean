import DhcpEngine.Effect.Server.Sound

/-! # Client identities: `same_key` is the spec's `ClientKey` equality

`table::same_key` compares two identities the server keeps (RFC 2131
section 4.2, RFC 2132 section 9.14: identities are opaque, compared octet
for octet). `same_key_eq`: on keys of at most 255 octets (every key a row
holds, `KEY_BYTES_MAX`), it answers whether the spec's readings `keyOf`
are equal. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerSound

namespace DhcpServerKey

theorem oct_inj {x y : U8} (h : oct x = oct y) : x = y := DhcpEngineClient.ofU8_inj h

theorem octs_inj {a b : List U8} (h : octs a = octs b) : a = b :=
  (DhcpEngineClient.ofBytes_eq_iff a b).1 h

theorem same_octets_loop_eq (a b : Slice U8) (hlen : a.val.length = b.val.length) :
    ∀ (n : Nat) (i : Usize), a.val.length - i.val = n → i.val ≤ a.val.length →
      server.table.same_octets_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    rw [server.table.same_octets_loop]
    have hnlt : ¬ (i < Slice.len a) := fun h => by
      have := (UScalar.lt_equiv _ _).1 h; simp [Slice.len] at this; omega
    simp only [hnlt, ↓reduceIte]
    have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [h1, h2]
  | succ k ih =>
    intro i hn hi
    rw [server.table.same_octets_loop]
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    have hlt : i < Slice.len a := (UScalar.lt_equiv _ _).2 (by simp [Slice.len]; omega)
    have hmax : a.val.length ≤ Usize.max := a.property
    simp only [hlt, ↓reduceIte, index_ok a i hia, index_ok b i hib, bind_ok]
    have hda : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hia
    have hdb : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hib
    rw [hda, hdb]
    split_ifs with hx
    · have hne : a.val[i.val] ≠ b.val[i.val] := bne_iff_ne.1 hx
      simp only [Result.ok.injEq]
      exact (decide_eq_false (fun h => hne (List.cons.inj h).1)).symm
    · have heq : a.val[i.val] = b.val[i.val] := by
        by_contra hc; exact hx (bne_iff_ne.2 hc)
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [hi1, bind_ok, ih i1 (by omega) (by omega), hi1v, h1, heq]
      simp only [List.cons.injEq, true_and]

/-- `same_octets` is list equality. -/
theorem same_octets_eq (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) := by
  unfold server.table.same_octets
  by_cases hl : a.val.length = b.val.length
  · have hne : ¬ (Slice.len a != Slice.len b) = true := by
      simp [Slice.len, hl]
    simp only [hne]
    rw [same_octets_loop_eq a b hl _ 0#usize rfl (by simp)]
    simp
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact hl (by simpa [Slice.len] using congrArg UScalar.val h)
    simp only [hne, ↓reduceIte]
    simp only [Result.ok.injEq]
    exact (decide_eq_false (fun h => hl (by rw [h]))).symm

/-- The first `n ≤ 255` octets of a key's array, as a slice. -/
theorem key_prefix (k : server.Key) (hk : k.length.val ≤ 255) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } = ok s ∧
      s.val = k.octets.val.take k.length.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have hl : k.octets.to_slice.val.length = 255 := by simp [Array.to_slice]
  obtain ⟨s, hs, hsv, -⟩ := Library.ok_of_spec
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

/-- On keys of at most 255 octets, `same_key` is the equality of the spec's
readings. -/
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
    simp only [server.table.same_kind, bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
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

end DhcpServerKey
