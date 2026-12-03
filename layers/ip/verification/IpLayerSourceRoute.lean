import FictionetLayerIp.Groups.v4_source_routed_loop

/-! # The source-route scan of an IPv4 arrival (`v4::has_source_route`)

`v4::arrive` drops a datagram that carries a Loose or Strict Source and Record
Route option, as a Linux host does (`accept_source_route` 0). The scan always
answers for a header of at most 60 octets inside the packet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerSourceRoute

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem header_val : v4.HEADER.val = 20 := by
  unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl

/-- `v4::source_routed`'s loop answers on options of at most 40 octets. -/
theorem source_routed_loop_ok (options : Slice U8) (hlen : options.length ≤ 40) :
    ∀ (n : Nat) (at' : Usize), options.length - at'.val ≤ n → at'.val ≤ 40 + 255 →
      ∃ b, v4.source_routed_loop options at' = ok b := by
  have hmax : 40 + 255 + 255 ≤ Usize.max := by scalar_tac
  intro n
  induction n with
  | zero =>
    intro at' hn _
    refine ⟨false, ?_⟩
    rw [v4.source_routed_loop]
    have : ¬ at' < Slice.len options := by
      intro h; have : at'.val < options.length := by simpa [Slice.len_val] using h
      omega
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro at' hn hat
    rw [v4.source_routed_loop]
    by_cases hlt : at' < Slice.len options
    · have hlt' : at'.val < options.length := by simpa [Slice.len_val] using hlt
      obtain ⟨kind, hk, _⟩ := ok_of_spec (Slice.index_usize_spec options at' hlt')
      simp only [hlt, ↓reduceIte, hk, bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
        have : (1#usize : Usize).val = 1 := rfl
        omega))
      have h1v : a1.val = at'.val + 1 := by rw [ha1v]; rfl
      split_ifs with h0 hsr h1
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
      · rw [ha1, bind_ok]
        exact ih a1 (by omega) (by omega)
      · rw [ha1, bind_ok]
        by_cases hge : a1 ≥ Slice.len options
        · simp only [hge, ↓reduceIte]
          exact ⟨false, rfl⟩
        · have hge' : a1.val < options.length := by
            have : ¬ options.length ≤ a1.val := by simpa [Slice.len_val] using hge
            omega
          simp only [hge, ↓reduceIte]
          obtain ⟨l8, hl8, _⟩ := ok_of_spec (Slice.index_usize_spec options a1 hge')
          rw [hl8, bind_ok]
          simp only [lift, bind_ok]
          have hcast : (UScalar.cast .Usize l8 : Usize).val = l8.val := by
            exact U8.cast_Usize_val_eq l8
          by_cases hsmall : (UScalar.cast .Usize l8 : Usize) < 2#usize
          · simp only [hsmall, ↓reduceIte]
            exact ⟨false, rfl⟩
          · have hge2 : 2 ≤ l8.val := by
              have : ¬ (UScalar.cast .Usize l8 : Usize).val < 2 := hsmall
              omega
            simp only [hsmall, ↓reduceIte]
            have hl8max : l8.val ≤ 255 := by have := l8.hmax; simp at this; omega
            obtain ⟨a2, ha2, ha2v⟩ := ok_of_spec (Usize.add_spec (x := at')
              (y := (UScalar.cast .Usize l8 : Usize)) (by rw [hcast]; omega))
            rw [ha2, bind_ok]
            exact ih a2 (by rw [ha2v, hcast]; omega) (by rw [ha2v, hcast]; omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `v4::has_source_route` answers for a header of at most 60 octets inside the packet. -/
theorem has_source_route_ok (header_len : Usize) (p : Slice U8)
    (hin : header_len.val ≤ p.length) (h60 : header_len.val ≤ 60) :
    ∃ b, v4.has_source_route header_len p = ok b := by
  unfold v4.has_source_route
  by_cases hle : header_len <= v4.HEADER
  · simp only [hle, ↓reduceIte]
    exact ⟨false, rfl⟩
  · simp only [hle, ↓reduceIte]
    unfold v4.source_routed
    simp only [hle, ↓reduceIte]
    have hgt : 20 < header_len.val := by
      have : ¬ header_len.val ≤ v4.HEADER.val := hle
      rw [header_val] at this; omega
    obtain ⟨options, hopt, hoptv⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := v4.HEADER, «end» := header_len } ⦃ o => o.length = header_len.val - 20 ⦄ by
      step as ⟨o, h1, h2⟩
      · simp only [Slice.length] at *; rw [header_val] at *; omega)
    rw [hopt, bind_ok]
    exact source_routed_loop_ok options (by omega) _ _ (Nat.le_refl _) (by simp)

end IpLayerSourceRoute
