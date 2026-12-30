import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Top.KeyBytesMax
import DhcpEngine.Effect.Server.Table.RemainingS

/-! # `table::binding_sound`, the one place proofs read it

`binding_sound config b now_s`: a restored binding row is one the server
writes: its pool row exists, its key fits `KEY_BYTES_MAX` (and a hardware
address 16 octets), its address is on its pool (`config::on_pool`), a
finite expiry ahead of `now_s` is less than `REMAINING_S` ahead, and its
parameters pass `stored_sound`.

Form: a check answering a `Bool`. `binding_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `binding_sound` checks of a row. -/
structure BindingSoundRun (config : server.config.Config) (b : server.Binding) (now : U64) :
    Prop where
  pool : b.pool.val < config.pools.val.length
  key : b.key.length.val ≤ 255
  hardware : b.key.kind = .Hardware → b.key.length.val ≤ 16
  hw_len : b.hardware.length.val ≤ 16
  on_pool : server.config.on_pool (config.pools.val[b.pool.val]'pool) (num b.address) = ok true
  expiry : ∀ t, b.expires_s = some t → now.val < t.val → t.val - now.val < 4294967295
  stored : server.table.stored_sound config.vendor_items b.params = ok true

set_option hygiene false in
/-- The expiry and `stored` tail of the body, from a run `r`: both
hardware branches end in it. -/
local macro "expiry_tail" : tactic => `(tactic| (
  split
  · exact r.stored
  · rename_i t hx
    by_cases h5 : t > now
    · obtain ⟨z, hz, hzv⟩ := ok_of_spec
        (U64.sub_spec (x := t) (y := now) (by have := (UScalar.lt_equiv _ _).1 h5; omega))
      have h6 : ¬ z >= 4294967295#u64 := by
        intro hc
        have hc' : (4294967295#u64).val ≤ z.val := hc
        have := r.expiry t hx ((UScalar.lt_equiv _ _).1 h5)
        simp at hc'
        omega
      simp only [h5, ↓reduceIte, hz, bind_ok, h6]
      exact r.stored
    · simp only [h5, ↓reduceIte]
      exact r.stored))

/-- The effect lemma of `table::binding_sound`. -/
theorem binding_sound_true (config : server.config.Config) (b : server.Binding) (now : U64) :
    server.table.binding_sound config b now = ok true ↔ BindingSoundRun config b now := by
  have hplen : (Slice.len config.pools).val = config.pools.val.length := by simp [Slice.len]
  unfold server.table.binding_sound
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  rw [KEY_BYTES_MAX_eq, REMAINING_S_eq]
  by_cases h1 : b.pool >= Slice.len config.pools
  · have hn : ¬ b.pool.val < config.pools.val.length := by
      have : (Slice.len config.pools).val ≤ b.pool.val := h1
      omega
    simp only [h1, ↓reduceIte]
    exact ⟨fun h => by simp at h, fun r => absurd r.pool hn⟩
  have hpool : b.pool.val < config.pools.val.length := by
    have : ¬ (Slice.len config.pools).val ≤ b.pool.val := h1
    omega
  by_cases h2 : b.key.length > 255#usize
  · have hn : ¬ b.key.length.val ≤ 255 := by
      have : (255#usize).val < b.key.length.val := h2
      simp at this
      omega
    simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by simp at h, fun r => absurd r.key hn⟩
  have hkey : b.key.length.val ≤ 255 := by
    have : ¬ (255#usize).val < b.key.length.val := h2
    simp at this
    omega
  simp only [h1, h2, ↓reduceIte, index_ok config.pools b.pool hpool]
  constructor
  · intro h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.1 h
    by_cases h3 : (b1 && decide (b.key.length > 16#usize)) = true
    · simp only [h3, ↓reduceIte] at h
      simp at h
    simp only [h3, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    have hhw : b.key.kind = .Hardware → b.key.length.val ≤ 16 := by
      intro hw
      have hb1' : b1 = true := by
        revert hb1
        rw [hw]
        intro hb1
        exact (ok_inj hb1).symm
      subst hb1'
      by_contra hc
      apply h3
      have : (16#usize) < b.key.length := by
        show (16#usize).val < b.key.length.val
        simp
        omega
      simp [this]
    by_cases hhwlen : b.hardware.length > 16#u8
    · simp only [hhwlen, ↓reduceIte] at h
      simp at h
    simp only [hhwlen, ↓reduceIte] at h
    have hhw16 : b.hardware.length.val ≤ 16 := by
      have : ¬ (16#u8).val < b.hardware.length.val := hhwlen
      simp at this
      omega
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.1 h
    cases b2 with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      have hexp : (∀ t, b.expires_s = some t → now.val < t.val → t.val - now.val < 4294967295) ∧
          server.table.stored_sound config.vendor_items b.params = ok true := by
        revert h
        cases hx : b.expires_s with
        | none =>
          intro h
          exact ⟨fun _ ht => absurd ht (by simp), h⟩
        | some t =>
          intro h
          simp only at h
          by_cases h5 : t > now
          · simp only [h5, ↓reduceIte] at h
            obtain ⟨z, hz, hzv⟩ := ok_of_spec
              (U64.sub_spec (x := t) (y := now) (by have := (UScalar.lt_equiv _ _).1 h5; omega))
            rw [hz, bind_ok] at h
            by_cases h6 : z >= 4294967295#u64
            · simp only [h6, ↓reduceIte] at h
              simp at h
            · simp only [h6, ↓reduceIte] at h
              refine ⟨fun t' ht' _ => ?_, h⟩
              cases ht'
              have : ¬ (4294967295#u64).val ≤ z.val := h6
              simp at this
              omega
          · simp only [h5, ↓reduceIte] at h
            refine ⟨fun t' ht' hlt => ?_, h⟩
            cases ht'
            exact absurd ((UScalar.lt_equiv _ _).2 hlt) h5
      obtain ⟨hexpiry, hstored⟩ := hexp
      exact { pool := hpool, key := hkey, hardware := hhw, hw_len := hhw16, on_pool := hb2,
              expiry := hexpiry, stored := hstored }
  · intro r
    have hhw16 : ¬ b.hardware.length > 16#u8 := by
      intro hc
      have h' : (16#u8).val < b.hardware.length.val := hc
      have := r.hw_len
      simp at h'
      omega
    split
    · simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hhw16]
      rw [r.on_pool, bind_ok]
      simp only [↓reduceIte]
      expiry_tail
    · rename_i hk
      have h16 : ¬ b.key.length > 16#usize := by
        intro hc
        have h' : (16#usize).val < b.key.length.val := hc
        have := r.hardware hk
        simp at h'
        omega
      simp only [bind_ok, Bool.true_and, decide_eq_true_eq, h16, hhw16, ↓reduceIte]
      rw [r.on_pool, bind_ok]
      simp only [↓reduceIte]
      expiry_tail

end DhcpServerEffect
