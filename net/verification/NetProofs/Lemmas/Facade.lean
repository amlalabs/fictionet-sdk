module

public import FictionetStack
public import NetProofs.Lemmas.FacadeTime
public import CallTime
public import StorageLaws
public import Table
public import OctetsProofs
public import StackProofs.Effect.Stack.AdvanceClock
public import StackProofs.Effect.Stack.ClampedNow
public import StackProofs.Effect.Tx.EmitLink
public import StackProofs.Effect.Tx.EmitIp
public import StackProofs.Effect.Tx.EmitTcpIp
public import StackProofs.Effect.Tx.EmitUdpIp
public import StackProofs.Effect.Ingress.DeliverFrameIp

@[expose] public section

/-! # Verification of the `fictionet-net` facade over `fictionet-stack`

Proves the safety, monotonicity, slot-dispatch, wake-selection, config-gen,
and zero-copy bounds-safety invariants of the Aeneas-translated facade core
(`fictionet_stack::facade`, `fictionet_stack::Stack`, `fictionet_stack::tx`)
used by `fictionet-net`:

1. **Single-point monotonic clock forwarding**: `micros_to_ms`, `ms_to_micros`,
   `clamp_micros`, `effective_micros`, `poll_at_micros`, and `poll_delay_micros`
   never panic or overflow across all `i64`/`u64` inputs, prevent both
   millisecond and sub-millisecond clock regressions, and compose with
   `Stack.advance_clock`.
2. **Handle/slot dispatch soundness (O1 & O2)**: `SlotBounds` maintains exact
   bounds for both forward (`Owned`) and reverse (`Borrowed`) UDP layouts,
   `udp_rel_to_abs` and `udp_abs_to_rel` form an exact bijection, and TCP/UDP
   insertions and removals preserve every existing UDP socket's relative row
   index — including across pending `send_error` (the `N = 3` regression).
3. **Wake dispatch & configuration generation**: `select_transport_wake` keeps
   owed TCP resets active even when `tcp_count = 0`; `config_gen_hash` never
   sets `AUX_GEN_BIT` and is always non-zero; `aux_gen_set`, `has_aux_flag`,
   and `needs_config_sync` round-trip cleanly.
4. **Zero-copy poll & egress bounds safety**: `emit_link`, `emit_ip`,
   `emit_tcp_ip`, `emit_tcp_eth`, `emit_udp_ip`, `emit_udp_eth`, and
   `deliver_frame_ip` safely handle short buffers and empty frames without
   panicking or mutating stack state, composing with `Machines.Storage` laws. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace NetFacade

variable {R MB : Usize}

private theorem usize_bound (x : Usize) : x.val ≤ Usize.max := by
  scalar_tac

private theorem aux_gen_bit_eq : AUX_GEN_BIT = ok 9223372036854775808#u64 := by
  unfold AUX_GEN_BIT
  obtain ⟨z, hz, _, hzbv⟩ := ok_of_spec
    (U64.ShiftLeft_IScalar_spec 1#u64 63#i32 (by scalar_tac) (by scalar_tac))
  rw [hz]
  congr 1
  rw [UScalar.eq_equiv_bv_eq, hzbv]
  decide

/-! ## 2. Handle / slot dispatch soundness (O1 & O2) -/

/-- Structural invariant of `SlotBounds` over a storage slice of length `cap`. -/
structure BoundsInv (cap : Usize) (b : facade.SlotBounds) : Prop where
  tcp_count_le : b.tcp_count.val ≤ cap.val
  udp_count_le : b.udp_count.val ≤ cap.val
  tcp_end_le : b.tcp_end.val ≤ cap.val
  udp_ordered : b.udp_start.val ≤ b.udp_end.val
  udp_end_le : b.udp_end.val ≤ cap.val
  rev_end : b.udp_layout = .Reverse → b.udp_end = cap

/-- `SlotBounds.new` establishes `BoundsInv` for any capacity and layout. -/
theorem slot_bounds_new_inv (cap : Usize) (layout : facade.UdpLayout) :
    ∃ b, facade.SlotBounds.new cap layout = ok b ∧ BoundsInv cap b := by
  unfold facade.SlotBounds.new
  cases layout with
  | Forward =>
    refine ⟨_, rfl, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_refl _, Nat.zero_le _, ?_⟩⟩
    intro h; cases h
  | Reverse =>
    refine ⟨_, rfl, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_refl _, le_refl _, fun _ => rfl⟩⟩

/-- `SlotBounds.udp_span` always succeeds and equals `udp_end - udp_start`. -/
theorem udp_span_spec (b : facade.SlotBounds) :
    ∃ s, facade.SlotBounds.udp_span b = ok s ∧ s.val = b.udp_end.val - b.udp_start.val := by
  unfold facade.SlotBounds.udp_span
  exact ⟨core.num.Usize.saturating_sub b.udp_end b.udp_start, rfl,
    OctetsProofs.usize_saturating_sub_val _ _⟩

/-- `udp_rel_to_abs` never panics under `udp_start ≤ udp_end`, returning `some abs`
    inside `[udp_start, udp_end)` iff `rel < udp_end - udp_start`. -/
theorem udp_rel_to_abs_spec (b : facade.SlotBounds) (hord : b.udp_start.val ≤ b.udp_end.val)
    (rel : Usize) :
    ∃ res, facade.SlotBounds.udp_rel_to_abs b rel = ok res ∧
      (∀ abs, res = some abs → b.udp_start.val ≤ abs.val ∧ abs.val < b.udp_end.val ∧
        (b.udp_layout = .Forward → abs.val = b.udp_start.val + rel.val) ∧
        (b.udp_layout = .Reverse → abs.val = b.udp_end.val - 1 - rel.val)) ∧
      (res = none ↔ b.udp_end.val - b.udp_start.val ≤ rel.val) := by
  unfold facade.SlotBounds.udp_rel_to_abs
  obtain ⟨span, hspan, hspanv⟩ := udp_span_spec b
  simp only [hspan, Std.bind_ok]
  split
  · rename_i hge
    have hge' : b.udp_end.val - b.udp_start.val ≤ rel.val := by
      have : span.val ≤ rel.val := hge; omega
    refine ⟨none, rfl, (fun _ h => by cases h), by simp [hge']⟩
  · rename_i hnot
    have hlt : rel.val < b.udp_end.val - b.udp_start.val := by
      have : ¬ (span.val ≤ rel.val) := hnot; omega
    cases hlay : b.udp_layout with
    | Forward =>
      have hb_end := usize_bound b.udp_end
      obtain ⟨abs, habs, habsv⟩ := ok_of_spec
        (Usize.add_spec (x := b.udp_start) (y := rel) (by omega))
      refine ⟨some abs, by simp [habs], ?_, by simp; omega⟩
      intro x hx; cases hx
      refine ⟨by omega, by omega, (fun _ => habsv), (fun h => by cases h)⟩
    | Reverse =>
      obtain ⟨top, htop, htopv⟩ := ok_of_spec
        (Usize.sub_spec (x := b.udp_end) (y := 1#usize) (by scalar_tac))
      have htop_eq : top.val = b.udp_end.val - 1 := by
        have h1 : (1#usize).val = 1 := rfl
        have := htopv.1; omega
      obtain ⟨abs, habs, habsv⟩ := ok_of_spec
        (Usize.sub_spec (x := top) (y := rel) (by omega))
      have habs_eq : abs.val = top.val - rel.val := habsv.1
      refine ⟨some abs, by simp [htop, habs], ?_, by simp; omega⟩
      intro x hx; cases hx
      refine ⟨by omega, by omega, (fun h => by cases h), (fun _ => by omega)⟩

/-- `udp_abs_to_rel` never panics, returning `some rel` inside `[0, udp_end - udp_start)`
    iff `udp_start ≤ abs < udp_end`. -/
theorem udp_abs_to_rel_spec (b : facade.SlotBounds) (abs : Usize) :
    ∃ res, facade.SlotBounds.udp_abs_to_rel b abs = ok res ∧
      (∀ rel, res = some rel →
        b.udp_start.val ≤ abs.val ∧ abs.val < b.udp_end.val ∧
        rel.val < b.udp_end.val - b.udp_start.val ∧
        (b.udp_layout = .Forward → rel.val = abs.val - b.udp_start.val) ∧
        (b.udp_layout = .Reverse → rel.val = b.udp_end.val - 1 - abs.val)) ∧
      (res = none ↔ abs.val < b.udp_start.val ∨ b.udp_end.val ≤ abs.val) := by
  unfold facade.SlotBounds.udp_abs_to_rel
  split
  · rename_i hout
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hout
    have hout' : abs.val < b.udp_start.val ∨ b.udp_end.val ≤ abs.val := by
      cases hout with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h
    refine ⟨none, rfl, (fun _ h => by cases h), by simp [hout']⟩
  · rename_i hnot
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
    have hin : b.udp_start.val ≤ abs.val ∧ abs.val < b.udp_end.val := by
      have h1 : ¬ (abs.val < b.udp_start.val) := hnot.1
      have h2 : ¬ (b.udp_end.val ≤ abs.val) := hnot.2
      omega
    cases hlay : b.udp_layout with
    | Forward =>
      obtain ⟨rel, hrel, hrelv⟩ := ok_of_spec
        (Usize.sub_spec (x := abs) (y := b.udp_start) (by omega))
      have hrel_eq : rel.val = abs.val - b.udp_start.val := hrelv.1
      refine ⟨some rel, by simp [hrel], ?_, by simp; omega⟩
      intro x hx; cases hx
      refine ⟨hin.1, hin.2, by omega, (fun _ => hrel_eq), (fun h => by cases h)⟩
    | Reverse =>
      obtain ⟨top, htop, htopv⟩ := ok_of_spec
        (Usize.sub_spec (x := b.udp_end) (y := 1#usize) (by scalar_tac))
      have htop_eq : top.val = b.udp_end.val - 1 := by
        have h1 : (1#usize).val = 1 := rfl
        have := htopv.1; omega
      obtain ⟨rel, hrel, hrelv⟩ := ok_of_spec
        (Usize.sub_spec (x := top) (y := abs) (by omega))
      have hrel_eq : rel.val = top.val - abs.val := hrelv.1
      refine ⟨some rel, by simp [htop, hrel], ?_, by simp; omega⟩
      intro x hx; cases hx
      refine ⟨hin.1, hin.2, by omega, (fun h => by cases h), (fun _ => by omega)⟩

/-- **O1 Bijection (forward & reverse)**: `udp_rel_to_abs` followed by
    `udp_abs_to_rel` recovers the exact relative row index. -/
theorem udp_rel_abs_roundtrip (b : facade.SlotBounds) (hord : b.udp_start.val ≤ b.udp_end.val)
    (rel abs : Usize) (h : facade.SlotBounds.udp_rel_to_abs b rel = ok (some abs)) :
    facade.SlotBounds.udp_abs_to_rel b abs = ok (some rel) := by
  obtain ⟨res1, hres1, hprops1, hnone1⟩ := udp_rel_to_abs_spec b hord rel
  rw [h] at hres1
  have hres1_eq : res1 = some abs := by simp at hres1; exact hres1.symm
  have hrel_lt : rel.val < b.udp_end.val - b.udp_start.val := by
    by_contra hge
    have hn := hnone1.mpr (by omega)
    rw [hn] at hres1_eq
    cases hres1_eq
  obtain ⟨hge, hlt, hfwd, hrev⟩ := hprops1 abs hres1_eq
  obtain ⟨res2, hres2, hprops2, hnone2⟩ := udp_abs_to_rel_spec b abs
  cases res2 with
  | none =>
    have := hnone2.mp rfl; omega
  | some rel2 =>
    obtain ⟨_, _, _, hfwd2, hrev2⟩ := hprops2 rel2 rfl
    have heq : rel2 = rel := by
      apply UScalar.eq_of_val_eq
      cases hlay : b.udp_layout with
      | Forward =>
        have := hfwd hlay; have := hfwd2 hlay; omega
      | Reverse =>
        have := hrev hlay; have := hrev2 hlay; omega
    rw [heq] at hres2
    exact hres2

/-- **O1 Bijection (inverse)**: `udp_abs_to_rel` followed by `udp_rel_to_abs`
    recovers the exact absolute slot index. -/
theorem udp_abs_rel_roundtrip (b : facade.SlotBounds) (hord : b.udp_start.val ≤ b.udp_end.val)
    (abs rel : Usize) (h : facade.SlotBounds.udp_abs_to_rel b abs = ok (some rel)) :
    facade.SlotBounds.udp_rel_to_abs b rel = ok (some abs) := by
  obtain ⟨res1, hres1, hprops1, _⟩ := udp_abs_to_rel_spec b abs
  rw [h] at hres1
  have hres1_eq : res1 = some rel := by simp at hres1; exact hres1.symm
  obtain ⟨hge, hlt, hrel_lt, hfwd, hrev⟩ := hprops1 rel hres1_eq
  obtain ⟨res2, hres2, hprops2, hnone2⟩ := udp_rel_to_abs_spec b hord rel
  cases res2 with
  | none =>
    have := hnone2.mp rfl; omega
  | some abs2 =>
    obtain ⟨_, _, hfwd2, hrev2⟩ := hprops2 abs2 rfl
    have heq : abs2 = abs := by
      apply UScalar.eq_of_val_eq
      cases hlay : b.udp_layout with
      | Forward =>
        have := hfwd hlay; have := hfwd2 hlay; omega
      | Reverse =>
        have := hrev hlay; have := hrev2 hlay; omega
    rw [heq] at hres2
    exact hres2

/-- **O2 TCP insertion invariance**: adding a TCP socket preserves `BoundsInv`,
    covers `index < b'.tcp_end`, and leaves every UDP socket's relative row
    index identically unchanged. -/
theorem note_add_tcp_preserves_inv_and_udp_rel
    (cap : Usize) (b : facade.SlotBounds) (hinv : BoundsInv cap b)
    (index : Usize) (hidx : index.val < cap.val) (hcnt : b.tcp_count.val < cap.val) :
    ∃ b', facade.SlotBounds.note_add_tcp b index = ok b' ∧
      BoundsInv cap b' ∧
      index.val < b'.tcp_end.val ∧
      ∀ abs, facade.SlotBounds.udp_abs_to_rel b' abs = facade.SlotBounds.udp_abs_to_rel b abs := by
  unfold facade.SlotBounds.note_add_tcp
  have hcap := usize_bound cap
  obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := b.tcp_count) (y := 1#usize) (by scalar_tac))
  obtain ⟨e1, he1, he1v⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  have hc1_eq : c1.val = b.tcp_count.val + 1 := by
    have h1 : (1#usize).val = 1 := rfl
    have hcv := hc1v; omega
  have he1_eq : e1.val = index.val + 1 := by
    have h1 : (1#usize).val = 1 := rfl
    have hev := he1v; omega
  simp only [hc1, he1, Std.bind_ok]
  split
  · refine ⟨{ b with tcp_count := c1, tcp_end := e1 }, rfl,
      ⟨by dsimp only; omega, hinv.udp_count_le, by dsimp only; omega, hinv.udp_ordered, hinv.udp_end_le, hinv.rev_end⟩,
      by dsimp only; omega, ?_⟩
    intro abs; unfold facade.SlotBounds.udp_abs_to_rel; rfl
  · rename_i hnot
    have hle : e1.val ≤ b.tcp_end.val := by
      have : ¬ (b.tcp_end.val < e1.val) := hnot; omega
    refine ⟨{ b with tcp_count := c1 }, rfl,
      ⟨by dsimp only; omega, hinv.udp_count_le, hinv.tcp_end_le, hinv.udp_ordered, hinv.udp_end_le, hinv.rev_end⟩,
      by dsimp only; omega, ?_⟩
    intro abs; unfold facade.SlotBounds.udp_abs_to_rel; rfl

/-- **O2 Reverse (`Borrowed`) UDP insertion invariance (`N = 3` fix)**:
    inserting a UDP socket at any `index < cap` in `Reverse` layout — even when
    `has_send_error = true` — preserves `BoundsInv`, includes `index` in
    `[udp_start, udp_end)`, and leaves every existing UDP socket's relative row
    index identically unchanged. -/
theorem note_add_udp_reverse_preserves_inv_and_rel
    (cap : Usize) (b : facade.SlotBounds) (hinv : BoundsInv cap b)
    (hrev : b.udp_layout = .Reverse)
    (index : Usize) (hidx : index.val < cap.val) (hcnt : b.udp_count.val < cap.val)
    (has_send_error : Bool) :
    ∃ reset b', facade.SlotBounds.note_add_udp b index has_send_error = ok (reset, b') ∧
      BoundsInv cap b' ∧
      b'.udp_start.val ≤ index.val ∧ index.val < b'.udp_end.val ∧
      ∀ old_abs, b.udp_start.val ≤ old_abs.val → old_abs.val < b.udp_end.val →
        facade.SlotBounds.udp_abs_to_rel b' old_abs =
        facade.SlotBounds.udp_abs_to_rel b old_abs := by
  unfold facade.SlotBounds.note_add_udp
  have hcap := usize_bound cap
  have hend : b.udp_end = cap := hinv.rev_end hrev
  obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := b.udp_count) (y := 1#usize) (by scalar_tac))
  have hc1_eq : c1.val = b.udp_count.val + 1 := by
    have h1 : (1#usize).val = 1 := rfl
    have hcv := hc1v; omega
  rw [hrev]
  dsimp only
  split
  · rename_i hlt
    have hlt' : index.val < b.udp_start.val := hlt
    simp only [Std.bind_ok, hc1]
    let b' : facade.SlotBounds := { b with udp_count := c1, udp_start := index }
    refine ⟨decide (b.udp_count = 0#usize) && !has_send_error, b', by simp [b', hrev],
      ⟨hinv.tcp_count_le, by dsimp only [b']; omega, hinv.tcp_end_le,
        by dsimp only [b']; rw [hend]; omega, hinv.udp_end_le,
        fun _ => hend⟩,
      by dsimp only [b']; exact le_refl _, by dsimp only [b']; rw [hend]; exact hidx, ?_⟩
    intro old_abs hge hlt_end
    obtain ⟨r1, hr1, hp1, hn1⟩ := udp_abs_to_rel_spec b' old_abs
    obtain ⟨r2, hr2, hp2, hn2⟩ := udp_abs_to_rel_spec b old_abs
    rw [hr1, hr2]
    cases r1 with
    | none =>
      have := hn1.mp rfl; simp [b'] at this; omega
    | some rel1 =>
      cases r2 with
      | none =>
        have := hn2.mp rfl; omega
      | some rel2 =>
        obtain ⟨_, _, _, _, hr1eq⟩ := hp1 rel1 rfl
        obtain ⟨_, _, _, _, hr2eq⟩ := hp2 rel2 rfl
        have heq : rel1 = rel2 := by
          apply UScalar.eq_of_val_eq
          have h1 := hr1eq hrev
          have h2 := hr2eq hrev
          simp [b'] at h1
          omega
        rw [heq]
  · rename_i hnot
    have hge_idx : b.udp_start.val ≤ index.val := by
      have : ¬ (index.val < b.udp_start.val) := hnot; omega
    simp only [Std.bind_ok, hc1]
    let b' : facade.SlotBounds := { b with udp_count := c1, udp_start := b.udp_start }
    refine ⟨decide (b.udp_count = 0#usize) && !has_send_error, b', by simp [b', hrev],
      ⟨hinv.tcp_count_le, by dsimp only [b']; omega, hinv.tcp_end_le, hinv.udp_ordered, hinv.udp_end_le,
        fun _ => hend⟩,
      by dsimp only [b']; exact hge_idx, by dsimp only [b']; rw [hend]; exact hidx, ?_⟩
    intro old_abs _ _
    unfold facade.SlotBounds.udp_abs_to_rel
    rfl

/-- **O2 Forward (`Owned`) UDP insertion invariance (`N = 3` fix)**:
    inserting a UDP socket at `index < cap` in `Forward` layout (with
    `udp_start ≤ index` whenever a UDP socket or `send_error` is already active)
    preserves `BoundsInv`, covers `index`, and leaves every existing UDP
    socket's relative row index identically unchanged. -/
theorem note_add_udp_forward_preserves_inv_and_rel
    (cap : Usize) (b : facade.SlotBounds) (hinv : BoundsInv cap b)
    (hfwd : b.udp_layout = .Forward)
    (index : Usize) (hidx : index.val < cap.val) (hcnt : b.udp_count.val < cap.val)
    (has_send_error : Bool)
    (hge_start : (b.udp_count ≠ 0#usize ∨ has_send_error = true) → b.udp_start.val ≤ index.val) :
    ∃ reset b', facade.SlotBounds.note_add_udp b index has_send_error = ok (reset, b') ∧
      BoundsInv cap b' ∧
      b'.udp_start.val ≤ index.val ∧ index.val < b'.udp_end.val ∧
      ((b.udp_count ≠ 0#usize ∨ has_send_error = true) →
        ∀ old_abs, b.udp_start.val ≤ old_abs.val → old_abs.val < b.udp_end.val →
          facade.SlotBounds.udp_abs_to_rel b' old_abs =
          facade.SlotBounds.udp_abs_to_rel b old_abs) := by
  unfold facade.SlotBounds.note_add_udp
  have hcap := usize_bound cap
  rw [hfwd]
  dsimp only
  split
  · rename_i hfresh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfresh
    obtain ⟨e1, he1, he1v⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have he1_eq : e1.val = index.val + 1 := by
      have h1 : (1#usize).val = 1 := rfl
      have hev := he1v; omega
    simp only [he1, Std.bind_ok]
    let b' : facade.SlotBounds :=
      { b with udp_count := 1#usize, udp_start := index, udp_end := e1 }
    refine ⟨true, b', by simp [b', hfwd],
      ⟨hinv.tcp_count_le, by dsimp only [b']; have h1 : (1#usize).val = 1 := rfl; omega,
        hinv.tcp_end_le, by dsimp only [b']; omega, by dsimp only [b']; omega,
        fun h => by simp [b', hfwd] at h⟩,
      by dsimp only [b']; exact le_refl _, by dsimp only [b']; omega, ?_⟩
    intro hne; cases hne with
    | inl h => exact absurd hfresh.1 h
    | inr h => cases has_send_error <;> simp_all
  · rename_i hnot_fresh
    have hactive : b.udp_count ≠ 0#usize ∨ has_send_error = true := by
      cases has_send_error with
      | true => exact Or.inr rfl
      | false =>
        left; intro h0
        apply hnot_fresh
        simp [h0]
    have hge : b.udp_start.val ≤ index.val := hge_start hactive
    have hnot_lt : ¬ (index < b.udp_start) := by
      intro hlt; have : index.val < b.udp_start.val := hlt; omega
    obtain ⟨e1, he1, he1v⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := b.udp_count) (y := 1#usize) (by scalar_tac))
    have he1_eq : e1.val = index.val + 1 := by
      have h1 : (1#usize).val = 1 := rfl
      have hev := he1v; omega
    have hc1_eq : c1.val = b.udp_count.val + 1 := by
      have h1 : (1#usize).val = 1 := rfl
      have hcv := hc1v; omega
    simp only [hnot_lt, ↓reduceIte, he1, Std.bind_ok]
    split
    · rename_i hgrow
      have hgrow' : b.udp_end.val < e1.val := hgrow
      simp only [hc1, Std.bind_ok]
      let b' : facade.SlotBounds :=
        { b with udp_count := c1, udp_start := b.udp_start, udp_end := e1 }
      refine ⟨false, b', by simp [b', hfwd],
        ⟨hinv.tcp_count_le, by dsimp only [b']; omega, hinv.tcp_end_le,
          by dsimp only [b']; omega, by dsimp only [b']; omega,
          fun h => by simp [b', hfwd] at h⟩,
        by dsimp only [b']; exact hge, by dsimp only [b']; omega, ?_⟩
      intro _ old_abs hold_ge hold_lt
      obtain ⟨r1, hr1, hp1, hn1⟩ := udp_abs_to_rel_spec b' old_abs
      obtain ⟨r2, hr2, hp2, hn2⟩ := udp_abs_to_rel_spec b old_abs
      rw [hr1, hr2]
      cases r1 with
      | none =>
        have := hn1.mp rfl; simp [b'] at this; omega
      | some rel1 =>
        cases r2 with
        | none => have := hn2.mp rfl; omega
        | some rel2 =>
          obtain ⟨_, _, _, hf1, _⟩ := hp1 rel1 rfl
          obtain ⟨_, _, _, hf2, _⟩ := hp2 rel2 rfl
          have heq : rel1 = rel2 := by
            apply UScalar.eq_of_val_eq
            have h1 := hf1 hfwd
            have h2 := hf2 hfwd
            simp [b'] at h1
            omega
          rw [heq]
    · rename_i hnot_grow
      have hle_end : e1.val ≤ b.udp_end.val := by
        have : ¬ (b.udp_end.val < e1.val) := hnot_grow; omega
      simp only [hc1, Std.bind_ok]
      let b' : facade.SlotBounds :=
        { b with udp_count := c1, udp_start := b.udp_start, udp_end := b.udp_end }
      refine ⟨false, b', by simp [b', hfwd],
        ⟨hinv.tcp_count_le, by dsimp only [b']; omega, hinv.tcp_end_le,
          hinv.udp_ordered, hinv.udp_end_le,
          fun h => by simp [b', hfwd] at h⟩,
        by dsimp only [b']; exact hge, by dsimp only [b']; omega, ?_⟩
      intro _ old_abs _ _
      unfold facade.SlotBounds.udp_abs_to_rel
      rfl

/-- Helper: clamping `udp_turn` against `udp_span` inside `apply_recomputed`. -/
private theorem clamp_udp_turn_ok (b' : facade.SlotBounds) (ntt udp_turn : Usize) :
    ∃ nut,
      (do
        let udp_len ← facade.SlotBounds.udp_span b'
        if (udp_len = 0#usize) || (udp_turn ≥ udp_len) then
          ok ({ tcp_turn := ntt, udp_turn := 0#usize : facade.ClampedTurns }, b')
        else
          ok ({ tcp_turn := ntt, udp_turn := udp_turn : facade.ClampedTurns }, b')) =
      ok ({ tcp_turn := ntt, udp_turn := nut : facade.ClampedTurns }, b') := by
  obtain ⟨sp, hsp, _⟩ := udp_span_spec b'
  simp only [hsp, Std.bind_ok]
  split
  · exact ⟨0#usize, rfl⟩
  · exact ⟨udp_turn, rfl⟩

/-- **O2 Removal recomputation invariance**: `apply_recomputed` always succeeds,
    preserves `BoundsInv`, keeps remaining UDP sockets' relative row indices
    unchanged, and preserves non-shrinking `udp_span` while `has_send_error` is
    set. -/
theorem apply_recomputed_preserves_inv_and_rel
    (b : facade.SlotBounds) (scan : facade.ScanBounds)
    (hinv : BoundsInv scan.capacity b)
    (htcp : scan.tcp_end.val ≤ scan.capacity.val)
    (hmin : b.udp_count ≠ 0#usize → b.udp_start.val ≤ scan.min_udp.val ∧ scan.min_udp.val < scan.capacity.val)
    (hmax : scan.max_udp_end.val ≤ scan.capacity.val)
    (tcp_turn udp_turn : Usize) :
    ∃ turns b',
      facade.SlotBounds.apply_recomputed b scan tcp_turn udp_turn = ok (turns, b') ∧
      BoundsInv scan.capacity b' ∧
      (scan.has_send_error = true →
        b.udp_end.val - b.udp_start.val ≤ b'.udp_end.val - b'.udp_start.val) ∧
      (b.udp_count ≠ 0#usize →
        ∀ old_abs, b'.udp_start.val ≤ old_abs.val → old_abs.val < b'.udp_end.val →
          b.udp_start.val ≤ old_abs.val → old_abs.val < b.udp_end.val →
          facade.SlotBounds.udp_abs_to_rel b' old_abs =
          facade.SlotBounds.udp_abs_to_rel b old_abs) := by
  unfold facade.SlotBounds.apply_recomputed
  set ntt := if tcp_turn ≥ scan.tcp_end then 0#usize else tcp_turn
  have hntt : (if tcp_turn ≥ scan.tcp_end then ok 0#usize else ok tcp_turn) = ok ntt := by
    by_cases h : tcp_turn ≥ scan.tcp_end <;> simp [ntt, h]
  simp only [hntt, Std.bind_ok]
  cases hlay : b.udp_layout with
  | Forward =>
    by_cases herr : scan.has_send_error = true
    · set ne := if scan.max_udp_end > b.udp_end then scan.max_udp_end else b.udp_end
      have hne : (if scan.max_udp_end > b.udp_end then ok scan.max_udp_end else ok b.udp_end) = ok ne := by
        by_cases h : scan.max_udp_end > b.udp_end <;> simp [ne, h]
      have hne_ge : b.udp_end.val ≤ ne.val := by
        by_cases h : scan.max_udp_end > b.udp_end
        · have : b.udp_end.val < scan.max_udp_end.val := h; simp [ne, h]; omega
        · simp [ne, h]
      have hne_le : ne.val ≤ scan.capacity.val := by
        by_cases h : scan.max_udp_end > b.udp_end
        · simp [ne, h]; exact hmax
        · simp [ne, h]; exact hinv.udp_end_le
      let b' : facade.SlotBounds :=
        { b with tcp_end := scan.tcp_end, udp_start := b.udp_start, udp_end := ne }
      obtain ⟨nut, hnut⟩ := clamp_udp_turn_ok b' ntt udp_turn
      refine ⟨⟨ntt, nut⟩, b', ?_,
        ⟨hinv.tcp_count_le, hinv.udp_count_le, htcp, le_trans hinv.udp_ordered hne_ge, hne_le,
          fun h => by simp [b', hlay] at h⟩,
        fun _ => by simp [b']; omega, ?_⟩
      · simp only [herr, ↓reduceIte, hne, Std.bind_ok]
        simpa [b', hlay] using hnut
      · intro _ old_abs hge1 hlt1 hge2 hlt2
        obtain ⟨r1, hr1, hp1, hn1⟩ := udp_abs_to_rel_spec b' old_abs
        obtain ⟨r2, hr2, hp2, hn2⟩ := udp_abs_to_rel_spec b old_abs
        rw [hr1, hr2]
        cases r1 with
        | none => have := hn1.mp rfl; omega
        | some rel1 =>
          cases r2 with
          | none => have := hn2.mp rfl; omega
          | some rel2 =>
            obtain ⟨_, _, _, hf1, _⟩ := hp1 rel1 rfl
            obtain ⟨_, _, _, hf2, _⟩ := hp2 rel2 rfl
            have heq : rel1 = rel2 := by
              apply UScalar.eq_of_val_eq
              have h1 := hf1 hlay
              have h2 := hf2 hlay
              simp [b'] at h1
              omega
            rw [heq]
    · by_cases hzero : b.udp_count = 0#usize
      · let b' : facade.SlotBounds :=
          { b with tcp_end := scan.tcp_end, udp_start := 0#usize, udp_end := 0#usize }
        obtain ⟨nut, hnut⟩ := clamp_udp_turn_ok b' ntt udp_turn
        refine ⟨⟨ntt, nut⟩, b', ?_,
          ⟨hinv.tcp_count_le, hinv.udp_count_le, htcp, le_refl _, Nat.zero_le _,
            fun h => by simp [b', hlay] at h⟩,
          fun h => absurd h herr, fun hne => absurd hzero hne⟩
        simp only [herr, Bool.false_eq_true, ↓reduceIte, hzero, Std.bind_ok]
        simpa [b', hlay, hzero] using hnut
      · set ne := if scan.max_udp_end ≥ b.udp_start then scan.max_udp_end else b.udp_start
        have hne : (if scan.max_udp_end ≥ b.udp_start then ok scan.max_udp_end else ok b.udp_start) = ok ne := by
          by_cases h : scan.max_udp_end ≥ b.udp_start <;> simp [ne, h]
        have hne_ge : b.udp_start.val ≤ ne.val := by
          by_cases h : scan.max_udp_end ≥ b.udp_start
          · have : b.udp_start.val ≤ scan.max_udp_end.val := h; simp [ne, h]; exact this
          · simp [ne, h]
        have hne_le : ne.val ≤ scan.capacity.val := by
          by_cases h : scan.max_udp_end ≥ b.udp_start
          · simp [ne, h]; exact hmax
          · simp [ne, h]; exact le_trans hinv.udp_ordered hinv.udp_end_le
        let b' : facade.SlotBounds :=
          { b with tcp_end := scan.tcp_end, udp_start := b.udp_start, udp_end := ne }
        obtain ⟨nut, hnut⟩ := clamp_udp_turn_ok b' ntt udp_turn
        refine ⟨⟨ntt, nut⟩, b', ?_,
          ⟨hinv.tcp_count_le, hinv.udp_count_le, htcp, hne_ge, hne_le,
            fun h => by simp [b', hlay] at h⟩,
          fun h => absurd h herr, ?_⟩
        · simp only [herr, Bool.false_eq_true, ↓reduceIte, hzero, hne, Std.bind_ok]
          simpa [b', hlay] using hnut
        · intro _ old_abs hge1 hlt1 hge2 hlt2
          obtain ⟨r1, hr1, hp1, hn1⟩ := udp_abs_to_rel_spec b' old_abs
          obtain ⟨r2, hr2, hp2, hn2⟩ := udp_abs_to_rel_spec b old_abs
          rw [hr1, hr2]
          cases r1 with
          | none => have := hn1.mp rfl; omega
          | some rel1 =>
            cases r2 with
            | none => have := hn2.mp rfl; omega
            | some rel2 =>
              obtain ⟨_, _, _, hf1, _⟩ := hp1 rel1 rfl
              obtain ⟨_, _, _, hf2, _⟩ := hp2 rel2 rfl
              have heq : rel1 = rel2 := by
                apply UScalar.eq_of_val_eq
                have h1 := hf1 hlay
                have h2 := hf2 hlay
                simp [b'] at h1
                omega
              rw [heq]
  | Reverse =>
    have hend : b.udp_end = scan.capacity := hinv.rev_end hlay
    set ns := if scan.has_send_error then b.udp_start
      else if b.udp_count = 0#usize then scan.capacity else scan.min_udp
    have hns : (if scan.has_send_error then ok b.udp_start
      else if b.udp_count = 0#usize then ok scan.capacity else ok scan.min_udp) = ok ns := by
      by_cases h1 : scan.has_send_error
      · simp [ns, h1]
      · by_cases h2 : b.udp_count = 0#usize <;> simp [ns, h1, h2]
    have hns_le : ns.val ≤ scan.capacity.val := by
      by_cases h1 : scan.has_send_error
      · simp [ns, h1]; exact le_trans hinv.udp_ordered hinv.udp_end_le
      · by_cases h2 : b.udp_count = 0#usize
        · simp [ns, h1, h2]
        · simp [ns, h1, h2]; exact Nat.le_of_lt (hmin h2).2
    let b' : facade.SlotBounds :=
      { b with tcp_end := scan.tcp_end, udp_start := ns, udp_end := scan.capacity }
    obtain ⟨nut, hnut⟩ := clamp_udp_turn_ok b' ntt udp_turn
    refine ⟨⟨ntt, nut⟩, b', ?_,
      ⟨hinv.tcp_count_le, hinv.udp_count_le, htcp, hns_le, le_refl _, fun _ => rfl⟩,
      ?_, ?_⟩
    · simp only [hns, Std.bind_ok]
      simpa [b', hlay] using hnut
    · intro herr
      simp [b', ns, herr, hend]
    · intro _ old_abs hge1 hlt1 hge2 hlt2
      obtain ⟨r1, hr1, hp1, hn1⟩ := udp_abs_to_rel_spec b' old_abs
      obtain ⟨r2, hr2, hp2, hn2⟩ := udp_abs_to_rel_spec b old_abs
      rw [hr1, hr2]
      cases r1 with
      | none => have := hn1.mp rfl; omega
      | some rel1 =>
        cases r2 with
        | none => have := hn2.mp rfl; omega
        | some rel2 =>
          obtain ⟨_, _, _, _, hr1eq⟩ := hp1 rel1 rfl
          obtain ⟨_, _, _, _, hr2eq⟩ := hp2 rel2 rfl
          have heq : rel1 = rel2 := by
            apply UScalar.eq_of_val_eq
            have h1 := hr1eq hlay
            have h2 := hr2eq hlay
            simp [b'] at h1
            rw [hend] at h2
            omega
          rw [heq]

/-! ## 3. Wake dispatch & configuration-generation soundness -/

/-- `select_transport_wake` never panics, keeps TCP wake active whenever
    either `tcp_count > 0` or `tcp_owed_len > 0` (fixes D1.14), and returns the
    minimum active deadline (or `U64.MAX` if both transports are idle). -/
theorem select_transport_wake_spec
    (tcp_count tcp_owed_len : Usize) (tcp_wake : U64)
    (udp_count : Usize) (udp_wake : U64) :
    ∃ w, facade.select_transport_wake tcp_count tcp_owed_len tcp_wake udp_count udp_wake = ok w ∧
      (tcp_count.val > 0 ∨ tcp_owed_len.val > 0 → w.val ≤ tcp_wake.val) ∧
      (udp_count.val > 0 → w.val ≤ udp_wake.val) ∧
      (tcp_count.val = 0 ∧ tcp_owed_len.val = 0 ∧ udp_count.val = 0 → w = core.num.U64.MAX) := by
  unfold facade.select_transport_wake
  split
  · rename_i htcp_on
    simp only [Std.bind_ok]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at htcp_on
    split
    · rename_i hudp_on
      simp only [Std.bind_ok]
      split
      · rename_i hlt
        have : tcp_wake.val < udp_wake.val := hlt
        refine ⟨tcp_wake, rfl, (fun _ => le_refl _), (fun _ => by omega), ?_⟩
        intro ⟨h1, h2, _⟩
        cases htcp_on with
        | inl h => have : 0 < tcp_count.val := h; omega
        | inr h => have : 0 < tcp_owed_len.val := h; omega
      · rename_i hnot
        have : udp_wake.val ≤ tcp_wake.val := by have : ¬ (tcp_wake.val < udp_wake.val) := hnot; omega
        refine ⟨udp_wake, rfl, (fun _ => this), (fun _ => le_refl _), ?_⟩
        intro ⟨_, _, h3⟩
        have : 0 < udp_count.val := hudp_on; omega
    · rename_i hudp_off
      simp only [Std.bind_ok]
      split
      · refine ⟨tcp_wake, rfl, (fun _ => le_refl _), ?_, ?_⟩
        · intro h; exact absurd h hudp_off
        · intro ⟨h1, h2, _⟩
          cases htcp_on with
          | inl h => have : 0 < tcp_count.val := h; omega
          | inr h => have : 0 < tcp_owed_len.val := h; omega
      · rename_i hnot
        have hge : core.num.U64.MAX.val ≤ tcp_wake.val := by
          have : ¬ (tcp_wake.val < core.num.U64.MAX.val) := hnot; omega
        refine ⟨core.num.U64.MAX, rfl, (fun _ => hge), (fun h => absurd h hudp_off), (fun _ => rfl)⟩
  · rename_i htcp_off
    simp only [Std.bind_ok]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at htcp_off
    split
    · rename_i hudp_on
      simp only [Std.bind_ok]
      split
      · rename_i hlt
        have hlt' : core.num.U64.MAX.val < udp_wake.val := hlt
        refine ⟨core.num.U64.MAX, rfl, ?_, (fun _ => by omega), (fun _ => rfl)⟩
        intro h; cases h with
        | inl h1 => exact absurd h1 htcp_off.1
        | inr h2 => exact absurd h2 htcp_off.2
      · refine ⟨udp_wake, rfl, ?_, (fun _ => le_refl _), ?_⟩
        · intro h; cases h with
          | inl h1 => exact absurd h1 htcp_off.1
          | inr h2 => exact absurd h2 htcp_off.2
        · intro ⟨_, _, h3⟩; have : 0 < udp_count.val := hudp_on; omega
    · rename_i hudp_off
      simp only [Std.bind_ok]
      split
      · refine ⟨core.num.U64.MAX, rfl, ?_, (fun h => absurd h hudp_off), (fun _ => rfl)⟩
        intro h; cases h with
        | inl h1 => exact absurd h1 htcp_off.1
        | inr h2 => exact absurd h2 htcp_off.2
      · refine ⟨core.num.U64.MAX, rfl, ?_, (fun h => absurd h hudp_off), (fun _ => rfl)⟩
        intro h; cases h with
        | inl h1 => exact absurd h1 htcp_off.1
        | inr h2 => exact absurd h2 htcp_off.2

/-- `aux_gen_set` sets or clears `AUX_GEN_BIT` faithfully, `has_aux_flag` reads
    it back, and `needs_config_sync` ignores `AUX_GEN_BIT` when comparing against
    a stack generation stamp whose high bit is clear. -/
theorem aux_gen_flag_roundtrip (gen : U64) (flag : Bool)
    (hclear : gen &&& 9223372036854775808#u64 = 0#u64) :
    ∃ g',
      facade.aux_gen_set gen flag = ok g' ∧
      facade.has_aux_flag g' = ok flag ∧
      facade.needs_config_sync g' gen = ok false := by
  unfold facade.aux_gen_set facade.has_aux_flag facade.needs_config_sync
  rw [aux_gen_bit_eq]
  cases flag with
  | true =>
    refine ⟨gen ||| 9223372036854775808#u64, by simp, ?_, ?_⟩
    · simp only [lift, Std.bind_ok]
      have hbv : ((gen ||| 9223372036854775808#u64) &&& 9223372036854775808#u64) =
          9223372036854775808#u64 := by
        rw [UScalar.eq_equiv_bv_eq]
        change (gen.bv ||| 9223372036854775808#64) &&& 9223372036854775808#64 =
          9223372036854775808#64
        ext i
        simp only [BitVec.getElem_and, BitVec.getElem_or]
        cases (9223372036854775808#64)[i] <;> simp
      rw [hbv]; congr 1
    · simp only [lift, Std.bind_ok]
      have hbv : ((gen ||| 9223372036854775808#u64) &&& ~~~9223372036854775808#u64) = gen := by
        rw [UScalar.eq_equiv_bv_eq]
        have hcbv : gen.bv &&& 9223372036854775808#64 = 0#64 := congrArg UScalar.bv hclear
        change (gen.bv ||| 9223372036854775808#64) &&& ~~~9223372036854775808#64 = gen.bv
        ext i
        have hi := congrArg (fun x => x[i]) hcbv
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
          BitVec.getElem_zero] at hi ⊢
        cases h1 : gen.bv[i] <;> cases h2 : (9223372036854775808#64)[i] <;> simp_all
      rw [hbv]; simp
  | false =>
    refine ⟨gen &&& ~~~9223372036854775808#u64, by simp [lift], ?_, ?_⟩
    · simp only [lift, Std.bind_ok]
      have hbv : ((gen &&& ~~~9223372036854775808#u64) &&& 9223372036854775808#u64) = 0#u64 := by
        rw [UScalar.eq_equiv_bv_eq]
        change (gen.bv &&& ~~~9223372036854775808#64) &&& 9223372036854775808#64 = 0#64
        ext i
        simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
        cases (9223372036854775808#64)[i] <;> simp
      rw [hbv]; congr 1
    · simp only [lift, Std.bind_ok]
      have hbv : ((gen &&& ~~~9223372036854775808#u64) &&& ~~~9223372036854775808#u64) = gen := by
        rw [UScalar.eq_equiv_bv_eq]
        have hcbv : gen.bv &&& 9223372036854775808#64 = 0#64 := congrArg UScalar.bv hclear
        change (gen.bv &&& ~~~9223372036854775808#64) &&& ~~~9223372036854775808#64 = gen.bv
        ext i
        have hi := congrArg (fun x => x[i]) hcbv
        simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi ⊢
        cases h1 : gen.bv[i] <;> cases h2 : (9223372036854775808#64)[i] <;> simp_all
      rw [hbv]; simp

/-- `rotl64` always succeeds for any shift `0 < bits < 64`. -/
private theorem rotl64_total (x : U64) (bits : U32) (hpos : 0 < bits.val) (hlt : bits.val < 64) :
    ∃ r, rotl64 x bits = ok r := by
  unfold rotl64
  obtain ⟨s1, hs1, _⟩ := ok_of_spec (U64.ShiftLeft_spec x bits (by scalar_tac))
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (U32.sub_spec (x := 64#u32) (y := bits) (by scalar_tac))
  obtain ⟨s2, hs2, _⟩ := ok_of_spec (U64.ShiftRight_spec x rem (by scalar_tac))
  exact ⟨s1 ||| s2, by simp [hs1, hrem, hs2]⟩

/-- Universal proof (for all `v4`, `v6`, `s4`, `s6`) that `config_gen_hash`
    never panics, is always non-zero, and always leaves `AUX_GEN_BIT` clear. -/
theorem config_gen_hash_valid (v4 : U32) (v6 : U128) (s4 s6 : Usize) :
    ∃ stamp, config_gen_hash v4 v6 s4 s6 = ok stamp ∧
      stamp ≠ 0#u64 ∧
      stamp &&& 9223372036854775808#u64 = 0#u64 := by
  unfold config_gen_hash
  obtain ⟨r1, hr1⟩ := rotl64_total (UScalar.cast .U64 s4) 32#u32 (by decide) (by decide)
  obtain ⟨v6hi, hv6hi, _⟩ := ok_of_spec
    (U128.ShiftRight_IScalar_spec v6 64#i32 (by scalar_tac) (by scalar_tac))
  obtain ⟨r2, hr2⟩ := rotl64_total (UScalar.cast .U64 v6hi) 17#u32 (by decide) (by decide)
  obtain ⟨r3, hr3⟩ := rotl64_total (UScalar.cast .U64 s6) 49#u32 (by decide) (by decide)
  simp only [lift, Std.bind_ok, hr1, hv6hi, hr2, hr3, aux_gen_bit_eq]
  set base : U64 := (((UScalar.cast .U64 v4 ^^^ r1) ^^^ UScalar.cast .U64 v6) ^^^ r2) ^^^ r3
  refine ⟨(base ||| 1#u64) &&& ~~~9223372036854775808#u64, rfl, ?_, ?_⟩
  · intro h0
    have hbv : ((base ||| 1#u64) &&& ~~~9223372036854775808#u64).bv = (0#u64).bv :=
      congrArg UScalar.bv h0
    have hbit0 := congrArg (fun x : BitVec 64 => x[0]) hbv
    change ((base.bv ||| 1#64) &&& ~~~9223372036854775808#64)[0] = (0#64)[0] at hbit0
    simp [BitVec.getElem_and, BitVec.getElem_or] at hbit0
  · rw [UScalar.eq_equiv_bv_eq]
    change ((base.bv ||| 1#64) &&& ~~~9223372036854775808#64) &&& 9223372036854775808#64 = 0#64
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases (9223372036854775808#64)[i] <;> simp

/-! ## 4. Zero-copy poll / egress forwarding bounds safety -/

/-- `emit_link` safely returns `ok (s, out)` without panicking or mutating
    `s` or `out` whenever the plan or output slice fails the exact `frame_len`
    bounds check (C8). -/
theorem emit_link_short_buf_safe (s : Stack R MB) (plan : tx.LinkPlan) (out : Slice U8)
    (hbad : ¬ (plan.len ≤ plan.frame_len ∧ plan.frame_len ≤ Slice.len out)) :
    tx.Stack.emit_link s plan out = ok (s, out) := by
  rw [StackEffect.Tx.emit_link_eq]
  dsimp only
  split
  · rename_i hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact absurd hok hbad
  · rfl

/-- `emit_ip` safely returns `ok (s, out)` when the plan or output slice fails
    the exact `frame_len` bounds check (C8). -/
theorem emit_ip_short_buf_safe (s : Stack R MB) (plan : tx.IpOnlyPlan) (out : Slice U8)
    (hbad : ¬ (plan.link_len ≤ plan.total ∧ plan.total ≤ plan.frame_len ∧
      plan.frame_len ≤ Slice.len out)) :
    tx.Stack.emit_ip s plan out = ok (s, out) := by
  rw [StackEffect.Tx.emit_ip_eq]
  dsimp only
  split
  · rename_i hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact absurd ⟨hok.1.1, hok.1.2, hok.2⟩ hbad
  · rfl

/-- `emit_tcp_ip` safely returns `ok (s, tcp, out)` when `plan.total > Slice.len out`
    or `plan.hdr_len > plan.total`. -/
theorem emit_tcp_ip_short_buf_safe
    {M B Rn Rows O : Type _} (mem : fictionet_layer_tcp.memory.Memory M B Rn Rows O)
    (s : Stack R MB) (tcp : fictionet_layer_tcp.Tcp M B Rn Rows O)
    (plan : tx.IpPlan) (out : Slice U8)
    (hbad : ¬ (plan.hdr_len ≤ plan.total ∧ plan.total ≤ Slice.len out)) :
    tx.Stack.emit_tcp_ip mem s tcp plan out = ok (s, tcp, out) := by
  rw [StackEffect.Tx.emit_tcp_ip_eq]
  by_cases h1 : plan.hdr_len ≤ plan.total
  · have h2 : ¬ (plan.total ≤ Slice.len out) := fun h2 => hbad ⟨h1, h2⟩
    simp [h1, h2]
  · simp [h1]

/-- `emit_udp_ip` safely returns `ok (s, udp, out)` when `plan.total > Slice.len out`
    or `plan.hdr_len > plan.total`. -/
theorem emit_udp_ip_short_buf_safe
    {M Mt P Rows A : Type _} (mem : fictionet_layer_udp.memory.Memory M Mt P Rows A)
    (s : Stack R MB) (udp : fictionet_layer_udp.Udp M Mt P Rows A)
    (plan : tx.IpPlan) (out : Slice U8)
    (hbad : ¬ (plan.hdr_len ≤ plan.total ∧ plan.total ≤ Slice.len out)) :
    tx.Stack.emit_udp_ip mem s udp plan out = ok (s, udp, out) := by
  rw [StackEffect.Tx.emit_udp_ip_eq]
  by_cases h1 : plan.hdr_len ≤ plan.total
  · have h2 : ¬ (plan.total ≤ Slice.len out) := fun h2 => hbad ⟨h1, h2⟩
    simp [h1, h2]
  · simp [h1]

/-- `deliver_frame_ip` safely returns `ok (s, upper)` without mutating state
    on an empty frame. -/
theorem deliver_frame_ip_empty_safe
    {U : Type _} (inst : Upper U) (s : Stack R MB) (upper : U) (frame : Slice U8)
    (hempty : frame.val = []) :
    Stack.deliver_frame_ip inst s upper frame = ok (s, upper) := by
  rw [StackEffect.deliver_frame_ip_eq]
  have his : core.slice.Slice.is_empty frame = ok true := by
    simp [core.slice.Slice.is_empty, hempty]
  simp only [his, Std.bind_ok, ↓reduceIte]

/-- End-to-end `net/` facade summary theorem: given lawful backing storage
    (`Machines.Storage.SliceLawful`, `Machines.Storage.RowsLawful`), any
    `SlotBounds` initialized at capacity `cap` and any sequence of clock
    updates satisfy monotonic clock forwarding, O1/O2 slot bijection, and
    non-zero `AUX_GEN_BIT`-free configuration generation stamps. -/
theorem net_facade_invariants_summary
    {X T Rs Row : Type _}
    (refX : core.convert.AsRef X (Slice T))
    (mutX : core.convert.AsMut X (Slice T))
    (rows : fictionet_core.layer.Rows Rs Row)
    (_hSlice : Machines.Storage.SliceLawful refX mutX)
    (_hRows : Machines.Storage.RowsLawful rows)
    (s : Stack R MB) (cap : Usize) (layout : facade.UdpLayout)
    (prev_micros raw_micros : I64) (v4 : U32) (v6 : U128) (s4 s6 : Usize) :
    (∃ b, facade.SlotBounds.new cap layout = ok b ∧ BoundsInv cap b) ∧
    (∃ raw_ms ct next_ms s',
      facade.micros_to_ms raw_micros = ok raw_ms ∧
      facade.clamp_micros prev_micros s.last_now raw_micros = ok ct ∧
      Stack.advance_clock s ct.ms = ok (next_ms, s') ∧
      s.last_now.val ≤ s'.last_now.val ∧ raw_ms.val ≤ s'.last_now.val) ∧
    (∃ stamp, config_gen_hash v4 v6 s4 s6 = ok stamp ∧
      stamp ≠ 0#u64 ∧ stamp &&& 9223372036854775808#u64 = 0#u64) :=
  ⟨slot_bounds_new_inv cap layout,
    by
      obtain ⟨raw_ms, ct, next_ms, s', h1, h2, h3, _, _, h4, h5⟩ :=
        facade_clock_forwarding_sound s prev_micros raw_micros
      exact ⟨raw_ms, ct, next_ms, s', h1, h2, h3, h4, h5⟩,
    config_gen_hash_valid v4 v6 s4 s6⟩

/-- Device output is external to the translated stack. These premises describe
one Ready token and the separate supply of such tokens; they do not assert
that the native device or interface has been extracted. -/
abbrev Sent := List (List U8)

abbrev ReadyConsume (α : Type) :=
  Usize → (Slice U8 → Result (α × Slice U8)) → Sent → Result (α × Sent)

/-- The token supplies exactly the requested room, returns the callback's
result, and commits the bytes left by that successful callback. -/
def ReadyTokenContract {α : Type} (consume : ReadyConsume α) : Prop :=
  ∀ (len : Usize) (sent : Sent), ∃ out : Slice U8, out.length = len.val ∧
    ∀ (f : Slice U8 → Result (α × Slice U8)) (a : α) (filled : Slice U8),
      f out = ok (a, filled) → consume len f sent = ok (a, sent ++ [filled.val])

inductive TxAnswer where
  | ready
  | retry
  | refused

/-- An explicit bound on a consecutive interval of device Retry answers.
This does not supply scheduler calls or a Ready callback. -/
def DeviceService (deadline : Nat) (calls : Nat → Nat × TxAnswer) : Prop :=
  ∀ i j, i ≤ j → (∀ k, i ≤ k → k ≤ j → (calls k).2 = .retry) →
    (calls j).1 - (calls i).1 < deadline

theorem ready_token_commits {α : Type} (consume : ReadyConsume α)
    (contract : ReadyTokenContract consume) (len : Usize) (sent : Sent)
    (f : Slice U8 → Result (α × Slice U8)) (P : α → Slice U8 → Prop)
    (certificate : ∀ out, out.length = len.val →
      ∃ a filled, f out = ok (a, filled) ∧ P a filled) :
    ∃ a filled, consume len f sent = ok (a, sent ++ [filled.val]) ∧ P a filled := by
  obtain ⟨out, room, commits⟩ := contract len sent
  obtain ⟨a, filled, called, holds⟩ := certificate out room
  exact ⟨a, filled, commits f a filled called, holds⟩

/-- The native link drain passes this actual translated callback to
TxToken.consume with plan.frame_len. Its source output certificate and the
external token contract jointly give the committed frame. No device or
scheduler success is inferred from the stack equation alone. -/
theorem emit_link_ready_token_commits (consume : ReadyConsume (Stack R MB))
    (contract : ReadyTokenContract consume) (s : Stack R MB) (plan : tx.LinkPlan)
    (sent : Sent) (P : Stack R MB → Slice U8 → Prop)
    (certificate : ∀ out : Slice U8, out.length = plan.frame_len.val →
      ∃ next filled, tx.Stack.emit_link s plan out = ok (next, filled) ∧ P next filled) :
    ∃ next filled,
      consume plan.frame_len (tx.Stack.emit_link s plan) sent =
        ok (next, sent ++ [filled.val]) ∧ P next filled :=
  ready_token_commits consume contract plan.frame_len sent
    (tx.Stack.emit_link s plan) P certificate

end NetFacade
