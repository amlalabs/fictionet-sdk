import FictionetEngineDns.Groups.responder_rate_RateLimit
import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `RateLimit::new`, the one place proofs read it

`new` validates `config` (`1 ≤ window_s ≤ WINDOW_S_MAX`, `slip ≤ SLIP_MAX`,
`ipv4_prefix_bits ≤ 32`, `ipv6_prefix_bits ≤ 128`, and a non-empty accounts
table whenever `responses_per_second ≠ 0`), clears every account slot to
`Account::EMPTY` via `new_loop`, and returns `some { config, accounts }`.
`new_effect` states each outcome as `NewRun`, using `LoopFold` for the clearing
pass. This file is the only one that unfolds `responder.rate.RateLimit.new` or
names `responder.rate.RateLimit.new_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns Loop

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- One slot cleared by `new_loop`: slot `i` overwritten with `Account.EMPTY`. -/
def NewStep (i : Std.Usize) (rows rows' : Slice responder.rate.Account) : Prop :=
  Slice.update rows i responder.rate.Account.EMPTY = ok rows'

private theorem slice_update_len {α : Type} {s s' : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.update s i x = ok s') : Slice.len s' = Slice.len s := by
  by_cases hi : i.val < s.length
  · obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Slice.update_spec s i x hi)
    rw [hw, ok.injEq] at h
    subst h
    rw [hwv]
    apply UScalar.eq_of_val_eq
    simp
  · exfalso
    unfold Slice.update at h
    have hn : s.val[i.val]? = none := List.getElem?_eq_none (by simp [Slice.length] at hi ⊢; omega)
    rw [hn] at h
    have h1 : (ok s' : Result (Slice α)) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1
    simp at h1

private theorem new_loop_to_fold :
    ∀ (rows : Slice responder.rate.Account) (start : Std.Usize)
      (rows' : Slice responder.rate.Account),
      responder.rate.RateLimit.new_loop rows start = ok rows' →
      LoopFold (Slice.len rows) NewStep start rows rows' := by
  apply responder.rate.RateLimit.new_loop.fixpoint_induct
    (motive := fun f => ∀ rows start rows', f rows start = ok rows' →
      LoopFold (Slice.len rows) NewStep start rows rows')
  · exact Loop.answers_admissible2 (fun rows start rows' =>
      LoopFold (Slice.len rows) NewStep start rows rows')
  · intro f ih rows start rows' h
    dsimp only at h
    by_cases hlt : start < Slice.len rows
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨s, hupd, h⟩ := Library.bind_ok_inv h
      obtain ⟨at1, hinc, h⟩ := Library.bind_ok_inv h
      have hlen : Slice.len s = Slice.len rows := slice_update_len hupd
      have hrest := ih s at1 rows' h
      rw [hlen] at hrest
      exact .step (by scalar_tac) hupd hinc hrest
    · simp only [hlt, ↓reduceIte] at h
      rw [← Library.ok_inj h]
      exact .done (by scalar_tac)

private theorem new_loop_of_fold {n : Std.Usize} {start : Std.Usize}
    {rows rows' : Slice responder.rate.Account}
    (hlen : Slice.len rows = n)
    (run : LoopFold n NewStep start rows rows') :
    responder.rate.RateLimit.new_loop rows start = ok rows' := by
  induction run with
  | @done i acc past =>
    rw [responder.rate.RateLimit.new_loop]
    have hge : ¬ i < Slice.len acc := by rw [hlen]; scalar_tac
    simp only [hge, ↓reduceIte]
  | @step i i1 acc acc' r below st inc _ ih =>
    rw [responder.rate.RateLimit.new_loop]
    have hlt : i < Slice.len acc := by rw [hlen]; scalar_tac
    unfold NewStep at st
    simp only [hlt, ↓reduceIte, st, inc, bind_ok]
    exact ih ((slice_update_len st).trans hlen)

private theorem new_loop_iff (rows : Slice responder.rate.Account) (start : Std.Usize)
    (rows' : Slice responder.rate.Account) :
    responder.rate.RateLimit.new_loop rows start = ok rows' ↔
      LoopFold (Slice.len rows) NewStep start rows rows' :=
  ⟨new_loop_to_fold rows start rows', new_loop_of_fold rfl⟩

/-- Whether `config` passes the window, slip and prefix-bit bounds. -/
def ConfigValid (config : responder.rate.RateConfig) : Prop :=
  config.window_s ≠ 0#u32 ∧
  config.window_s ≤ responder.rate.WINDOW_S_MAX ∧
  config.slip ≤ responder.rate.SLIP_MAX ∧
  config.ipv4_prefix_bits ≤ 32#u8 ∧
  config.ipv6_prefix_bits ≤ 128#u8

/-- A run of `RateLimit::new` with `config` and `accounts`. -/
inductive NewRun {T : Type}
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (config : responder.rate.RateConfig) (accounts : T) :
    Option (responder.rate.RateLimit T) → Prop
  /-- `window_s` is zero or exceeds `WINDOW_S_MAX`. -/
  | badWindow (invalid : config.window_s = 0#u32 ∨ config.window_s > responder.rate.WINDOW_S_MAX) :
      NewRun asMut config accounts none
  /-- `window_s` is valid, but `slip` or prefix bits exceed their maximum. -/
  | badParam
      (win_ne : config.window_s ≠ 0#u32)
      (win_le : config.window_s ≤ responder.rate.WINDOW_S_MAX)
      (invalid : config.slip > responder.rate.SLIP_MAX ∨
        config.ipv4_prefix_bits > 32#u8 ∨ config.ipv6_prefix_bits > 128#u8) :
      NewRun asMut config accounts none
  /-- Rate limiting is enabled (`responses_per_second ≠ 0`) with an empty table. -/
  | emptyTable {rows : Slice responder.rate.Account}
      {back : Slice responder.rate.Account → T}
      (valid : ConfigValid config)
      (view : asMut.as_mut accounts = ok (rows, back))
      (enabled : config.responses_per_second ≠ 0#u32)
      (zero : Slice.len rows = 0#usize) :
      NewRun asMut config accounts none
  /-- Valid configuration and table: all slots cleared to `Account.EMPTY`. -/
  | created {rows rows' : Slice responder.rate.Account}
      {back : Slice responder.rate.Account → T}
      (valid : ConfigValid config)
      (view : asMut.as_mut accounts = ok (rows, back))
      (has_room : config.responses_per_second = 0#u32 ∨ Slice.len rows ≠ 0#usize)
      (cleared : LoopFold (Slice.len rows) NewStep 0#usize rows rows') :
      NewRun asMut config accounts (some { config, accounts := back rows' })

private theorem bool_or_true_iff (a b : Prop) [Decidable a] [Decidable b] :
    (decide a || decide b) = true ↔ a ∨ b := by
  simp only [Bool.or_eq_true, decide_eq_true_eq]

private theorem bool_or_false_iff (a b : Prop) [Decidable a] [Decidable b] :
    (decide a || decide b) = false ↔ ¬ a ∧ ¬ b := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]

/-- The effect lemma of `RateLimit::new`. -/
theorem new_effect {T : Type}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (config : responder.rate.RateConfig) (accounts : T)
    (out : Option (responder.rate.RateLimit T)) :
    responder.rate.RateLimit.new asRef asMut config accounts = ok out ↔
      NewRun asMut config accounts out := by
  unfold responder.rate.RateLimit.new
  constructor
  · intro h
    by_cases hw : (decide (config.window_s = 0#u32) ||
        decide (config.window_s > responder.rate.WINDOW_S_MAX)) = true
    · simp only [hw, ↓reduceIte] at h
      rw [← Library.ok_inj h]
      exact .badWindow ((bool_or_true_iff _ _).mp hw)
    · have hwf : (decide (config.window_s = 0#u32) ||
          decide (config.window_s > responder.rate.WINDOW_S_MAX)) = false := by
        cases h0 : (decide (config.window_s = 0#u32) ||
          decide (config.window_s > responder.rate.WINDOW_S_MAX))
        · rfl
        · exact absurd h0 hw
      obtain ⟨hw_ne, hw_ngt⟩ := (bool_or_false_iff _ _).mp hwf
      have hw_le : config.window_s ≤ responder.rate.WINDOW_S_MAX := by scalar_tac
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hp : ((decide (config.slip > responder.rate.SLIP_MAX) ||
          decide (config.ipv4_prefix_bits > 32#u8)) ||
          decide (config.ipv6_prefix_bits > 128#u8)) = true
      · simp only [hp, ↓reduceIte] at h
        rw [← Library.ok_inj h]
        have hpor : config.slip > responder.rate.SLIP_MAX ∨
            config.ipv4_prefix_bits > 32#u8 ∨ config.ipv6_prefix_bits > 128#u8 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
          rcases hp with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        exact .badParam hw_ne hw_le hpor
      · have hpf : ((decide (config.slip > responder.rate.SLIP_MAX) ||
            decide (config.ipv4_prefix_bits > 32#u8)) ||
            decide (config.ipv6_prefix_bits > 128#u8)) = false := by
          cases h0 : ((decide (config.slip > responder.rate.SLIP_MAX) ||
            decide (config.ipv4_prefix_bits > 32#u8)) ||
            decide (config.ipv6_prefix_bits > 128#u8))
          · rfl
          · exact absurd h0 hp
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpf
        obtain ⟨⟨hsl_ngt, hv4_ngt⟩, hv6_ngt⟩ := hpf
        have hpf' : ((decide (config.slip > responder.rate.SLIP_MAX) ||
            decide (config.ipv4_prefix_bits > 32#u8)) ||
            decide (config.ipv6_prefix_bits > 128#u8)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨hsl_ngt, hv4_ngt⟩, hv6_ngt⟩
        simp only [hpf', Bool.false_eq_true, ↓reduceIte] at h
        have hvalid : ConfigValid config :=
          ⟨hw_ne, hw_le, by scalar_tac, by scalar_tac, by scalar_tac⟩
        obtain ⟨⟨rows, back⟩, hview, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        by_cases hempty : ((config.responses_per_second != 0#u32) &&
            decide (Slice.len rows = 0#usize)) = true
        · simp only [hempty, ↓reduceIte] at h
          rw [← Library.ok_inj h]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hempty
          exact .emptyTable hvalid hview hempty.1 hempty.2
        · have hef : ((config.responses_per_second != 0#u32) &&
              decide (Slice.len rows = 0#usize)) = false := by
            cases h0 : ((config.responses_per_second != 0#u32) &&
              decide (Slice.len rows = 0#usize))
            · rfl
            · exact absurd h0 hempty
          simp only [hef, Bool.false_eq_true, ↓reduceIte] at h
          have hroom : config.responses_per_second = 0#u32 ∨ Slice.len rows ≠ 0#usize := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at hef
            exact hef
          obtain ⟨rows', hloop, h⟩ := Library.bind_ok_inv h
          rw [← Library.ok_inj h]
          exact .created hvalid hview hroom ((new_loop_iff rows 0#usize rows').mp hloop)
  · intro run
    cases run with
    | badWindow invalid =>
      have hwb : (decide (config.window_s = 0#u32) ||
          decide (config.window_s > responder.rate.WINDOW_S_MAX)) = true :=
        (bool_or_true_iff _ _).mpr invalid
      simp only [hwb, ↓reduceIte]
    | badParam win_ne win_le invalid =>
      have hwb : (decide (config.window_s = 0#u32) ||
          decide (config.window_s > responder.rate.WINDOW_S_MAX)) = false :=
        (bool_or_false_iff _ _).mpr ⟨win_ne, by scalar_tac⟩
      have hpb : ((decide (config.slip > responder.rate.SLIP_MAX) ||
          decide (config.ipv4_prefix_bits > 32#u8)) ||
          decide (config.ipv6_prefix_bits > 128#u8)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases invalid with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      simp only [hwb, Bool.false_eq_true, ↓reduceIte, hpb]
    | @emptyTable rows back valid view enabled zero =>
      obtain ⟨hw_ne, hw_le, hsl_le, hv4_le, hv6_le⟩ := valid
      have hwb : (decide (config.window_s = 0#u32) ||
          decide (config.window_s > responder.rate.WINDOW_S_MAX)) = false :=
        (bool_or_false_iff _ _).mpr ⟨hw_ne, by scalar_tac⟩
      have hpb : ((decide (config.slip > responder.rate.SLIP_MAX) ||
          decide (config.ipv4_prefix_bits > 32#u8)) ||
          decide (config.ipv6_prefix_bits > 128#u8)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
      have heb : ((config.responses_per_second != 0#u32) &&
          decide (Slice.len rows = 0#usize)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨enabled, zero⟩
      simp only [hwb, Bool.false_eq_true, ↓reduceIte, hpb, view, bind_ok, uncurry_apply_pair, heb]
    | @created rows rows' back valid view has_room cleared =>
      obtain ⟨hw_ne, hw_le, hsl_le, hv4_le, hv6_le⟩ := valid
      have hwb : (decide (config.window_s = 0#u32) ||
          decide (config.window_s > responder.rate.WINDOW_S_MAX)) = false :=
        (bool_or_false_iff _ _).mpr ⟨hw_ne, by scalar_tac⟩
      have hpb : ((decide (config.slip > responder.rate.SLIP_MAX) ||
          decide (config.ipv4_prefix_bits > 32#u8)) ||
          decide (config.ipv6_prefix_bits > 128#u8)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
      have heb : ((config.responses_per_second != 0#u32) &&
          decide (Slice.len rows = 0#usize)) = false := by
        simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
        exact has_room
      have hloop := (new_loop_iff rows 0#usize rows').mpr cleared
      simp only [hwb, Bool.false_eq_true, ↓reduceIte, hpb, view, bind_ok, uncurry_apply_pair, heb,
        hloop]

end DnsEffect.Responder.Rate
