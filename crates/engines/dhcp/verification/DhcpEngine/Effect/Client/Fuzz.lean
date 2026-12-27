import FictionetEngineDhcp.Groups.Client_fuzz
import DhcpEngine.Effect.Result

/-! # `Client::fuzz`, the one place proofs read it

Form: Run + iff (`FuzzRun`, `fuzz_effect`).

`fuzz` moves the default T1 and T2 of a lease (the ones the server did not
give) later by one amount (`FuzzAmount`): none when the radius, a quarter of
the smaller gap around T2 (`fuzzRadius`), is zero; otherwise a `draw` below
the radius at the client's entropy index. Times missing T1, T2 or the expiry
stay as they are. `fuzz_effect` states a run as `FuzzRun`; it is the only
proof that unfolds `Client.fuzz`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A quarter of the smaller gap around T2 (`b`), between T1 (`a`) and the
expiry (`e`). -/
def fuzzRadius (a b e : U64) : Nat := min (b.val - a.val) (e.val - b.val) / 4

/-- What a timer moves by: the amount for a default timer, nothing for one
the server gave. -/
def fuzzedBy {α : Type _} (o : Option α) (f : U64) : Nat :=
  match o with
  | none => f.val
  | some _ => 0

/-- The amount `fuzz` moves default timers by, for radius `r`. -/
inductive FuzzAmount (c : Client B M V D W S OFFERS OUT) (entropy : E) (r : Nat) : U64 → Prop
  | still (h : r = 0) : FuzzAmount c entropy r 0#u64
  | drawn (i f : U64) (hr : r ≠ 0) (hi : i.val = r - 1)
      (draw : draw EInst entropy c.entropy_index i = ok f) : FuzzAmount c entropy r f

/-- A run of `Client::fuzz`: one constructor per outcome. -/
inductive FuzzRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (facts : Facts)
    (times : Times) : Times → Prop
  | unset (h : times.t1 = none ∨ times.t2 = none ∨ times.expires = none) :
      FuzzRun c entropy facts times times
  | fuzzed (a b e f t1 t2 : U64) (h1 : times.t1 = some a) (h2 : times.t2 = some b)
      (h3 : times.expires = some e) (amount : FuzzAmount EInst c entropy (fuzzRadius a b e) f)
      (ht1 : t1.val = a.val + fuzzedBy facts.renewal f)
      (ht2 : t2.val = b.val + fuzzedBy facts.rebinding f) :
      FuzzRun c entropy facts times { times with t1 := some t1, t2 := some t2 }

theorem fuzz_gap_ok (x y : U64) :
    ∃ d : U64, (if x >= y then x - y else ok 0#u64 : Result U64) = ok d ∧
      d.val = x.val - y.val := by
  by_cases h : x >= y
  · have hv : y.val ≤ x.val := h
    obtain ⟨d, hd, -⟩ := ok_of_spec (U64.sub_spec (x := x) (y := y) (by omega))
    have := sub_val hd
    exact ⟨d, by rw [ite_eq_left h]; exact hd, by omega⟩
  · have hv : ¬ y.val ≤ x.val := h
    have h0 : (0#u64).val = 0 := rfl
    exact ⟨0#u64, by rw [ite_eq_right h], by omega⟩

theorem fuzz_pick_ok (x y : U64) :
    ∃ d : U64, (if x <= y then ok x else ok y : Result U64) = ok d ∧
      d.val = min x.val y.val := by
  by_cases h : x <= y
  · have hv : x.val ≤ y.val := h
    exact ⟨x, by rw [ite_eq_left h], by omega⟩
  · have hv : ¬ x.val ≤ y.val := h
    exact ⟨y, by rw [ite_eq_right h], by omega⟩

theorem fuzz_quarter_ok (x : U64) :
    ∃ d : U64, (x / 4#u64 : Result U64) = ok d ∧ d.val = x.val / 4 := by
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.div_spec (x := x) (y := 4#u64) (by scalar_tac))
  exact ⟨d, hd, by simpa using hdv⟩

theorem fuzz_amount_iff (c : Client B M V D W S OFFERS OUT) (entropy : E) (radius f : U64) :
    (if radius = 0#u64 then ok 0#u64
      else do
        let i ← radius - 1#u64
        draw EInst entropy c.entropy_index i : Result U64) = ok f ↔
      FuzzAmount EInst c entropy radius.val f := by
  by_cases h0 : radius = 0#u64
  · have hv : radius.val = 0 := by rw [h0]; rfl
    rw [ite_eq_left h0]
    constructor
    · intro e
      rw [← ok_inj e]
      exact .still hv
    · intro run
      cases run with
      | still _ => rfl
      | drawn _ _ hr _ _ => exact absurd hv hr
  · have hv : radius.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have h1 : (1#u64).val = 1 := rfl
    rw [ite_eq_right h0]
    constructor
    · intro e
      obtain ⟨i, hi, hd⟩ := bind_eq_ok.mp e
      have := sub_val hi
      exact .drawn i f hv (by omega) hd
    · intro run
      cases run with
      | still h => exact absurd h hv
      | drawn i _ _ hi hd => exact bind_eq_ok.mpr ⟨i, (u64_sub_iff _ _ _).mpr (by omega), hd⟩

theorem fuzz_to_run {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times r : Times} (h : Client.fuzz asRef cl inst EInst c entropy facts times = ok r) :
    FuzzRun EInst c entropy facts times r := by
  obtain ⟨srv, t1o, t2o, exo⟩ := times
  unfold Client.fuzz at h
  dsimp only at h
  cases t1o with
  | none => dsimp only at h; rw [← ok_inj h]; exact .unset (Or.inl rfl)
  | some a =>
    dsimp only at h
    cases t2o with
    | none => dsimp only at h; rw [← ok_inj h]; exact .unset (Or.inr (Or.inl rfl))
    | some b =>
      dsimp only at h
      cases exo with
      | none => dsimp only at h; rw [← ok_inj h]; exact .unset (Or.inr (Or.inr rfl))
      | some e =>
        dsimp only at h
        obtain ⟨first, hfirst, h⟩ := bind_eq_ok.mp h
        obtain ⟨second, hsecond, h⟩ := bind_eq_ok.mp h
        obtain ⟨smaller, hsm, h⟩ := bind_eq_ok.mp h
        obtain ⟨radius, hrad, h⟩ := bind_eq_ok.mp h
        obtain ⟨f, hfz, h⟩ := bind_eq_ok.mp h
        obtain ⟨t1, ht1, h⟩ := bind_eq_ok.mp h
        obtain ⟨d1, hd1, hd1v⟩ := fuzz_gap_ok b a
        obtain ⟨d2, hd2, hd2v⟩ := fuzz_gap_ok e b
        have e1 := ok_inj (hfirst.symm.trans hd1)
        have e2 := ok_inj (hsecond.symm.trans hd2)
        subst e1 e2
        obtain ⟨d3, hd3, hd3v⟩ := fuzz_pick_ok first second
        have e3 := ok_inj (hsm.symm.trans hd3)
        subst e3
        obtain ⟨d4, hd4, hd4v⟩ := fuzz_quarter_ok smaller
        have e4 := ok_inj (hrad.symm.trans hd4)
        subst e4
        have hr : radius.val = fuzzRadius a b e := by
          unfold fuzzRadius; rw [hd4v, hd3v, hd1v, hd2v]
        have amount := (fuzz_amount_iff EInst c entropy radius f).mp hfz
        rw [hr] at amount
        have ht1v : t1.val = a.val + fuzzedBy facts.renewal f := by
          unfold fuzzedBy
          cases hren : facts.renewal with
          | none => rw [hren] at ht1; exact add_val ht1
          | some _ => rw [hren] at ht1; rw [← ok_inj ht1]; rfl
        cases hreb : facts.rebinding with
        | none =>
          rw [hreb] at h
          dsimp only at h
          obtain ⟨t2, ht2, h⟩ := bind_eq_ok.mp h
          rw [← ok_inj h]
          exact .fuzzed a b e f t1 t2 rfl rfl rfl amount ht1v
            (by unfold fuzzedBy; rw [hreb]; exact add_val ht2)
        | some _ =>
          rw [hreb] at h
          rw [← ok_inj h]
          exact .fuzzed a b e f t1 b rfl rfl rfl amount ht1v
            (by unfold fuzzedBy; rw [hreb]; rfl)

theorem fuzz_of_run {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times r : Times} (run : FuzzRun EInst c entropy facts times r) :
    Client.fuzz asRef cl inst EInst c entropy facts times = ok r := by
  cases run with
  | unset h =>
    obtain ⟨srv, t1o, t2o, exo⟩ := times
    dsimp only at h
    unfold Client.fuzz
    rcases h with h | h | h <;> subst h <;> (try cases t1o) <;> (try cases t2o) <;> rfl
  | fuzzed a b e f t1 t2 h1 h2 h3 amount ht1 ht2 =>
    obtain ⟨srv, t1o, t2o, exo⟩ := times
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    unfold Client.fuzz
    try dsimp only
    obtain ⟨d1, hd1, hd1v⟩ := fuzz_gap_ok b a
    refine bind_eq_ok.mpr ⟨d1, hd1, ?_⟩
    obtain ⟨d2, hd2, hd2v⟩ := fuzz_gap_ok e b
    refine bind_eq_ok.mpr ⟨d2, hd2, ?_⟩
    obtain ⟨d3, hd3, hd3v⟩ := fuzz_pick_ok d1 d2
    refine bind_eq_ok.mpr ⟨d3, hd3, ?_⟩
    obtain ⟨d4, hd4, hd4v⟩ := fuzz_quarter_ok d3
    refine bind_eq_ok.mpr ⟨d4, hd4, ?_⟩
    have hr : d4.val = fuzzRadius a b e := by
      unfold fuzzRadius; rw [hd4v, hd3v, hd1v, hd2v]
    refine bind_eq_ok.mpr ⟨f, (fuzz_amount_iff EInst c entropy d4 f).mpr (by rw [hr]; exact amount), ?_⟩
    have ht1' : facts.renewal = none → t1.val = a.val + f.val := fun hn => by
      rw [ht1]; unfold fuzzedBy; rw [hn]
    have ht1'' : facts.renewal ≠ none → t1 = a := fun hn => by
      apply UScalar.eq_of_val_eq
      rw [ht1]; unfold fuzzedBy
      cases hren : facts.renewal with
      | none => exact absurd hren hn
      | some _ => rfl
    have ht2' : facts.rebinding = none → t2.val = b.val + f.val := fun hn => by
      rw [ht2]; unfold fuzzedBy; rw [hn]
    have ht2'' : facts.rebinding ≠ none → t2 = b := fun hn => by
      apply UScalar.eq_of_val_eq
      rw [ht2]; unfold fuzzedBy
      cases hreb : facts.rebinding with
      | none => exact absurd hreb hn
      | some _ => rfl
    cases hren : facts.renewal with
    | none =>
      refine bind_eq_ok.mpr ⟨t1, (u64_add_iff _ _ _).mpr (ht1' hren), ?_⟩
      cases hreb : facts.rebinding with
      | none =>
        exact bind_eq_ok.mpr ⟨t2, (u64_add_iff _ _ _).mpr (ht2' hreb), rfl⟩
      | some _ =>
        rw [ht2'' (by rw [hreb]; exact Option.some_ne_none _)]
    | some _ =>
      rw [ht1'' (by rw [hren]; exact Option.some_ne_none _)]
      refine bind_eq_ok.mpr ⟨a, rfl, ?_⟩
      cases hreb : facts.rebinding with
      | none =>
        exact bind_eq_ok.mpr ⟨t2, (u64_add_iff _ _ _).mpr (ht2' hreb), rfl⟩
      | some _ =>
        rw [ht2'' (by rw [hreb]; exact Option.some_ne_none _)]

/-- The effect lemma of `Client::fuzz`. -/
theorem fuzz_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (facts : Facts)
    (times r : Times) :
    Client.fuzz asRef cl inst EInst c entropy facts times = ok r ↔
      FuzzRun EInst c entropy facts times r :=
  ⟨fuzz_to_run asRef cl inst EInst, fuzz_of_run asRef cl inst EInst⟩

end DhcpEffect
