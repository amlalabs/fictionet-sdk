import TcpEngineRefines.Retain
import TcpEngineRefines.DropFrom

/-! # The receive window as the spec's `ready`, `rcvNext` and `held`

`receive.Window` stands for three fields of `TcpSpec.Tcb`. Receive
positions are spec positions plus `2^32` (`control.RECEIVE_BASE`):

- `readyList w`: the `ready` octets from `start`, in order (`Tcb.ready`);
- `nextPos w`: `start + ready` less `2^32` (`Tcb.rcvNext`);
- `heldList w`: `(position, octet)` for each held position from the next
  one to the end of the window, in window order (`Tcb.held`, whose order
  the spec does not fix; the relation will hold it up to order).

`drain_refines` states `drain` against `TcpSpec.drain` on these values,
and `drop_from_refines` states `drop_from` against the filter
`TcpSpec.receiveData` applies to `held` below the FIN.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- An octet as the spec's. -/
def octet (b : U8) : UInt8 := UInt8.ofNat b.val

/-- The held positions of `[base, base + k)` with their octets, in order,
as spec positions. -/
def heldFrom (n : Nat) (l : List U64) (bytes : List U8) : Nat → Nat → List (Int × UInt8)
  | _, 0 => []
  | base, k + 1 =>
    if bitOf l (base % n) then
      (((base : Nat) : Int) - 2 ^ 32, octet (bytes.getD (base % n) 0#u8)) :: heldFrom n l bytes (base + 1) k
    else heldFrom n l bytes (base + 1) k

/-- `Tcb.held`: the held positions from the next one to the window's end. -/
def heldList {N WORDS : Usize} (w : receive.Window N WORDS) : List (Int × UInt8) :=
  heldFrom N.val w.held.val w.bytes.val (w.start.val + w.ready.val) (N.val - w.ready.val)

/-- `Tcb.ready`: the ready octets from `start`. -/
def readyList {N WORDS : Usize} (w : receive.Window N WORDS) : List UInt8 :=
  (List.range w.ready.val).map fun i => octet (w.bytes.val.getD ((w.start.val + i) % N.val) 0#u8)

/-- `Tcb.rcvNext`. -/
def nextPos {N WORDS : Usize} (w : receive.Window N WORDS) : Int :=
  ((w.start.val + w.ready.val : Nat) : Int) - 2 ^ 32

/-! ## `heldFrom` -/

theorem heldFrom_pos (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base e, e ∈ heldFrom n l bytes base k →
      ((base : Nat) : Int) - 2 ^ 32 ≤ e.1 ∧ e.1 < ((base + k : Nat) : Int) - 2 ^ 32 := by
  intro k
  induction k with
  | zero => intro base e h; simp [heldFrom] at h
  | succ k ih =>
    intro base e h
    unfold heldFrom at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · subst h; constructor <;> push_cast <;> omega
      · have := ih (base + 1) e h; constructor <;> push_cast at this ⊢ <;> omega
    · have := ih (base + 1) e h; constructor <;> push_cast at this ⊢ <;> omega

theorem heldFrom_congr (n : Nat) (l l' : List U64) (bytes : List U8) :
    ∀ k base, (∀ i, i < k → bitOf l' ((base + i) % n) = bitOf l ((base + i) % n)) →
      heldFrom n l' bytes base k = heldFrom n l bytes base k := by
  intro k
  induction k with
  | zero => intro base _; rfl
  | succ k ih =>
    intro base h
    unfold heldFrom
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, ih (base + 1) (fun i hi => by
      have := h (i + 1) (by omega); rwa [show base + (i + 1) = base + 1 + i by omega] at this)]

/-- `TcpSpec.drain` on the held list from `base`: it takes the octets of a
run of `t` set positions that ends at the fuel, at the list's end, or at a
clear position. -/
theorem drain_heldFrom (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ t f base k, t ≤ f → t ≤ k → (∀ i, i < t → bitOf l ((base + i) % n) = true) →
      (t = f ∨ t = k ∨ bitOf l ((base + t) % n) = false) →
      TcpSpec.drain f (((base : Nat) : Int) - 2 ^ 32) (heldFrom n l bytes base k) =
        ((List.range t).map (fun i => octet (bytes.getD ((base + i) % n) 0#u8)),
          (((base + t : Nat) : Int) - 2 ^ 32), heldFrom n l bytes (base + t) (k - t)) := by
  intro t
  induction t with
  | zero =>
    intro f base k _ _ _ hstop
    simp only [List.range_zero, List.map_nil, Nat.add_zero, Nat.sub_zero]
    cases f with
    | zero => rfl
    | succ f =>
      unfold TcpSpec.drain
      have none : (heldFrom n l bytes base k).find? (fun e => e.1 == ((base : Nat) : Int) - 2 ^ 32) = none := by
        rw [List.find?_eq_none]
        intro e he
        cases k with
        | zero => simp [heldFrom] at he
        | succ k =>
          have hb : bitOf l (base % n) = false := by
            rcases hstop with h | h | h
            · omega
            · omega
            · simpa using h
          unfold heldFrom at he
          rw [hb] at he
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          have := heldFrom_pos n l bytes k (base + 1) e he
          simp only [beq_iff_eq]
          push_cast at this
          omega
      rw [none]
  | succ t ih =>
    intro f base k hf hk hset hstop
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hb : bitOf l (base % n) = true := by have := hset 0 (by omega); simpa using this
    have cons : heldFrom n l bytes base (k + 1) =
        (((base : Nat) : Int) - 2 ^ 32, octet (bytes.getD (base % n) 0#u8)) ::
          heldFrom n l bytes (base + 1) k := by
      rw [heldFrom.eq_2]; simp only [hb, ↓reduceIte]
    have rest : (heldFrom n l bytes (base + 1) k).filter
        (fun e => e.1 != ((base : Nat) : Int) - 2 ^ 32) = heldFrom n l bytes (base + 1) k := by
      rw [List.filter_eq_self]
      intro e he
      have := heldFrom_pos n l bytes k (base + 1) e he
      simp only [bne_iff_ne, ne_eq]
      push_cast at this
      omega
    have ih' := ih f (base + 1) k (by omega) (by omega)
      (fun i hi => by have := hset (i + 1) (by omega); rwa [show base + (i + 1) = base + 1 + i by omega] at this)
      (by
        rcases hstop with h | h | h
        · left; omega
        · right; left; omega
        · right; right; rwa [show base + 1 + t = base + (t + 1) by omega])
    rw [cons]
    unfold TcpSpec.drain
    simp only [List.find?_cons, beq_self_eq_true, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, rest]
    rw [show ((base : Nat) : Int) - 2 ^ 32 + 1 = ((base + 1 : Nat) : Int) - 2 ^ 32 by push_cast; ring,
      ih', List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero, Prod.mk.injEq]
    refine ⟨?_, by congr 2; omega, by congr 1 <;> omega⟩
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 3
    omega

/-! ## `drain` -/

/-- RFC 9293 section 3.10.7.4 (`TcpSpec.drain`): on every window with its
shape, the Rust `drain` with fuel `fuel` does to the window's `ready`,
`rcvNext` and `held` what `TcpSpec.drain fuel rcvNext held` does: the
taken octets are appended to the ready text, the next position is the
spec's, and the held list is the spec's rest. -/
theorem drain_refines {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (fuel : U64) :
    ∃ (t : U64) (w' : receive.Window N WORDS),
      receive.Window.drain w fuel = ok (t, w') ∧ Shape w' ∧ RunsExact w' ∧
      readyList w' = readyList w ++ (TcpSpec.drain fuel.val (nextPos w) (heldList w)).1 ∧
      nextPos w' = (TcpSpec.drain fuel.val (nextPos w) (heldList w)).2.1 ∧
      heldList w' = (TcpSpec.drain fuel.val (nextPos w) (heldList w)).2.2 := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  obtain ⟨t, w1, r, hd, tle, tk, stop, sh', re'⟩ := drain_spec w sh re fuel
  have fits := tk.fits
  have spec := drain_heldFrom N.val w.held.val w.bytes.val t.val fuel.val (w.start.val + w.ready.val)
    (N.val - w.ready.val) tle (by omega) (fun i hi => tk.set _ (by omega) (by omega))
    (by
      by_cases h1 : t.val = fuel.val
      · left; exact h1
      · by_cases h2 : t.val = N.val - w.ready.val
        · right; left; exact h2
        · right; right
          have := stop (by omega)
          rw [tk.bits _ (by omega) (by omega)] at this
          simpa using this)
  refine ⟨t, { w1 with runs := r }, hd, sh', re', ?_, ?_, ?_⟩
  · unfold heldList nextPos at *
    rw [spec]
    unfold readyList
    show (List.range w1.ready.val).map _ = _
    rw [tk.ready, List.range_add, List.map_append, List.map_map, tk.bytes, tk.start]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 3
    omega
  · unfold heldList nextPos at *
    rw [spec]
    show ((w1.start.val + w1.ready.val : Nat) : Int) - 2 ^ 32 = _
    rw [tk.start, tk.ready]
    congr 2
    omega
  · unfold heldList nextPos at *
    rw [spec]
    show heldFrom N.val w1.held.val w1.bytes.val (w1.start.val + w1.ready.val) (N.val - w1.ready.val) = _
    rw [tk.start, tk.ready, tk.bytes, show w.start.val + (w.ready.val + t.val) =
      w.start.val + w.ready.val + t.val by omega,
      show N.val - (w.ready.val + t.val) = N.val - w.ready.val - t.val by omega]
    apply heldFrom_congr
    intro i hi
    rw [tk.bits _ (by omega) (by omega)]
    simp

#print axioms drain_refines
/-! ## `drop_from` -/

theorem heldFrom_filter (n : Nat) (l l' : List U64) (bytes : List U8) (c : Nat) :
    ∀ k base, (∀ i, i < k → bitOf l' ((base + i) % n) =
        (decide (base + i < c) && bitOf l ((base + i) % n))) →
      heldFrom n l' bytes base k =
        (heldFrom n l bytes base k).filter (fun e => decide (e.1 < ((c : Nat) : Int) - 2 ^ 32)) := by
  intro k
  induction k with
  | zero => intro base _; rfl
  | succ k ih =>
    intro base h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    have ih' := ih (base + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show base + (i + 1) = base + 1 + i by omega] at this)
    rw [heldFrom.eq_2, heldFrom.eq_2, h0, ih']
    by_cases hb : bitOf l (base % n) = true
    · by_cases hc : base < c
      · simp only [hb, hc, decide_true, Bool.and_self, ↓reduceIte, List.filter_cons]
        have : decide (((base : Nat) : Int) - 2 ^ 32 < ((c : Nat) : Int) - 2 ^ 32) = true := by
          simp only [decide_eq_true_eq]; omega
        simp only [this, ↓reduceIte]
      · simp only [hb, hc, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons]
        have : decide (((base : Nat) : Int) - 2 ^ 32 < ((c : Nat) : Int) - 2 ^ 32) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [this, Bool.false_eq_true, ↓reduceIte]
    · simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- RFC 9293 section 3.10.7.4 (`TcpSpec.receiveData` below a FIN at
`from`): `drop_from` leaves the ready text and the next position, and the
held list becomes the spec's `held.filter (fun e => e.1 < finAt)` with
`finAt` the FIN's spec position. -/
theorem drop_from_refines {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) («from» : U64) (hf : «from».val ≤ w.start.val + N.val) :
    ∃ w', receive.Window.drop_from w «from» = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      readyList w' = readyList w ∧ nextPos w' = nextPos w ∧
      heldList w' = (heldList w).filter
        (fun e => decide (e.1 < ((«from».val : Nat) : Int) - 2 ^ 32)) := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  obtain ⟨w', hd, sh', re', hs, hr, hb, hbits⟩ := drop_from_spec w sh re «from» hf
  refine ⟨w', hd, sh', re', ?_, ?_, ?_⟩
  · unfold readyList; rw [hs, hr, hb]
  · unfold nextPos; rw [hs, hr]
  · unfold heldList
    rw [hs, hr, hb]
    apply heldFrom_filter
    intro i hi
    rw [hbits _ (by omega) (by omega)]
    congr 1
    simp only [decide_eq_decide]
    omega

#print axioms drop_from_refines

end TcpEngineRefines
