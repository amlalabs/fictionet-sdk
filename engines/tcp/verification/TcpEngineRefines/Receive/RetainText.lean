import TcpEngineRefines.Receive.RetainFold
import TcpEngineRefines.Receive.Append

/-! # `retain_text`: one `retain` over the segment's text

RFC 9293 section 3.10.7.4, step seven, with SHLD-31. A segment's text is
one range, so `retain_text` calls `Window::retain` once over `[low, high)`
with the whole budget. `retain_text_spec` states the result: every bit
`NewPos` names for `[low, high)` is set, with the text's octet at
`q - first`, and nothing else changes.

`mem_heldFrom` and `heldFrom_pairwise` read the held list's membership and
order, for the spec comparison in `Receive/ReceiveText.lean`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The held list's members and order -/

theorem mem_heldFrom (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base e, e ∈ heldFrom n l bytes base k ↔
      ∃ i < k, bitOf l ((base + i) % n) = true ∧
        e = (((base + i : Nat) : Int) - 2 ^ 32, octet (bytes.getD ((base + i) % n) 0#u8)) := by
  intro k
  induction k with
  | zero => intro base e; simp [heldFrom]
  | succ k ih =>
    intro base e
    have shift : ∀ i, base + 1 + i = base + (i + 1) := fun i => by omega
    rw [heldFrom.eq_2]
    constructor
    · intro h
      have tail : e ∈ heldFrom n l bytes (base + 1) k → ∃ i < k + 1, bitOf l ((base + i) % n) = true ∧
          e = (((base + i : Nat) : Int) - 2 ^ 32, octet (bytes.getD ((base + i) % n) 0#u8)) := by
        intro h'
        obtain ⟨i, hi, hb, he⟩ := (ih (base + 1) e).mp h'
        exact ⟨i + 1, by omega, by rw [← shift]; exact hb, by rw [he, shift]⟩
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, by omega, by simpa using ‹bitOf l (base % n) = true›, by simp⟩
        · exact tail h
      · exact tail h
    · rintro ⟨i, hi, hb, rfl⟩
      cases i with
      | zero =>
        simp only [Nat.add_zero] at hb ⊢
        simp [hb]
      | succ i =>
        have m : (((base + (i + 1) : Nat) : Int) - 2 ^ 32,
            octet (bytes.getD ((base + (i + 1)) % n) 0#u8)) ∈ heldFrom n l bytes (base + 1) k :=
          (ih (base + 1) _).mpr ⟨i, by omega, by rw [shift]; exact hb, by rw [shift]⟩
        split
        · exact List.mem_cons_of_mem _ m
        · exact m

theorem heldFrom_pairwise (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base, (heldFrom n l bytes base k).Pairwise (fun a b => a.1 < b.1) := by
  intro k
  induction k with
  | zero => intro base; simp [heldFrom]
  | succ k ih =>
    intro base
    rw [heldFrom.eq_2]
    split
    · refine List.Pairwise.cons (fun e he => ?_) (ih (base + 1))
      have := heldFrom_pos n l bytes k (base + 1) e he
      simp only []
      omega
    · exact ih (base + 1)

/-- The held list holds each position once. -/
theorem heldList_nodup {N WORDS : Usize} (w : receive.Window N WORDS) :
    ((heldList w).map Prod.fst).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact (heldFrom_pairwise _ _ _ _ _).imp (fun h => by omega)


/-! ## `retain_text` -/

/-- An octet of a slice, read through `octet`: reading past the end gives
the spec's 0 on both sides. -/
theorem octet_getD (l : List U8) (i : Nat) : octet (l.getD i 0#u8) = (l.map octet).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- RFC 9293 section 3.10.7.4 and SHLD-31: `retain_text` over the bounds
`[low, high)` and `budget` is one `retain` of the segment's text over them.
It sets exactly the bits `NewPos` names for `[low, high)` and `budget`,
writes the text's octet at `q - first` at each, and changes nothing else. -/
theorem retain_text_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (p : types.Segment B)
    (f : Formed W.view (payloadOctets p.payload))
    (sh : Shape s.window) (re : RunsExact s.window) (first low high budget : U64)
    (hfl : first.val ≤ low.val) (h1 : s.window.start.val + s.window.ready.val ≤ low.val)
    (h3 : high.val ≤ s.window.start.val + RECV.val)
    (h5 : high.val ≤ first.val + (payload W.view p.payload).length) :
    ∃ w', rules.TcpConnection.retain_text W.asRef W.asMut W.clone W.services s p first low high budget =
        ok { s with window := w' } ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = s.window.start ∧ w'.ready = s.window.ready ∧
      (∀ q, s.window.start.val ≤ q → q < s.window.start.val + RECV.val →
        bitOf w'.held.val (q % RECV.val) =
          (bitOf s.window.held.val (q % RECV.val) ||
            NewPos RECV.val s.window.held.val low.val high.val budget.val q)) ∧
      (∀ q, s.window.start.val ≤ q → q < s.window.start.val + RECV.val →
        octet (w'.bytes.val.getD (q % RECV.val) 0#u8) =
          if NewPos RECV.val s.window.held.val low.val high.val budget.val q = true
          then (payload W.view p.payload).getD (q - first.val) 0
          else octet (s.window.bytes.val.getD (q % RECV.val) 0#u8)) := by
  set w := s.window with hw
  -- No position is new when the range or the budget is empty.
  have none_new : (low.val ≥ high.val ∨ budget.val = 0) →
      ∀ q, NewPos RECV.val w.held.val low.val high.val budget.val q = false := by
    intro h q
    unfold NewPos
    rcases h with h | h
    · simp [show ¬ (low.val ≤ q ∧ q < high.val) by omega]
    · simp [h]
  have keep : ∀ (h : low.val ≥ high.val ∨ budget.val = 0),
      ∃ w', ok s = (ok { s with window := w' } : Result _) ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = w.start ∧ w'.ready = w.ready ∧
      (∀ q, w.start.val ≤ q → q < w.start.val + RECV.val →
        bitOf w'.held.val (q % RECV.val) =
          (bitOf w.held.val (q % RECV.val) || NewPos RECV.val w.held.val low.val high.val budget.val q)) ∧
      (∀ q, w.start.val ≤ q → q < w.start.val + RECV.val →
        octet (w'.bytes.val.getD (q % RECV.val) 0#u8) =
          if NewPos RECV.val w.held.val low.val high.val budget.val q = true
          then (payload W.view p.payload).getD (q - first.val) 0
          else octet (w.bytes.val.getD (q % RECV.val) 0#u8)) := by
    intro h
    refine ⟨w, rfl, sh, re, rfl, rfl, fun q _ _ => ?_, fun q _ _ => ?_⟩ <;>
      simp [none_new h q]
  unfold rules.TcpConnection.retain_text
  by_cases hlh : low ≥ high
  · simp only [hlh, ↓reduceIte]
    exact keep (Or.inl hlh)
  simp only [hlh, ↓reduceIte]
  have hlh' : low.val < high.val := by
    have : ¬ high.val ≤ low.val := hlh
    omega
  by_cases hb0 : budget = 0#u64
  · simp only [show (budget = 0#u64) = True from eq_true hb0, ↓reduceIte]
    exact keep (Or.inr (by rw [hb0]; rfl))
  simp only [show (budget = 0#u64) = False from eq_false hb0, ↓reduceIte]
  obtain ⟨sl, hsl, hslv, hsll⟩ := payload_bytes_formed W p.payload f
  obtain ⟨w1, h, sh1, re1, st1, rd1, bits1, bytes1⟩ := retain_spec w sh re sl first low high budget
    h1 (by omega) h3 hfl (by show high.val - first.val ≤ sl.val.length; rw [hsll]; omega)
  refine ⟨w1, by rw [hw] at h; simp only [hsl, bind_ok, h], sh1, re1, st1, rd1, bits1,
    fun q q1 q2 => ?_⟩
  rw [bytes1 q q1 q2]
  split
  · rw [octet_getD, hslv]
  · rfl

#print axioms retain_text_spec

end TcpEngineRefines
