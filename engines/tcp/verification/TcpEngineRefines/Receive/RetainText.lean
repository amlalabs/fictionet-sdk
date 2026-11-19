import TcpEngineRefines.Receive.RetainFold
import TcpEngineRefines.Receive.Append

/-! # `retain_text`: two `retain` calls are one over the whole text

RFC 9293 section 3.10.7.4, step seven, with SHLD-31. A segment's text is
two slices (`payload.first`, `payload.second`), so `retain_text` calls
`Window::retain` on the part of `[low, high)` each covers, the second with
the budget the first left. `retain_text_spec` states the result as a single
`retain` over `[low, high)` with the whole budget: every bit `NewPos` names
for `[low, high)` is set, with the text's octet at `q - first`, and nothing
else changes. The two facts behind it:

- `newPos_count`: a `retain` over `[low, end)` sets `min (free, budget)`
  bits, so the second call's budget is what the first left;
- `newPos_split`: for a position at or above `end`, the second call's
  `NewPos` (free positions from `max low end`, budget left over) is the
  whole range's.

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

/-! ## Counting the new positions -/

theorem freeIn_range (n : Nat) (l : List U64) (a k : Nat) :
    freeIn n l a (a + k) = ∑ i ∈ Finset.range k, (!bitOf l ((a + i) % n)).toNat := by
  unfold freeIn
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- A `retain` over `[low, high)` takes the free positions while the budget
lasts: `min free budget` of them. -/
theorem newPos_count (n : Nat) (l : List U64) (low high budget : Nat) (h : low ≤ high) :
    ∑ q ∈ Finset.Ico low high, (NewPos n l low high budget q).toNat =
      min (freeIn n l low high) budget := by
  obtain ⟨k, rfl⟩ : ∃ k, high = low + k := ⟨high - low, by omega⟩
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, freeIn_range]
  have := capped_count (fun i => !bitOf l ((low + i) % n)) 0 budget k
  simp only [Nat.zero_add, Nat.sub_zero] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  unfold NewPos
  rw [freeIn_range]
  simp [show low ≤ low + i ∧ low + i < low + k from ⟨by omega, by omega⟩]

/-- The positions a `retain` leaves to a second one over `[end, high)`. -/
theorem newPos_split (n : Nat) (l l1 : List U64) (low «end» high budget used q : Nat)
    (hq : «end» ≤ q)
    (same : ∀ p, «end» ≤ p → low ≤ p → p ≤ q → bitOf l1 (p % n) = bitOf l (p % n))
    (hused : used = budget - min (if low < «end» then freeIn n l low «end» else 0) budget) :
    NewPos n l1 (max low «end») high used q = NewPos n l low high budget q := by
  unfold NewPos
  by_cases hlq : low ≤ q
  · rw [same q hq hlq le_rfl]
    have f1 : freeIn n l1 (max low «end») q = freeIn n l (max low «end») q := by
      unfold freeIn
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_Ico] at hp
      rw [same p (by omega) (by omega) (by omega)]
    rw [f1]
    by_cases hle : low < «end»
    · have split := freeIn_split n l low «end» q (by omega) hq
      rw [show max low «end» = «end» by omega]
      simp only [hle, ↓reduceIte] at hused
      have d1 : decide («end» ≤ q ∧ q < high) = decide (low ≤ q ∧ q < high) := by
        simp only [decide_eq_decide]; omega
      have d2 : decide (freeIn n l «end» q < used) = decide (freeIn n l low q < budget) := by
        simp only [decide_eq_decide]; omega
      rw [d1, d2]
    · rw [show max low «end» = low by omega]
      simp only [hle, ↓reduceIte, Nat.zero_min, Nat.sub_zero] at hused
      rw [hused]
  · rw [show decide (max low «end» ≤ q ∧ q < high) = decide (low ≤ q ∧ q < high) by
      simp only [decide_eq_decide]; omega]
    simp [show ¬ low ≤ q by omega]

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
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (p : types.Segment B)
    (f1 : Formed W.view p.payload.first) (f2 : Formed W.view p.payload.second)
    (sh : Shape s.window) (re : RunsExact s.window) (first low high budget : U64)
    (hfl : first.val ≤ low.val) (h1 : s.window.start.val + s.window.ready.val ≤ low.val)
    (h3 : high.val ≤ s.window.start.val + RECV.val)
    (h5 : high.val ≤ first.val + (payload W.view p.payload).length)
    (hbud : budget.val = s.tcb.receive_capacity.val - s.window.ready.val - s.window.held_count.val) :
    ∃ w', rules.Tcp.retain_text W.asRef W.asMut W.clone W.services s p first low high budget =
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
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < RECV.val := by omega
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
  unfold rules.Tcp.retain_text
  by_cases hlh : low ≥ high
  · simp only [hlh, ↓reduceIte]
    exact keep (Or.inl hlh)
  simp only [hlh, ↓reduceIte, receive.Window.impl.ready, bind_ok]
  have hlh' : low.val < high.val := by
    have : ¬ high.val ≤ low.val := hlh
    omega
  obtain ⟨cap, hcap, hcapv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.receive_capacity w.ready)
  rw [← hw, hcap, bind_ok]
  by_cases hb0 : budget = 0#u64
  · simp only [show (budget = 0#u64) = True from eq_true hb0, ↓reduceIte]
    exact keep (Or.inr (by rw [hb0]; rfl))
  have hb0' : budget.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  simp only [show (budget = 0#u64) = False from eq_false hb0, ↓reduceIte]
  -- The two slices.
  obtain ⟨sl1, hsl1, hsl1v, hsl1l⟩ := bytes_formed W p.payload.first f1
  obtain ⟨sl2, hsl2, hsl2v, hsl2l⟩ := bytes_formed W p.payload.second f2
  have fl := formed_length W.view p.payload.first f1
  have plen : (payload W.view p.payload).length =
      (octets W.view p.payload.first).length + (octets W.view p.payload.second).length := by
    simp [payload]
  have cfl : (UScalar.cast .U64 (OctetsProofs.length p.payload.first)).val =
      (octets W.view p.payload.first).length := by rw [wide, fl]
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := high) (y := first) (by omega))
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
    (min64_spec (UScalar.cast .U64 (OctetsProofs.length p.payload.first)) i3)
  obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec (U64.add_spec (x := first) (y := i4) (by
    rw [hi4v, hi3v.1]; have : high.val ≤ U64.max := by scalar_tac
    omega))
  rw [cfl, hi3v.1] at hi4v
  have hev' : e.val = first.val + min (octets W.view p.payload.first).length (high.val - first.val) := by
    rw [hev, hi4v]
  simp only [OctetsProofs.len_spec, lift, bind_ok, hi3, hi4, he]
  have heh : e.val ≤ high.val := by rw [hev']; omega
  have hfe : first.val ≤ e.val := by rw [hev']; omega
  have s1len : sl1.val.length = (octets W.view p.payload.first).length := hsl1l
  -- The first call, over `[low, end)`.
  obtain ⟨w1, hw1, sh1, re1, st1, rd1, bits1, bytes1⟩ : ∃ w1,
      (if low < e then
          (do
            let sl ← fictionet_core.byte_stream.octets.Octets.bytes W.asRef p.payload.first
            receive.Window.retain w sl first low e budget)
        else ok w) = ok w1 ∧ Shape w1 ∧ RunsExact w1 ∧ w1.start = w.start ∧ w1.ready = w.ready ∧
      (∀ q, w.start.val ≤ q → q < w.start.val + RECV.val →
        bitOf w1.held.val (q % RECV.val) = (bitOf w.held.val (q % RECV.val) ||
          (decide (low.val < e.val) && NewPos RECV.val w.held.val low.val e.val budget.val q))) ∧
      (∀ q, w.start.val ≤ q → q < w.start.val + RECV.val →
        w1.bytes.val.getD (q % RECV.val) 0#u8 =
          if (decide (low.val < e.val) && NewPos RECV.val w.held.val low.val e.val budget.val q) = true
          then sl1.val.getD (q - first.val) 0#u8 else w.bytes.val.getD (q % RECV.val) 0#u8) := by
    by_cases hle : low < e
    · have hle' : low.val < e.val := hle
      obtain ⟨w1, h, a, b, c, d, f, g⟩ := retain_spec w sh re sl1 first low e budget h1 (by omega)
        (by omega) hfl (by show e.val - first.val ≤ sl1.val.length; rw [s1len, hev']; omega)
      refine ⟨w1, ?_, a, b, c, d, fun q q1 q2 => ?_, fun q q1 q2 => ?_⟩
      · simp only [hle, ↓reduceIte, hsl1]
        simpa using h
      · rw [f q q1 q2]; simp [hle']
      · rw [g q q1 q2]; simp [hle']
    · have hle' : ¬ low.val < e.val := hle
      refine ⟨w, by simp only [hle, ↓reduceIte], sh, re, rfl, rfl, fun q _ _ => ?_, fun q _ _ => ?_⟩
      · simp [hle']
      · simp [hle']
  rw [hw1, bind_ok]
  -- How many bits the first call set.
  have count1 : w1.held_count.val = w.held_count.val +
      (if low.val < e.val then min (freeIn RECV.val w.held.val low.val e.val) budget.val else 0) := by
    rw [sh1.count, sh.count]
    unfold heldBits
    rw [← sum_rotate RECV.val (fun s => (bitOf w1.held.val s).toNat) w.start.val,
      ← sum_rotate RECV.val (fun s => (bitOf w.held.val s).toNat) w.start.val]
    have each : ∀ q ∈ Finset.Ico w.start.val (w.start.val + RECV.val),
        (bitOf w1.held.val (q % RECV.val)).toNat = (bitOf w.held.val (q % RECV.val)).toNat +
          (decide (low.val < e.val) && NewPos RECV.val w.held.val low.val e.val budget.val q).toNat := by
      intro q hq
      rw [Finset.mem_Ico] at hq
      rw [bits1 q hq.1 hq.2]
      cases hb : bitOf w.held.val (q % RECV.val)
      · simp
      · have : NewPos RECV.val w.held.val low.val e.val budget.val q = false := by
          unfold NewPos; simp [hb]
        simp [this]
    rw [Finset.sum_congr rfl each, Finset.sum_add_distrib]
    congr 1
    by_cases hle : low.val < e.val
    · simp only [hle, decide_true, Bool.true_and, ↓reduceIte]
      rw [← newPos_count RECV.val w.held.val low.val e.val budget.val (by omega)]
      symm
      apply Finset.sum_subset
      · intro q hq
        rw [Finset.mem_Ico] at hq ⊢
        omega
      · intro q hq hn
        rw [Finset.mem_Ico] at hq hn
        have : NewPos RECV.val w.held.val low.val e.val budget.val q = false := by
          unfold NewPos; simp; omega
        simp [this]
    · simp [hle]
  simp only [receive.Window.impl.held, bind_ok]
  obtain ⟨used, hused, husedv⟩ := TableProofs.ok_of_spec (sub0_spec cap w1.held_count)
  rw [hused, bind_ok]
  have husedv' : used.val = budget.val -
      min (if low.val < e.val then freeIn RECV.val w.held.val low.val e.val else 0) budget.val := by
    rw [husedv, hcapv, count1, hbud]
    split <;> omega
  -- Below `end` the second call changes nothing; at or above it, it adds
  -- what the whole range adds.
  have below_e : ∀ q, q < e.val →
      (decide (low.val < e.val) && NewPos RECV.val w.held.val low.val e.val budget.val q) =
        NewPos RECV.val w.held.val low.val high.val budget.val q := by
    intro q hq
    unfold NewPos
    by_cases hle : low.val < e.val
    · simp only [hle, decide_true, Bool.true_and]
      congr 2
      simp only [decide_eq_decide]; omega
    · simp [hle, show ¬ (low.val ≤ q ∧ q < high.val) by omega]
  have above_e1 : ∀ q, e.val ≤ q →
      (decide (low.val < e.val) && NewPos RECV.val w.held.val low.val e.val budget.val q) = false := by
    intro q hq; unfold NewPos; simp; omega
  have same : ∀ q, w.start.val ≤ q → q < w.start.val + RECV.val → e.val ≤ q →
      bitOf w1.held.val (q % RECV.val) = bitOf w.held.val (q % RECV.val) := by
    intro q q1 q2 q3; rw [bits1 q q1 q2, above_e1 q q3, Bool.or_false]
  by_cases hsec : high.val > e.val ∧ used.val > 0
  · have hsec' : ((high > e) && (used > 0#u64)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hsec.1, by show (0#u64 : U64).val < used.val; simpa using hsec.2⟩
    simp only [hsec', ↓reduceIte]
    obtain ⟨fr, hfr, hfrv⟩ := TableProofs.ok_of_spec (max64_spec low e)
    rw [hfr, bind_ok, hsl2, bind_ok]
    have eend : e.val = first.val + (octets W.view p.payload.first).length := by
      rw [hev']; omega
    obtain ⟨w2, hw2, sh2, re2, st2, rd2, bits2, bytes2⟩ := retain_spec w1 sh1 re1 sl2 e fr high used
      (by rw [st1, rd1, hfrv]; omega) (by rw [hfrv]; omega) (by rw [st1]; omega) (by rw [hfrv]; omega)
      (by show high.val - e.val ≤ sl2.val.length; rw [hsl2l, eend]; omega)
    refine ⟨w2, by rw [hw2]; simp, sh2, re2, by rw [st2, st1], by rw [rd2, rd1], fun q q1 q2 => ?_,
      fun q q1 q2 => ?_⟩
    · rw [← st1] at q1 q2
      rw [bits2 q q1 q2]
      rw [st1] at q1 q2
      rw [bits1 q q1 q2]
      by_cases hq : q < e.val
      · have n2 : NewPos RECV.val w1.held.val fr.val high.val used.val q = false := by
          unfold NewPos; simp; rw [hfrv]; omega
        rw [n2, below_e q hq, Bool.or_false]
      · rw [above_e1 q (by omega), Bool.or_false, hfrv,
          newPos_split RECV.val w.held.val w1.held.val low.val e.val high.val budget.val used.val q
            (by omega) (fun p' hp1 hp2 hp3 => same p' (by omega) (by omega) hp1) husedv']
    · rw [← st1] at q1 q2
      have b2 := bytes2 q q1 q2
      rw [st1] at q1 q2
      rw [b2]
      by_cases hq : q < e.val
      · have n2 : NewPos RECV.val w1.held.val fr.val high.val used.val q = false := by
          unfold NewPos; simp; rw [hfrv]; omega
        simp only [n2, Bool.false_eq_true, ↓reduceIte]
        rw [bytes1 q q1 q2, below_e q hq]
        split
        · rename_i hnp
          have hlq : low.val ≤ q := by
            unfold NewPos at hnp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp; exact hnp.1.1.1
          rw [octet_getD, hsl1v]
          simp only [payload]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · rfl
      · rw [hfrv, newPos_split RECV.val w.held.val w1.held.val low.val e.val high.val budget.val used.val q
          (by omega) (fun p' hp1 hp2 hp3 => same p' (by omega) (by omega) hp1) husedv']
        split
        · rename_i hnp
          have hlq : low.val ≤ q := by
            unfold NewPos at hnp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp; exact hnp.1.1.1
          rw [octet_getD, hsl2v]
          simp only [payload]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          congr 2
          omega
        · rw [bytes1 q q1 q2, above_e1 q (by omega)]
          rfl
  · have hsec' : ((high > e) && (used > 0#u64)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h : high.val > e.val
      · right; intro hu; apply hsec; exact ⟨h, by simpa using (show (0#u64 : U64).val < used.val from hu)⟩
      · left; exact h
    simp only [hsec', Bool.false_eq_true, ↓reduceIte]
    -- Nothing at or above `end` is new: the range ends there or the budget is spent.
    have none_above : ∀ q, e.val ≤ q → NewPos RECV.val w.held.val low.val high.val budget.val q = false := by
      intro q hq
      by_cases h : high.val > e.val
      · have hu : used.val = 0 := by
          by_contra hu; exact hsec ⟨h, by omega⟩
        unfold NewPos
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']
        by_cases hl : low.val ≤ q ∧ q < high.val
        · right
          by_cases hle : low.val < e.val
          · simp only [hle, ↓reduceIte] at husedv'
            have := freeIn_split RECV.val w.held.val low.val e.val q (by omega) hq
            omega
          · simp only [hle, ↓reduceIte, Nat.zero_min, Nat.sub_zero] at husedv'
            omega
        · left; left; exact hl
      · unfold NewPos; simp; omega
    refine ⟨w1, rfl, sh1, re1, st1, rd1, fun q q1 q2 => ?_, fun q q1 q2 => ?_⟩
    · rw [bits1 q q1 q2]
      by_cases hq : q < e.val
      · rw [below_e q hq]
      · rw [above_e1 q (by omega), none_above q (by omega)]
    · rw [bytes1 q q1 q2]
      by_cases hq : q < e.val
      · rw [below_e q hq]
        split
        · rename_i hnp
          have hlq : low.val ≤ q := by
            unfold NewPos at hnp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp; exact hnp.1.1.1
          rw [octet_getD, hsl1v]
          simp only [payload]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        · rfl
      · rw [above_e1 q (by omega), none_above q (by omega)]
        rfl

#print axioms newPos_count
#print axioms newPos_split
#print axioms retain_text_spec

end TcpEngineRefines
