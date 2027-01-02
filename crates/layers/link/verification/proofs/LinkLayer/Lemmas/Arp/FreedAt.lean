import LinkLayer.Effect.FreedAt
import LinkLayer.Lemmas.Arp.NextArp

/-! # `Link::freed_at` and `Link::ask_at`: when the first place of the ARP table comes free

`freed_at_spec`: the scan answers the first of the times at which a row gives its place (`arpFreeAt`), and the last number of the clock for a table with no rows. `ask_at_spec`: a time asked for lowers the ARP timer to it, short of the never-deadline. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- When the native scan finds this ARP place free for a lookup of this
host's: an unresolved place once its remaining requests have gone, a second
apart, and the hold of the failure it remembers is over; any other once a
second has passed since the last request for its address (call 6). -/
def arpFreeAt (row : Neighbour) : Nat :=
  if isPending row.kept then
    max row.failed.until.val (min U64.max (whenReady row.asked 1000 + (3 - row.sent.val) * 1000))
  else whenReady row.asked 1000

/-- An open row has something to do no later than it gives its place. -/
theorem arpRetryAt_le_free {row : Neighbour} (open_ : isPending row.kept) : arpRetryAt row ≤ arpFreeAt row := by
  have : whenReady row.asked 1000 ≤ U64.max := by cases row.asked <;> simp [whenReady]
  rw [arpFreeAt, ite_eq_left open_, arpRetryAt]
  split <;> omega

private theorem arpFreeAt_le_max (row : Neighbour) : arpFreeAt row ≤ U64.max := by
  have asked : whenReady row.asked 1000 ≤ U64.max := by cases row.asked <;> simp [whenReady]
  have hold : row.failed.until.val ≤ U64.max := by scalar_tac
  unfold arpFreeAt
  split
  · exact max_le hold (Nat.min_le_left _ _)
  · exact asked

private theorem lower_val (free earliest : U64) :
    (lower free earliest).val = min free.val earliest.val := by
  unfold lower
  split
  · rename_i h
    have : free.val < earliest.val := h
    omega
  · rename_i h
    have : ¬ free.val < earliest.val := h
    omega

private theorem failsAt_val (n : Neighbour) (spent : U64) :
    (failsAt n spent).val = max n.failed.until.val spent.val := by
  unfold failsAt
  split
  · rename_i h
    have : spent.val < n.failed.until.val := h
    omega
  · rename_i h
    have : ¬ spent.val < n.failed.until.val := h
    omega

/-- Each place has its step of `freed_at`'s fold: to the earlier of the
value and the time the place frees (`arpFreeAt`). -/
private theorem freed_step (s : lm.State) (at' : Usize) (hlt : at'.val < s.neighbours.val.length) (earliest : U64) :
    ∃ earliest', FreedAtStep lm.mem s s.neighbours.to_slice at' earliest earliest' ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        earliest'.val = min (arpFreeAt n) earliest.val := by
  have hat8 : at'.val < s.neighbours.val.length := hlt
  obtain ⟨n, read, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, nb_slice_val]; exact hlt))
  have hget : s.neighbours.val[at'.val]? = some n := by
    rw [List.getElem?_eq_getElem hat8]; simp only [nb_slice_val] at hnv; rw [hnv]
  cases kept : isPending n.kept with
  | false =>
    refine ⟨_, .settled read kept, fun n' hn' => ?_⟩
    rw [hget] at hn'; cases hn'
    have retry : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
    rw [lower_val, whenReadyAt_val, retry]
    simp only [arpFreeAt, kept, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨ready, readyRun, readyVal⟩ := ready_at_spec s at' hlt
    have attemptsVal : (attemptsLeft n).val = 3 - n.sent.val := by
      unfold attemptsLeft
      change (UScalar.cast .U64 (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent)).val = _
      have sub : (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent).val = 3 - n.sent.val := by
        unfold core.num.U8.saturating_sub UScalar.saturating_sub
        rw [LinkEffect.arp_attempts_eq]
        change max 0 (3 - n.sent.val) % 256 = _
        simp only [Nat.zero_le, max_eq_right]
        exact Nat.mod_eq_of_lt (by omega)
      have limit := (core.num.U8.saturating_sub ARP_ATTEMPTS n.sent).hBounds
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      simp only [UScalarTy.numBits] at limit
      rw [Nat.mod_eq_of_lt (by omega), sub]
    have retryVal : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
    have multiply : (attemptsLeft n).val * RETRY_MS.val ≤ U64.max := by
      rw [attemptsVal, retryVal, u64_max_nat]
      omega
    obtain ⟨retries, retry, retriesVal⟩ := LinkStationSend.ok_of_spec
      (U64.mul_spec (x := attemptsLeft n) (y := RETRY_MS) multiply)
    refine ⟨_, .unresolved read kept readyRun retry, fun n' hn' => ?_⟩
    rw [hget] at hn'; cases hn'
    rw [lower_val, failsAt_val, Library.u64_saturating_add_val, readyVal n hget, retriesVal, attemptsVal, retryVal]
    simp only [arpFreeAt, kept, ↓reduceIte]

/-- `freed_at`'s fold from place `i`: it runs, and answers the least of the
value and the times the places from `i` free. -/
private theorem freed_fold (s : lm.State) :
    ∀ (k : Nat) (i : Usize) (earliest : U64), s.neighbours.val.length - i.val = k → i.val ≤ s.neighbours.val.length →
      ∃ r, Loop.LoopFold (Slice.len s.neighbours.to_slice) (FreedAtStep lm.mem s s.neighbours.to_slice)
          i earliest r ∧
        r.val ≤ earliest.val ∧
        (∀ j, i.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n → r.val ≤ arpFreeAt n) ∧
        (r.val = earliest.val ∨
          ∃ j, i.val ≤ j ∧ j < s.neighbours.val.length ∧ ∃ n, s.neighbours.val[j]? = some n ∧ r.val = arpFreeAt n) := by
  have hlen8 : (Slice.len s.neighbours.to_slice).val = s.neighbours.val.length := by
    simp [Slice.len, nb_slice_val]
  intro k
  induction k with
  | zero =>
    intro i earliest hk hle
    refine ⟨earliest, .done (by omega), le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro i earliest hk hle
    have hlt : i.val < s.neighbours.val.length := by omega
    obtain ⟨i1, inc, i1v⟩ := Loop.loopIndex_next i (Slice.len s.neighbours.to_slice) (by omega)
    obtain ⟨e1, step, e1v⟩ := freed_step s i hlt earliest
    obtain ⟨r, fold, rle, rall, rwit⟩ := ih i1 e1 (by omega) (by omega)
    have hat8 : i.val < s.neighbours.val.length := hlt
    have hget : s.neighbours.val[i.val]? = some (s.neighbours.val[i.val]'hat8) :=
      List.getElem?_eq_getElem hat8
    have here := e1v _ hget
    refine ⟨r, .step (by omega) step inc fold, by omega, fun j hj1 hj2 n hn => ?_, ?_⟩
    · by_cases hj : j = i.val
      · subst hj; rw [hget] at hn; cases hn; omega
      · exact rall j (by omega) hj2 n hn
    · rcases rwit with heq | ⟨j, hj1, hj2, n, hn, heq⟩
      · by_cases lt : arpFreeAt (s.neighbours.val[i.val]'hat8) < earliest.val
        · exact Or.inr ⟨i.val, le_refl _, hlt, _, hget, by omega⟩
        · exact Or.inl (by omega)
      · exact Or.inr ⟨j, by omega, hj2, n, hn, heq⟩

theorem freed_at_spec (s : lm.State) :
    ∃ res, fictionet_layer_link.Link.freed_at lm.mem s = ok res ∧
      (∀ n ∈ s.neighbours.val,
        res.val ≤ arpFreeAt n) ∧
      (s.neighbours.val = [] ∧ res.val = U64.max ∨ ∃ n ∈ s.neighbours.val, res.val = arpFreeAt n) := by
  obtain ⟨res, fold, hle, hall, hex⟩ := freed_fold s s.neighbours.val.length 0#usize core.num.U64.MAX (by simp) (by simp)
  refine ⟨res, (freed_at_effect lm.mem s res).mpr (.scan (mem_nb_ref s.neighbours) fold), fun n hn => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < s.neighbours.val.length := hj
    exact hall j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)
  · rcases hex with heq | ⟨j, -, hj8, n, hn, heq⟩
    · rcases Nat.eq_zero_or_pos s.neighbours.val.length with none_ | some_
      · exact .inl ⟨List.length_eq_zero_iff.mp none_, heq.trans u64_max_val⟩
      let n0 := s.neighbours.val[0]'some_
      have hget0 : s.neighbours.val[0]? = some n0 := List.getElem?_eq_getElem some_
      have hle0 := hall 0 (Nat.zero_le _) some_ n0 hget0
      have hmax0 := arpFreeAt_le_max n0
      exact .inr ⟨n0, List.mem_of_getElem? hget0, by rw [heq, u64_max_val] at hle0 ⊢; omega⟩
    · exact .inr ⟨n, List.mem_of_getElem? hn, heq⟩

/-- `freed_at` reads the ARP table alone. -/
theorem freed_at_same {s t : lm.State} (rows : t.neighbours = s.neighbours) :
    Link.freed_at lm.mem t = Link.freed_at lm.mem s := by
  obtain ⟨first, ran, least, reached⟩ := freed_at_spec t
  obtain ⟨second, ran', least', reached'⟩ := freed_at_spec s
  rw [rows] at least reached
  rw [ran, ran', UScalar.eq_of_val_eq (show first.val = second.val by grind)]

/-- What `ask_at_spec` gives about `s'`. -/
structure AskAtSpecPost (s : lm.State) (at' : U64) (s' : lm.State) : Prop where
  run : fictionet_layer_link.Link.ask_at lm.mem s at' = ok s'
  frame : s' = { s with arp_due := s'.arp_due }
  due_eq : s'.arp_due.val = min (activeAt at'.val) s.arp_due.val
  due_lt : s'.arp_due.val < U64.max

theorem ask_at_spec (s : lm.State) (at' : U64) :
    ∃ s', AskAtSpecPost s at' s' := by
  have hmax := u64_max_val
  have hnat := u64_max_nat
  obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : U64,
      (if at' = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok at') = ok at1 ∧
      at1.val = activeAt at'.val := by
    by_cases hm : at' = core.num.U64.MAX
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
      refine ⟨r, hr, ?_⟩
      unfold activeAt; rw [hm, hmax]; scalar_tac
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      refine ⟨at', rfl, ?_⟩
      have hne : at'.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
      have hlt : at'.val < U64.max := by have := at'.hBounds; simp [UScalarTy.numBits] at *; omega
      unfold activeAt; omega
  have hlt1 : at1.val < U64.max := by unfold activeAt at hat1v; omega
  by_cases hlt : at1 < s.arp_due
  · refine ⟨{ s with arp_due := at1 }, { run := ?_, frame := rfl,
                                          due_eq := by simp [hat1v]; scalar_tac, due_lt := hlt1 }⟩
    unfold fictionet_layer_link.Link.ask_at
    rw [hat1, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  · have hge : s.arp_due.val ≤ at1.val := by
      have : ¬ (at1.val < s.arp_due.val) := fun hc => hlt (by scalar_tac)
      omega
    refine ⟨s, { run := ?_, frame := rfl, due_eq := by omega, due_lt := by omega }⟩
    unfold fictionet_layer_link.Link.ask_at
    rw [hat1, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt)]

end LinkLayerArp
