import LinkLayer.Effect.FreedAt
import LinkLayer.Effect.ReadyAt
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `place_of_spec`, `free_place_spec`, `ready_at_spec`, `freed_at_spec`, `ask_at_spec`, `next_arp_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-! ## Part 3: ARP cache queries & timer helpers -/

/-- What `place_of_spec` gives about `idx`. -/
structure PlaceOfSpecPost (s : ArrayLink) (addr : U32) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.place_of Mem s addr = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr)
  none_before : (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr)

theorem place_of_spec (s : ArrayLink) (addr : U32)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hused : s.neighbours_used.val ≤ 8 ∧
      ∀ j, s.neighbours_used.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
        n.kept = .Empty ∧ n.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    ∃ idx, PlaceOfSpecPost s addr idx := by
  have hl : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  have hused_le : s.neighbours_used.val ≤ s.neighbours.to_slice.length := by rw [hl]; exact hused.1
  have of_loop : ∀ (idx : Usize),
      ((idx.val < s.neighbours_used.val ∧ LinkStationSend.addrAt s.neighbours.to_slice idx.val = some addr ∧
        ∀ j, j < idx.val → LinkStationSend.addrAt s.neighbours.to_slice j ≠ some addr) ∨
       (idx.val = s.neighbours.to_slice.length ∧
        ∀ j, j < s.neighbours_used.val → LinkStationSend.addrAt s.neighbours.to_slice j ≠ some addr)) →
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
    intro idx hpost
    rcases hpost with ⟨hlt_u, hfound, hbefore⟩ | ⟨heq_len, hbefore⟩
    · refine ⟨by omega, fun _ => ?_, fun j hj n hn hne heq => ?_⟩
      · unfold LinkStationSend.addrAt at hfound
        rw [Array.val_to_slice] at hfound
        cases hget : s.neighbours.val[idx.val]? with
        | none => simp [hget] at hfound
        | some n =>
          rw [hget] at hfound
          cases hk : n.kept with
          | Empty => simp [hk] at hfound
          | Unresolved => simp [hk] at hfound; exact ⟨n, rfl, by simp [hk], hfound⟩
          | Resolved => simp [hk] at hfound; exact ⟨n, rfl, by simp [hk], hfound⟩
      · have hno := hbefore j hj
        unfold LinkStationSend.addrAt at hno
        rw [Array.val_to_slice, hn] at hno
        cases hk : n.kept with
        | Empty => exact hne hk
        | Unresolved => simp [hk, heq] at hno
        | Resolved => simp [hk, heq] at hno
    · rw [hl] at heq_len
      refine ⟨by omega, fun hlt => absurd heq_len (by omega), fun j hj n hn hne heq => ?_⟩
      by_cases hju : j < s.neighbours_used.val
      · have hno := hbefore j hju
        unfold LinkStationSend.addrAt at hno
        rw [Array.val_to_slice, hn] at hno
        cases hk : n.kept with
        | Empty => exact hne hk
        | Unresolved => simp [hk, heq] at hno
        | Resolved => simp [hk, heq] at hno
      · exact hne (hused.2 j (by omega) (by omega) n hn).1
  by_cases hnz : s.neighbour_hint.until ≠ 0#u64
  · have hne : (s.neighbour_hint.until != 0#u64) = true := by simp [hnz]
    by_cases ha : s.neighbour_hint.address = addr
    · obtain ⟨hat_lt, n, hget, hres, hna, -, -⟩ := hhint hnz
      have hat8 : s.neighbour_hint.at.val < 8 := by omega
      refine ⟨s.neighbour_hint.at, {
        run := ?_
        idx_le := by omega
        found := fun _ => ⟨n, hget, by rw [hres]; decide, hna.trans ha⟩
        none_before := fun j hj m hm hne' heq => ?_ }⟩
      · unfold fictionet_layer_link.Link.place_of
        simp only [array_as_ref_eq, Std.bind_ok, hne, ↓reduceIte, ha]
      · exact hnodup j s.neighbour_hint.at.val (by omega) hat8 (by omega) m n hm hget hne'
          (by rw [hres]; decide) (heq.trans (hna.trans ha).symm)
    · obtain ⟨idx, hidx, hpost⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.place_of_loop0_spec s.neighbours_used s.neighbours.to_slice addr 0#usize hused_le (Nat.zero_le _) (by simp))
      obtain ⟨h1, h2, h3⟩ := of_loop idx hpost
      refine ⟨idx, { run := ?_, idx_le := h1, found := h2, none_before := h3 }⟩
      unfold fictionet_layer_link.Link.place_of
      simp only [array_as_ref_eq, Std.bind_ok, hne, ↓reduceIte, ha]
      exact hidx
  · have hzero : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
    have hne : (s.neighbour_hint.until != 0#u64) = false := by simp [hzero]
    obtain ⟨idx, hidx, hpost⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.place_of_loop1_spec s.neighbours_used s.neighbours.to_slice addr 0#usize hused_le (Nat.zero_le _) (by simp))
    obtain ⟨h1, h2, h3⟩ := of_loop idx hpost
    refine ⟨idx, { run := ?_, idx_le := h1, found := h2, none_before := h3 }⟩
    unfold fictionet_layer_link.Link.place_of
    simp only [array_as_ref_eq, Std.bind_ok, hne, Bool.false_eq_true, ↓reduceIte]
    exact hidx

theorem free_place_spec (s : ArrayLink) (now : U64) :
    type_of% (free_arp_place_read s now) :=
  free_arp_place_read s now

theorem ready_at_spec (s : ArrayLink) (at' : Usize) (hlt : at'.val < 8) :
    ∃ r, fictionet_layer_link.Link.ready_at Mem s at' = ok r ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        r.val = whenReady n.asked 1000 := by
  have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; exact hlt
  obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hlt))
  have hget : s.neighbours.val[at'.val]? = some n := by
    rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
  refine ⟨readyTime n,
    (ready_at_effect Mem s at' _).mpr (.ready (mem_nb_ref s.neighbours) hn), fun n' hn' => ?_⟩
  rw [hget] at hn'
  cases hn'
  exact readyTime_val n

/-- When the native scan finds this ARP place free for a lookup of this
host's: an unresolved place once its requests and the failed resolution's
hold (`hold`, the configured `unreachable_ms`) are over, a failed
resolution's once spaced and its hold is over, a held one once spaced
(call 6). -/
def arpFreeAt (hold : Nat) (row : Neighbour) : Nat :=
  if row.kept = .Unresolved then
    min U64.max (whenReady row.asked 1000 + ((3 - row.sent.val) * 1000 + hold))
  else if row.kept = .Empty then max (whenReady row.asked 1000) row.until.val
  else whenReady row.asked 1000

private theorem arpFreeAt_le_max (hold : Nat) (row : Neighbour) : arpFreeAt hold row ≤ U64.max := by
  have asked : whenReady row.asked 1000 ≤ U64.max := by cases row.asked <;> simp [whenReady]
  unfold arpFreeAt
  split
  · exact Nat.min_le_left _ _
  · split
    · apply max_le asked
      have bound := row.until.hBounds
      have maximum := u64_max_nat
      simp only [UScalarTy.numBits] at bound
      omega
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

private theorem heldUntil_val (n : Neighbour) :
    (heldUntil n).val = max (whenReady n.asked 1000) n.until.val := by
  have retry : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  have asked := whenReadyAt_val n.asked RETRY_MS
  rw [retry] at asked
  unfold heldUntil
  split
  · rename_i h
    have : (whenReadyAt n.asked RETRY_MS).val < n.until.val := h
    omega
  · rename_i h
    have : ¬ (whenReadyAt n.asked RETRY_MS).val < n.until.val := h
    omega

/-- Each place has its step of `freed_at`'s fold: to the earlier of the
value and the time the place frees (`arpFreeAt`). -/
private theorem freed_step (s : ArrayLink) (at' : Usize) (hlt : at'.val < 8) (earliest : U64) :
    ∃ earliest', FreedAtStep Mem s s.neighbours.to_slice at' earliest earliest' ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        earliest'.val = min (arpFreeAt s.unreachable_ms.val n) earliest.val := by
  have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; exact hlt
  obtain ⟨n, read, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hlt))
  have hget : s.neighbours.val[at'.val]? = some n := by
    rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
  cases kept : n.kept with
  | Empty =>
    refine ⟨_, .empty read kept, fun n' hn' => ?_⟩
    rw [hget] at hn'; cases hn'
    rw [lower_val, heldUntil_val]
    simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte]
  | Resolved =>
    refine ⟨_, .resolved read kept, fun n' hn' => ?_⟩
    rw [hget] at hn'; cases hn'
    have retry : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
    rw [lower_val, whenReadyAt_val, retry]
    simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte]
  | Unresolved =>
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
    rw [lower_val, Library.u64_saturating_add_val, Library.u64_saturating_add_val, readyVal n hget,
      retriesVal, attemptsVal, retryVal]
    simp only [arpFreeAt, kept, ↓reduceIte]
    omega

/-- `freed_at`'s fold from place `i`: it runs, and answers the least of the
value and the times the places from `i` free. -/
private theorem freed_fold (s : ArrayLink) :
    ∀ (k : Nat) (i : Usize) (earliest : U64), 8 - i.val = k → i.val ≤ 8 →
      ∃ r, Loop.LoopFold (Slice.len s.neighbours.to_slice) (FreedAtStep Mem s s.neighbours.to_slice)
          i earliest r ∧
        r.val ≤ earliest.val ∧
        (∀ j, i.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n → r.val ≤ arpFreeAt s.unreachable_ms.val n) ∧
        (r.val = earliest.val ∨
          ∃ j, i.val ≤ j ∧ j < 8 ∧ ∃ n, s.neighbours.val[j]? = some n ∧ r.val = arpFreeAt s.unreachable_ms.val n) := by
  have hlen8 : (Slice.len s.neighbours.to_slice).val = 8 := by
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  intro k
  induction k with
  | zero =>
    intro i earliest hk hle
    refine ⟨earliest, .done (by omega), le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro i earliest hk hle
    have hlt : i.val < 8 := by omega
    obtain ⟨i1, inc, i1v⟩ := Loop.loopIndex_next i (Slice.len s.neighbours.to_slice) (by omega)
    obtain ⟨e1, step, e1v⟩ := freed_step s i hlt earliest
    obtain ⟨r, fold, rle, rall, rwit⟩ := ih i1 e1 (by omega) (by omega)
    have hat8 : i.val < s.neighbours.val.length := by rw [nb_len_8]; exact hlt
    have hget : s.neighbours.val[i.val]? = some (s.neighbours.val[i.val]'hat8) :=
      List.getElem?_eq_getElem hat8
    have here := e1v _ hget
    refine ⟨r, .step (by omega) step inc fold, by omega, fun j hj1 hj2 n hn => ?_, ?_⟩
    · by_cases hj : j = i.val
      · subst hj; rw [hget] at hn; cases hn; omega
      · exact rall j (by omega) hj2 n hn
    · rcases rwit with heq | ⟨j, hj1, hj2, n, hn, heq⟩
      · by_cases lt : arpFreeAt s.unreachable_ms.val (s.neighbours.val[i.val]'hat8) < earliest.val
        · exact Or.inr ⟨i.val, le_refl _, hlt, _, hget, by omega⟩
        · exact Or.inl (by omega)
      · exact Or.inr ⟨j, by omega, hj2, n, hn, heq⟩

theorem freed_at_spec (s : ArrayLink) :
    ∃ res, fictionet_layer_link.Link.freed_at Mem s = ok res ∧
      (∀ n ∈ s.neighbours.val,
        res.val ≤ arpFreeAt s.unreachable_ms.val n) ∧
      (∃ n ∈ s.neighbours.val,
        res.val = arpFreeAt s.unreachable_ms.val n) := by
  obtain ⟨res, fold, hle, hall, hex⟩ := freed_fold s 8 0#usize core.num.U64.MAX (by decide) (by decide)
  refine ⟨res, (freed_at_effect Mem s res).mpr (.scan (mem_nb_ref s.neighbours) fold), fun n hn => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
    exact hall j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)
  · rcases hex with heq | ⟨j, -, hj8, n, hn, heq⟩
    · have h0 : 0 < s.neighbours.val.length := by rw [s.neighbours.property]; decide
      let n0 := s.neighbours.val[0]'h0
      have hget0 : s.neighbours.val[0]? = some n0 := List.getElem?_eq_getElem h0
      have hle0 := hall 0 (Nat.zero_le _) (by decide) n0 hget0
      have hmax0 := arpFreeAt_le_max s.unreachable_ms.val n0
      exact ⟨n0, List.mem_of_getElem? hget0, by rw [heq, u64_max_val] at hle0 ⊢; omega⟩
    · exact ⟨n, List.mem_of_getElem? hn, heq⟩

/-- What `ask_at_spec` gives about `s'`. -/
structure AskAtSpecPost (s : ArrayLink) (at' : U64) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.ask_at Mem s at' = ok s'
  frame : s' = { s with arp_due := s'.arp_due }
  due_eq : s'.arp_due.val = min (activeAt at'.val) s.arp_due.val
  due_lt : s'.arp_due.val < U64.max

theorem ask_at_spec (s : ArrayLink) (at' : U64) :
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

/-- When the next request for the address of the unresolved row `n` may
go: a second after the last. -/
def arpRetryAt (n : Neighbour) : Nat := whenReady n.asked 1000

/-- What `next_arp_loop_spec` gives about `res`. -/
structure NextArpLoopSpecPost (s : ArrayLink) (due : U64) (at' : Usize) (res : Aeneas.Std.U64) : Prop where
  run : fictionet_layer_link.Link.next_arp_loop Mem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
      s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.resolution_serial s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
      s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral 8#usize due at' = ok res
  le : res.val ≤ due.val
  before : (∀ j, at'.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Unresolved → n.want = .Yes →
      res.val ≤ activeAt (arpRetryAt n))
  found : (res.val = due.val ∨
      ∃ j, at'.val ≤ j ∧ j < 8 ∧ ∃ n, s.neighbours.val[j]? = some n ∧
        n.kept = .Unresolved ∧ n.want = .Yes ∧
        res.val = activeAt (arpRetryAt n))

theorem next_arp_loop_spec (s : ArrayLink) :
    ∀ (k : Nat) (due : U64) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ res, NextArpLoopSpecPost s due at' res := by
  intro k
  induction k with
  | zero =>
    intro due at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨due, { run := ?_, le := le_refl _, before := fun j h1 h2 => by omega, found := Or.inl rfl }⟩
    rw [fictionet_layer_link.Link.next_arp_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro due at' hk hle
    have hlt : at' < 8#usize := by scalar_tac
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    cases hk' : n.kept <;> cases hw' : n.want
    case Unresolved.Yes =>
      have hs_eta : (Link.mk s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
          s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint
          s.keep_ms s.unreachable_ms s.resolution_serial s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
          s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral : ArrayLink) = s := rfl
      obtain ⟨rdy, hrdy, hrdy'⟩ : ∃ rdy,
          (if n.sent = ARP_ATTEMPTS then spaced_from n.asked else
            fictionet_layer_link.Link.ready_at Mem s at') = ok rdy ∧
          rdy.val = arpRetryAt n := by
        by_cases exhausted : n.sent = ARP_ATTEMPTS
        · obtain ⟨rdy, run, value⟩ := spaced_from_spec n.asked
          exact ⟨rdy, by rw [ite_eq_left exhausted]; exact run, value⟩
        · obtain ⟨rdy, run, value⟩ := ready_at_spec s at' (by omega)
          exact ⟨rdy, by rw [ite_eq_right exhausted]; exact run,
            value n hget⟩
      have hmax := u64_max_val
      have hnat := u64_max_nat
      obtain ⟨rdy1, hrdy1, hrdy1v⟩ : ∃ rdy1 : U64,
          (if rdy = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok rdy) = ok rdy1 ∧
          rdy1.val = activeAt rdy.val := by
        by_cases hm : rdy = core.num.U64.MAX
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
            (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
          exact ⟨r, hr, by unfold activeAt; rw [hm, hmax]; scalar_tac⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
          have hne : rdy.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
          have hlt' : rdy.val < U64.max := by have := rdy.hBounds; simp [UScalarTy.numBits] at *; omega
          exact ⟨rdy, rfl, by unfold activeAt; omega⟩
      let due1 := if rdy1 < due then rdy1 else due
      have hdue1_eq : (if rdy1 < due then ok rdy1 else ok due) = ok due1 := by
        by_cases h : rdy1 < due <;> simp [due1, h]
      have hdue1_val : due1.val = min rdy1.val due.val := by
        by_cases h : rdy1 < due
        · simp [due1, h]; scalar_tac
        · simp [due1, h]
          have : ¬ (rdy1.val < due.val) := fun hc => h (by scalar_tac)
          omega
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨res, post⟩ := ih due1 at1 (by scalar_tac) (by scalar_tac)
      have hle1 := post.le
      have hall1 := post.before
      have hex1 := post.found
      refine ⟨res, { run := ?_, le := by omega, before := fun j hj1 hj2 n' hn' hku hwy => ?_,
                     found := ?_ }⟩
      · rw [fictionet_layer_link.Link.next_arp_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        simp only [array_as_ref_eq, Std.bind_ok]
        rw [hn, Std.bind_ok]
        simp only [hk', hw', Std.bind_ok, Bool.and_self, ↓reduceIte]
        rw [hs_eta, hrdy, Std.bind_ok, hrdy1, Std.bind_ok, hdue1_eq, Std.bind_ok, hat1, Std.bind_ok]
        exact post.run
      · by_cases hj : j = at'.val
        · subst hj; rw [hget] at hn'; cases hn'; rw [← hrdy', ← hrdy1v]; omega
        · exact hall1 j (by scalar_tac) hj2 n' hn' hku hwy
      · rcases hex1 with heq | ⟨j, hj1, hj2, n', hn', hku, hwy, heq⟩
        · by_cases h : rdy1 < due
          · right; refine ⟨at'.val, le_refl _, by omega, n, hget, hk', hw', ?_⟩
            have : due1 = rdy1 := by simp [due1, h]
            rw [heq, this, hrdy1v, hrdy']
          · left
            have : due1 = due := by simp [due1, h]
            rw [heq, this]
        · exact Or.inr ⟨j, by omega, hj2, n', hn', hku, hwy, heq⟩
    all_goals (
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨res, post⟩ := ih due at1 (by scalar_tac) (by scalar_tac)
      have hall1 := post.before
      have hex1 := post.found
      refine ⟨res, { run := ?_, le := post.le, before := fun j hj1 hj2 n' hn' hku hwy => ?_,
                     found := ?_ }⟩
      · rw [fictionet_layer_link.Link.next_arp_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        simp only [array_as_ref_eq, Std.bind_ok]
        rw [hn, Std.bind_ok]
        simp only [hk', hw', Std.bind_ok, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hat1, Std.bind_ok]
        exact post.run
      · by_cases hj : j = at'.val
        · subst hj; rw [hget] at hn'; cases hn'; simp_all
        · exact hall1 j (by scalar_tac) hj2 n' hn' hku hwy
      · rcases hex1 with heq | ⟨j, hj1, hj2, n', hn', hku, hwy, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨j, by omega, hj2, n', hn', hku, hwy, heq⟩)

/-- What `next_arp` answers while the link has an IPv4 address: a time no
later than any wanted unresolved place's next request, and either
`u64::MAX` or one such place's time. -/
structure NextArpAddressed (s : ArrayLink) (res : U64) : Prop where
  below : ∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
    res.val ≤ activeAt (arpRetryAt n)
  reached : res.val = U64.max ∨
    ∃ n ∈ s.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes ∧
      res.val = activeAt (arpRetryAt n)

theorem next_arp_spec (s : ArrayLink) :
    ∃ res, fictionet_layer_link.Link.next_arp Mem s = ok res ∧
      (s.addresses_len.val = 0 → res.val = U64.max) ∧
      (s.addresses_len.val > 0 → NextArpAddressed s res) := by
  unfold fictionet_layer_link.Link.next_arp
  by_cases h0 : s.addresses_len = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    exact ⟨core.num.U64.MAX, rfl, fun _ => u64_max_val, fun h => by rw [h0] at h; simp at h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), neighbours_len_eq, Std.bind_ok]
    obtain ⟨res, next_arp_loop_post⟩ := next_arp_loop_spec s 8 core.num.U64.MAX 0#usize (by decide) (by decide)
    have hres := next_arp_loop_post.run
    have hall := next_arp_loop_post.before
    have hex := next_arp_loop_post.found
    refine ⟨res, hres, fun hz => absurd (UScalar.eq_of_val_eq hz) h0, fun _ => ⟨fun n hn hku hwy => ?_, ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
      exact hall j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hku hwy
    · rcases hex with heq | ⟨j, -, hj8, n, hn, hku, hwy, heq⟩
      · exact Or.inl (heq.trans u64_max_val)
      · exact Or.inr ⟨n, List.mem_of_getElem? hn, hku, hwy, heq⟩

/-! ## Part 4: IPv4 address calls (`withdraw4`, `address4`) -/

theorem withdraw4_loop_spec (len : Usize) (hlen : len.val ≤ 4) :
    ∀ (m : Nat) (places : Slice U32) (at' : Usize),
      places.val.length = 4 → at'.val < len.val → len.val - 1 - at'.val = m →
      ∃ places', fictionet_layer_link.Link.withdraw4_loop len at' places = ok places' ∧
        places'.val.length = 4 ∧
        places'.val.take (len.val - 1) =
          places.val.take at'.val ++ (places.val.drop (at'.val + 1)).take (len.val - 1 - at'.val) := by
  intro m
  induction m with
  | zero =>
    intro places at' hpl hat hm
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hnot : ¬ (at1 < len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨places, rfl, hpl, ?_⟩
    have heq : len.val - 1 = at'.val := by omega
    rw [heq, Nat.sub_self, List.take_zero, List.append_nil]
  | succ m ih =>
    intro places at' hpl hat hm
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hlt : at1 < len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places at1 (by simp [Slice.length, hpl]; scalar_tac))
    rw [hv, Std.bind_ok]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec places at' v (by simp [Slice.length, hpl]; omega))
    rw [hpl1, Std.bind_ok]
    have hpl1_val : pl1.val = places.val.set at'.val v := by rw [hpl1v, slice_set_val]
    have hpl1_len : pl1.val.length = 4 := by rw [hpl1_val, List.length_set, hpl]
    obtain ⟨pl2, hpl2, hpl2_len, htake⟩ := ih pl1 at1 hpl1_len (by scalar_tac) (by scalar_tac)
    refine ⟨pl2, hpl2, hpl2_len, ?_⟩
    rw [htake]
    have h1 : pl1.val.take at1.val = places.val.take at'.val ++ [v] := by
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [hpl1_val, ha1, List.take_set, List.take_succ_eq_append_getElem (by omega)]
      exact list_take_append_set places.val at'.val _ v (by omega)
    have h2 : (pl1.val.drop (at1.val + 1)).take (len.val - 1 - at1.val) =
        (places.val.drop (at'.val + 2)).take (len.val - 1 - (at'.val + 1)) := by
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [ha1, hpl1_val, List.drop_set_of_lt (by omega)]
    rw [h1, h2, List.append_assoc]
    congr 1
    have hdrop : places.val.drop (at'.val + 1) = v :: places.val.drop (at'.val + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), hvv]
      congr 1
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      simp only [ha1]
    rw [hdrop]
    have hsub : len.val - 1 - at'.val = (len.val - 1 - (at'.val + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
    rfl

/-- What `address4_spec_with_frame` gives about `s'`, `q'`. -/
structure Address4SpecWithFramePost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Address4Request) (s' : ArrayLink) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.address4 Mem s rq = ok s'
  step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q'
  inv : StateInv c s' q'
  frame : s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due }

/-- Address commands change the local IPv4 addresses and the ARP deadline. -/
theorem address4_spec_with_frame {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', Address4SpecWithFramePost c s q rq s' q' := by
  cases rq with
  | Install addr =>
    by_cases hmem : addr ∈ s.addresses.val.take s.addresses_len.val
    · have hin : (0x0800, bytes4 addr) ∈ q.addrs4 := (ours_iff_mem_addrs4 inv addr).mpr hmem
      refine ⟨s, q, { run := ?_, step := ?_, inv := inv, frame := rfl }⟩
      · unfold fictionet_layer_link.Link.address4
        simp only [ours_spec s addr inv.addrs4_len, Std.bind_ok]
        simp only [hmem, decide_true, ↓reduceIte]
      simp [_root_.Link.Calls.Step, readAddress4Request, bytes4_length, hin, _root_.Link.Eth.etherTypeIPv4]
    · have hlen4 : s.addresses.to_slice.len = 4#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.val_to_slice]
      have hqlen : q.addrs4.length = s.addresses_len.val := by
        rw [inv.addrs4_eq, List.length_map, List.length_take, addrs_len_4]
        exact Nat.min_eq_left inv.addrs4_len
      by_cases hlt4 : s.addresses_len.val < 4
      · have hlt : s.addresses_len < 4#usize := by scalar_tac
        obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.addresses.to_slice s.addresses_len addr
            (by simp [Slice.length, Array.val_to_slice]; omega))
        obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
        let s1 : ArrayLink := { s with addresses := arrayMutBack s.addresses pl1, addresses_len := len1 }
        obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
        let s' : ArrayLink := { s1 with arp_due := due1 }
        have hrun : (let (places, as_mut_back) := (s.addresses.to_slice, arrayMutBack s.addresses)
            if s.addresses_len < places.len then do
              let places1 ← places.update s.addresses_len addr
              let i1 ← s.addresses_len + 1#usize
              let i2 ← fictionet_layer_link.Link.next_arp Mem { s with addresses := as_mut_back places1, addresses_len := i1 }
              ok { s with addresses := as_mut_back places1, addresses_len := i1, arp_due := i2 }
            else ok { s with addresses := as_mut_back places }) = ok s' := by
          dsimp only; rw [hlen4, ite_eq_left_of_eq_true _ _ (eq_true hlt), hpl1, Std.bind_ok, hlen1, Std.bind_ok, hdue1, Std.bind_ok]
        have hnot_in : (0x0800, bytes4 addr) ∉ q.addrs4 := fun h => hmem ((ours_iff_mem_addrs4 inv addr).mp h)
        let q' : _root_.Link.Calls.State := { q with addrs4 := q.addrs4 ++ [(0x0800, bytes4 addr)] }
        have htake_eq : s'.addresses.val.take s'.addresses_len.val =
            s.addresses.val.take s.addresses_len.val ++ [addr] := by
          have hbv : s'.addresses.val = s.addresses.val.set s.addresses_len.val addr := by
            change (arrayMutBack s.addresses pl1).val = _
            have hpl1_val : pl1.val = s.addresses.val.set s.addresses_len.val addr := by
              rw [hpl1v, slice_set_val, Array.val_to_slice]
            rw [arrayMutBack_val s.addresses pl1 (by rw [hpl1_val, List.length_set, addrs_len_4]; rfl), hpl1_val]
          have hl1 : s'.addresses_len.val = s.addresses_len.val + 1 := by scalar_tac
          rw [hbv, hl1, List.take_set,
              List.take_succ_eq_append_getElem (by rw [addrs_len_4]; omega)]
          exact list_take_append_set s.addresses.val s.addresses_len.val _ addr (by rw [addrs_len_4]; omega)
        have hcap_f : (c.maxAddrs4.any (· ≤ q.addrs4.length)) = false := by
          rw [inv.maxAddrs4_eq, hqlen]; simp; omega
        refine ⟨s', q', { run := ?_, step := ?_, inv := ?_, frame := rfl }⟩
        · unfold fictionet_layer_link.Link.address4
          simp only [ours_spec s addr inv.addrs4_len, Std.bind_ok]
          simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, array_as_mut_eq, Std.bind_ok]
          exact hrun
        · simp [_root_.Link.Calls.Step, readAddress4Request, bytes4_length, hnot_in, hcap_f, q', _root_.Link.Eth.etherTypeIPv4]
        · exact
            (LinkStateFrame.inv_frame inv [.addresses, .addressesLen, .arpDue] [.addrs4]
              (by frame_same)
              (by frame_same)
              (by
                state_frame_rest
                case addrs4Len =>
                  change len1.val ≤ 4; scalar_tac
                case addrs4Nodup =>
                  rw [htake_eq, List.nodup_append]; exact ⟨inv.addrs4_nodup, List.nodup_singleton _, fun x hx y hy => by simp at hy; subst hy; exact fun e => hmem (e ▸ hx)⟩
                case addrs4Eq =>
                  rw [htake_eq, List.map_append, List.map_singleton, ← inv.addrs4_eq]
                case arpDueBound =>
                  exact fun _ n member kept want =>
                      (hdue1_pos (by change len1.val > 0; scalar_tac)).below n member kept want))
      · have hnot_lt : ¬ (s.addresses_len < 4#usize) := by intro h; exact hlt4 (by scalar_tac)
        have hback_id : arrayMutBack s.addresses s.addresses.to_slice = s.addresses := by
          rw [Std.Array.eq_iff]
          rw [arrayMutBack_val s.addresses s.addresses.to_slice (by simp [Array.val_to_slice, s.addresses.property])]
          exact Array.val_to_slice _
        have hrun : (let (places, as_mut_back) := (s.addresses.to_slice, arrayMutBack s.addresses)
            if s.addresses_len < places.len then do
              let places1 ← places.update s.addresses_len addr
              let i1 ← s.addresses_len + 1#usize
              let i2 ← fictionet_layer_link.Link.next_arp Mem { s with addresses := as_mut_back places1, addresses_len := i1 }
              ok { s with addresses := as_mut_back places1, addresses_len := i1, arp_due := i2 }
            else ok { s with addresses := as_mut_back places }) = ok s := by
          dsimp only; rw [hlen4, ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), hback_id]
        have hcap_t : (c.maxAddrs4.any (· ≤ q.addrs4.length)) = true := by
          rw [inv.maxAddrs4_eq, hqlen]; simp; have := inv.addrs4_len; omega
        refine ⟨s, q, { run := ?_, step := ?_, inv := inv, frame := rfl }⟩
        · unfold fictionet_layer_link.Link.address4
          simp only [ours_spec s addr inv.addrs4_len, Std.bind_ok]
          simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, array_as_mut_eq, Std.bind_ok]
          exact hrun
        simp [_root_.Link.Calls.Step, readAddress4Request, hcap_t]
  | Withdraw addr =>
    obtain ⟨idx, place4_post⟩ := place4_spec s addr inv.addrs4_len
    have hidx := place4_post.run
    have hidx_le := place4_post.le
    have hne := place4_post.before
    have heq := place4_post.found
    let q' : _root_.Link.Calls.State :=
      { q with addrs4 := q.addrs4.filter (fun p => p != (0x0800, bytes4 addr)) }
    by_cases hnot : idx = s.addresses_len
    · have hno_mem : addr ∉ s.addresses.val.take s.addresses_len.val := by
        intro hmem
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        rw [List.length_take, addrs_len_4] at hj
        have hjlt : j < s.addresses_len.val := by omega
        have hgj : s.addresses.val[j]? = some addr := by
          rw [List.getElem?_eq_getElem (by rw [addrs_len_4]; omega)]
          rw [List.getElem_take] at hget; rw [hget]
        exact hne j (by rw [hnot]; exact hjlt) hgj
      have hq_eq : q' = q := by
        have hno4 : (0x0800, bytes4 addr) ∉ q.addrs4 := fun h => hno_mem ((ours_iff_mem_addrs4 inv addr).mp h)
        have hf : q.addrs4.filter (fun p => p != (0x0800, bytes4 addr)) = q.addrs4 :=
          List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr fun e => hno4 (e ▸ hp)
        simp [q', hf]
      refine ⟨s, q', { run := ?_, step := ?_, inv := by rwa [hq_eq], frame := rfl }⟩
      · unfold fictionet_layer_link.Link.address4 fictionet_layer_link.Link.withdraw4
        simp only [hidx, Std.bind_ok]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hnot)]
      simp [_root_.Link.Calls.Step, readAddress4Request, q', _root_.Link.Eth.etherTypeIPv4]
    · have hidx_lt : idx.val < s.addresses_len.val := by
        have : idx.val ≠ s.addresses_len.val := fun e => hnot (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨pl1, hpl1, hpl1_len, hpl1_take⟩ :=
        withdraw4_loop_spec s.addresses_len inv.addrs4_len (s.addresses_len.val - 1 - idx.val)
          s.addresses.to_slice idx (by simp) hidx_lt rfl
      obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      obtain ⟨pl2, hpl2, hpl2v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec pl1 len1 0#u32 (by simp [Slice.length, hpl1_len]; have := inv.addrs4_len; scalar_tac))
      let s1 : ArrayLink := { s with addresses := arrayMutBack s.addresses pl2, addresses_len := len1 }
      obtain ⟨due1, hdue1, -, hdue1_pos⟩ := next_arp_spec s1
      let s' : ArrayLink := { s1 with arp_due := due1 }
      have hrun : (let (places, as_mut_back) := (s.addresses.to_slice, arrayMutBack s.addresses)
          do let places1 ← fictionet_layer_link.Link.withdraw4_loop s.addresses_len idx places
             let i ← s.addresses_len - 1#usize
             let places2 ← places1.update i 0#u32
             let i1 ← fictionet_layer_link.Link.next_arp Mem { s with addresses := as_mut_back places2, addresses_len := i }
             ok { s with addresses := as_mut_back places2, addresses_len := i, arp_due := i1 }) = ok s' := by
        dsimp only; rw [hpl1, Std.bind_ok, hlen1, Std.bind_ok, hpl2, Std.bind_ok, hdue1, Std.bind_ok]
      have htake_eq : s'.addresses.val.take s'.addresses_len.val =
          (s.addresses.val.take s.addresses_len.val).filter (fun x => x != addr) := by
        have hbv : s'.addresses.val = pl1.val.set len1.val 0#u32 := by
          change (arrayMutBack s.addresses pl2).val = _
          have hpl2_val : pl2.val = pl1.val.set len1.val 0#u32 := by rw [hpl2v, slice_set_val]
          rw [arrayMutBack_val s.addresses pl2 (by rw [hpl2_val, List.length_set, hpl1_len]; rfl), hpl2_val]
        have hl1 : s'.addresses_len.val = s.addresses_len.val - 1 := by scalar_tac
        rw [hbv, hl1, List.take_set_of_le (by scalar_tac), hpl1_take]
        -- Split `s.addresses.val.take s.addresses_len.val` at `idx.val`
        have hsplit : s.addresses.val.take s.addresses_len.val =
            s.addresses.val.take idx.val ++ addr :: (s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val) := by
          have h1 : s.addresses.val.take s.addresses_len.val =
              s.addresses.val.take idx.val ++ (s.addresses.val.drop idx.val).take (s.addresses_len.val - idx.val) := by
            have := List.take_add (i := idx.val) (j := s.addresses_len.val - idx.val) (l := s.addresses.val)
            rw [Nat.add_sub_of_le (Nat.le_of_lt hidx_lt)] at this
            exact this
          rw [h1]; congr 1
          have hget := heq hidx_lt
          have hi4 : idx.val < s.addresses.val.length := by rw [addrs_len_4]; have := inv.addrs4_len; omega
          rw [List.drop_eq_getElem_cons hi4]
          have helem : s.addresses.val[idx.val]'hi4 = addr := by
            rw [List.getElem?_eq_getElem hi4] at hget; exact Option.some.inj hget
          rw [helem]
          have hsub : s.addresses_len.val - idx.val = (s.addresses_len.val - 1 - idx.val) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        rw [hsplit]
        have hnd := inv.addrs4_nodup
        rw [hsplit, List.nodup_append, List.nodup_cons] at hnd
        have hf1 : (s.addresses.val.take idx.val).filter (fun x => x != addr) = s.addresses.val.take idx.val :=
          List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun e => hnd.2.2 x hx addr (List.mem_cons_self ..) e
        have hf2 : ((s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val)).filter (fun x => x != addr) =
            (s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val) :=
          List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun e => hnd.2.1.1 (e ▸ hx)
        simp [List.filter_append, hf1, hf2]
      refine ⟨s', q', { run := ?_, step := ?_, inv := ?_, frame := rfl }⟩
      · unfold fictionet_layer_link.Link.address4 fictionet_layer_link.Link.withdraw4
        simp only [hidx, Std.bind_ok]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        simp only [array_as_mut_eq, Std.bind_ok]
        exact hrun
      · simp [_root_.Link.Calls.Step, readAddress4Request, q', _root_.Link.Eth.etherTypeIPv4]
      · exact
          (LinkStateFrame.inv_frame inv [.addresses, .addressesLen, .arpDue] [.addrs4]
            (by frame_same)
            (by frame_same)
            (by
              state_frame_rest
              case addrs4Len =>
                have := inv.addrs4_len; change len1.val ≤ 4; scalar_tac
              case addrs4Nodup =>
                rw [htake_eq]; exact inv.addrs4_nodup.filter _
              case addrs4Eq =>
                rw [htake_eq]; dsimp only [q']; rw [inv.addrs4_eq, List.filter_map]
                congr 1; apply List.filter_congr
                intro a _
                by_cases h : a = addr
                · simp [h]
                · have hne : bytes4 a ≠ bytes4 addr := fun e => h (bytes4_inj e)
                  simp [bne, h, hne]
              case arpDueBound =>
                exact fun hpos n member kept want =>
                    (hdue1_pos hpos).below n member kept want))

end LinkLayerArp
