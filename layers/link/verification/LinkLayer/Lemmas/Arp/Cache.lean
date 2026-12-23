import LinkLayer.Effect.FreePlace
import LinkLayer.Effect.FreedAt
import LinkLayer.Effect.ReadyAt
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.NextArp
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Effect.Address4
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

/-! ## Part 4: IPv4 address requests (`address4`) -/

/-- The RFC step of an IPv4 address request: its addresses become those the link holds after it. -/
theorem address4_step {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s s' : ArrayLink}
    {rq : fictionet_interface_packets.Address4Request} (maxAddrs : c.maxAddrs4 = some 4)
    (entries : q.addrs4 = (held4 s).map fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a))
    (nodup : (held4 s).Nodup) (done : Address4Done s rq s') :
    _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq))
        { q with addrs4 := (held4 s').map fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a) } ∧
      (held4 s').Nodup := by
  have member : ∀ a, (_root_.Link.Eth.etherTypeIPv4, bytes4 a) ∈ q.addrs4 ↔ a ∈ held4 s := fun a => by
    rw [entries, List.mem_map]
    exact ⟨fun ⟨b, holds, same⟩ => bytes4_inj (Prod.mk.inj same).2 ▸ holds, fun holds => ⟨a, holds, rfl⟩⟩
  have count : q.addrs4.length = (held4 s).length := by rw [entries, List.length_map]
  rw [done.held]
  cases rq with
  | Install a =>
    by_cases stays : a ∈ held4 s ∨ (held4 s).length = 4
    · rw [show heldAfter (held4 s) (.Install a) = held4 s from ite_eq_left stays, ← entries]
      refine ⟨(ite_eq_right fun adds => ?_).symm, nodup⟩
      rcases stays with holds | full
      · exact adds.2.1 ((member a).mpr holds)
      · have room := adds.2.2
        rw [maxAddrs, count, full] at room
        exact absurd room (by decide)
    · have new : a ∉ held4 s := fun holds => stays (.inl holds)
      have room : ¬ 4 ≤ (held4 s).length := fun full =>
        stays (.inr (Nat.le_antisymm (by rw [List.length_take, addrs_len_4]; exact Nat.min_le_right ..) full))
      rw [show heldAfter (held4 s) (.Install a) = held4 s ++ [a] from ite_eq_right stays, List.map_append, ← entries]
      refine ⟨(ite_eq_left ⟨bytes4_length a, fun holds => new ((member a).mp holds), ?_⟩).symm, ?_⟩
      · rw [List.nodup_append]
        exact ⟨nodup, List.nodup_singleton _, fun x holds y one => by
          rw [List.mem_singleton] at one
          exact fun same => new (one ▸ same ▸ holds)⟩
      · rw [maxAddrs, count]
        simpa using room
  | Withdraw a =>
    refine ⟨?_, nodup.erase a⟩
    change _ = { q with addrs4 := q.addrs4.filter fun p => p != (_root_.Link.Eth.etherTypeIPv4, bytes4 a) }
    rw [show heldAfter (held4 s) (.Withdraw a) = (held4 s).erase a from rfl, nodup.erase_eq_filter, entries,
      List.filter_map]
    congr 2
    apply List.filter_congr
    intro x _
    by_cases same : x = a
    · simp [same]
    · have differ : bytes4 x ≠ bytes4 a := fun octets => same (bytes4_inj octets)
      simp [bne, same, differ]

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
  obtain ⟨s', done⟩ := address4_held s rq inv.addrs4_len
  obtain ⟨step, nodup⟩ := address4_step inv.maxAddrs4_eq inv.addrs4_eq inv.addrs4_nodup done
  refine ⟨s', _, { run := done.run, step := step, frame := address4_frame Mem done.run, inv := ?_ }⟩
  exact LinkStateFrame.inv_frame inv [.addresses, .addressesLen, .arpDue] [.addrs4]
    (address4_keeps_parts Mem done.run)
    (by frame_same)
    (by
      state_frame_rest
      case addrs4Len => exact done.len
      case addrs4Nodup => exact nodup
      case addrs4Eq => rfl
      case arpDueBound =>
        intro pos n member kept want
        by_cases same : heldAfter (held4 s) rq = held4 s
        · cases done.same same
          exact inv.arp_due_bound pos n member kept want
        · exact ((done.due same).some pos).below n member kept want)

end LinkLayerArp
