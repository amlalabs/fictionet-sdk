import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `place_of_spec`, `spaced_from_spec`, `free_place_spec`, `unheldFrom`, `unheldFrom_at`, `unheldFrom_le`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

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

theorem place_of_spec (s : ArrayLink) (addr : U32) :
    ∃ idx, PlaceOfSpecPost s addr idx := by
  obtain ⟨idx, hidx, h1, h2, h3⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.place_of_loop_spec s.neighbours.to_slice addr 0#usize (by simp) (by simp))
  have hl : s.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  rw [hl] at h1 h2
  refine ⟨idx, { run := ?_, idx_le := h1, found := fun hlt => ?_,
                 none_before := fun j hj n hn hne heq => ?_ }⟩
  · unfold fictionet_layer_link.Link.place_of
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
    exact hidx
  · have ha := h2 hlt
    unfold LinkStationSend.addrAt at ha
    rw [Array.val_to_slice] at ha
    cases hget : s.neighbours.val[idx.val]? with
    | none => simp [hget] at ha
    | some n =>
      rw [hget] at ha
      cases hk : n.kept with
      | Empty => simp [hk] at ha
      | Unresolved => simp [hk] at ha; exact ⟨n, rfl, by simp [hk], ha⟩
      | Resolved => simp [hk] at ha; exact ⟨n, rfl, by simp [hk], ha⟩
  · have hno := h3 j hj
    unfold LinkStationSend.addrAt at hno
    rw [Array.val_to_slice, hn] at hno
    cases hk : n.kept with
    | Empty => exact hne hk
    | Unresolved => simp [hk, heq] at hno
    | Resolved => simp [hk, heq] at hno

theorem spaced_from_spec (w : When) :
    ∃ r, spaced_from w = ok r ∧ r.val = whenReady w 1000 := by
  unfold spaced_from
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec w RETRY_MS
  have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
  exact ⟨r, hr, by cases w <;> simp [whenReady, h1000] at hrv ⊢ <;> exact hrv⟩

theorem free_place_spec (s : ArrayLink) (now : U64) :
    type_of% (free_arp_place_read s now) :=
  free_arp_place_read s now

/-- `unheld_since` after `unheld` at `now`: kept while the period it starts is
still running at `now`, else `now`. -/
def unheldFrom (w : When) (keep now : U64) : When :=
  match w with
  | .At u => if now.val < u.val + keep.val then .At u else .At now
  | .Never => .At now

theorem unheldFrom_at (w : When) (keep now : U64) : ∃ v, unheldFrom w keep now = .At v := by
  cases w with
  | Never => exact ⟨now, rfl⟩
  | At u =>
    by_cases h : now.val < u.val + keep.val
    · exact ⟨u, by simp [unheldFrom, h]⟩
    · exact ⟨now, by simp [unheldFrom, h]⟩

theorem unheldFrom_le {w : When} {keep now u : U64} (hle : ∀ v : U64, w = .At v → v.val ≤ now.val)
    (hu : unheldFrom w keep now = .At u) : u.val ≤ now.val := by
  cases w with
  | Never => simp only [unheldFrom, When.At.injEq] at hu; subst hu; exact le_refl _
  | At v =>
    by_cases h : now.val < v.val + keep.val
    · simp only [unheldFrom, h, ↓reduceIte, When.At.injEq] at hu; subst hu; exact hle _ rfl
    · simp only [unheldFrom, h, ↓reduceIte, When.At.injEq] at hu; subst hu; exact le_refl _

/-- The model's hold-back start follows `unheld` (`Station.holdFrom`). -/
theorem heldOf_unheldFrom (w : When) (keep now : U64) :
    heldOf (unheldFrom w keep now) = _root_.Link.Station.holdFrom keep.val (heldOf w) now.val := by
  cases w with
  | Never => rfl
  | At u =>
    by_cases h : now.val < u.val + keep.val
    · simp [unheldFrom, heldOf, _root_.Link.Station.holdFrom, h]
    · simp [unheldFrom, heldOf, _root_.Link.Station.holdFrom, h]

theorem whenReady_unheldFrom_ge {w : When} {keep now : U64} (d : Nat)
    (hle : ∀ v : U64, w = .At v → v.val ≤ now.val) :
    whenReady w d ≤ whenReady (unheldFrom w keep now) d := by
  cases w with
  | Never => simp [whenReady]
  | At u =>
    have := hle u rfl
    by_cases h : now.val < u.val + keep.val
    · simp [unheldFrom, h]
    · simp only [unheldFrom, h, ↓reduceIte, whenReady]; omega

/-- After the step of an ARP packet, the model's hold-back follows the link's:
none when `unheld_since` stayed, else the bounded-memory `holdBack` (the
reception stamped a pair at the clock). -/
theorem holdBack_tail {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {w w' : When} {keep now : U64}
    (hbare : c.bareIp = false) (hkeep : c.station.timeout = keep.val)
    (hhb : q.arp.heldBack = heldOf w) (hclk : q.arp.clock = now.val)
    (hw : w' = w ∨ (w' = unheldFrom w keep now ∧ ∃ ea ∈ q.arp.table, ea.2 = now.val)) :
    ∃ es, Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es
        { q with arp := { q.arp with heldBack := heldOf w' } } ∧
      ∀ e ∈ es,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        (_root_.Link.Calls.rfc c).time e = none := by
  rcases hw with rfl | ⟨rfl, ea, hea, hstamp⟩
  · refine ⟨[], .nil ?_, by simp⟩
    rw [← hhb]
  · refine ⟨[.station .holdBack], .snoc (log := []) (.nil rfl) ?_, ?_⟩
    · refine LinkStep.station_iff.mpr ⟨{ q.arp with heldBack := heldOf (unheldFrom w keep now) }, q.nd.missedDeadline, { station := ⟨⟨ea, hea, by rw [hstamp, hclk]⟩, ?_⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr hbare }⟩
      have hk' : (q.station c).timeout = keep.val := hkeep
      rw [heldOf_unheldFrom, hhb, hclk, hk']
      simp only [hclk]
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ready_at_spec (s : ArrayLink) (at' : Usize) (hlt : at'.val < 8) :
    ∃ r, fictionet_layer_link.Link.ready_at Mem s at' = ok r ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        r.val = max (whenReady n.asked 1000) (whenReady s.unheld_since s.keep_ms.val) := by
  unfold fictionet_layer_link.Link.ready_at
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; exact hlt
  obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; exact hlt))
  rw [hn, Std.bind_ok]
  have hget : s.neighbours.val[at'.val]? = some n := by
    rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
  obtain ⟨r1, hr1, hr1v⟩ := spaced_from_spec n.asked
  obtain ⟨r2, hr2, hr2v⟩ := when_ready_at_spec s.unheld_since s.keep_ms
  rw [hr1, Std.bind_ok, hr2, Std.bind_ok]
  have hr2' : r2.val = whenReady s.unheld_since s.keep_ms.val := by
    cases hu : s.unheld_since <;> simp [hu, whenReady] at hr2v ⊢ <;> exact hr2v
  by_cases hgt : r2 > r1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]
    refine ⟨r2, rfl, fun n' hn' => ?_⟩
    rw [hget] at hn'; cases hn'
    have : r1.val < r2.val := by scalar_tac
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)]
    refine ⟨r1, rfl, fun n' hn' => ?_⟩
    rw [hget] at hn'; cases hn'
    have : ¬ (r2.val > r1.val) := fun hc => hgt (by scalar_tac)
    omega

/-- The deadline used by the native scan for when this ARP slot can be reused. -/
def arpFreeAt (s : ArrayLink) (row : Neighbour) : Nat :=
  if row.kept = .Unresolved then
    min U64.max (max (whenReady row.asked 1000) (whenReady s.unheld_since s.keep_ms.val) +
      ((3 - row.sent.val) * 1000 + 3000))
  else max (whenReady row.asked 1000) row.until.val

private abbrev freedAtLoop (s : ArrayLink) :=
  fictionet_layer_link.Link.freed_at_loop Mem s.medium s.address s.addresses
    s.addresses_len s.ipv4_broadcasts s.neighbours s.keep_ms
    s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
    s.now s.due s.unheld_since s.arp_due s.neighbours.to_slice

private theorem arpFreeAt_le_max (s : ArrayLink) (row : Neighbour) : arpFreeAt s row ≤ U64.max := by
  unfold arpFreeAt
  split
  · exact Nat.min_le_left _ _
  · apply max_le
    · cases row.asked <;> simp [whenReady]
    · have bound := row.until.hBounds
      have maximum := u64_max_nat
      simp only [UScalarTy.numBits] at bound
      omega

/-- What `freed_at_loop_spec` gives about `res`. -/
structure FreedAtLoopSpecPost (s : ArrayLink) (earliest : U64) (at' : Usize) (res : Aeneas.Std.U64) : Prop where
  run : freedAtLoop s earliest at' = ok res
  res_le : res.val ≤ earliest.val
  res_all : (∀ j, at'.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      res.val ≤ arpFreeAt s n)
  res_witness : (res.val = earliest.val ∨
      ∃ j, at'.val ≤ j ∧ j < 8 ∧ ∃ n, s.neighbours.val[j]? = some n ∧
        res.val = arpFreeAt s n)

theorem freed_at_loop_spec (s : ArrayLink) :
    ∀ (k : Nat) (earliest : U64) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ res, FreedAtLoopSpecPost s earliest at' res := by
  intro k
  induction k with
  | zero =>
    intro earliest at' hk hle
    have hlen8 : s.neighbours.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨earliest, { run := ?_, res_le := le_refl _, res_all := fun j h1 h2 => by omega,
                        res_witness := Or.inl rfl }⟩
    unfold freedAtLoop
    rw [fictionet_layer_link.Link.freed_at_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro earliest at' hk hle
    have hlen8 : s.neighbours.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]
    have hlt : at' < 8#usize := by scalar_tac
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨fa, hfa, hfav⟩ := spaced_from_spec n.asked
    have hcont : ∀ fa1 : U64,
        fa1.val = arpFreeAt s n →
        freedAtLoop s earliest at' = (do
          let earliest1 ← if fa1 < earliest then ok fa1 else ok earliest
          let at1 ← at' + 1#usize
          freedAtLoop s earliest1 at1) →
        ∃ res, FreedAtLoopSpecPost s earliest at' res := by
      intro fa1 hfa1v hloop
      let ear1 := if fa1 < earliest then fa1 else earliest
      have hear1_eq : (if fa1 < earliest then ok fa1 else ok earliest) = ok ear1 := by
        by_cases h : fa1 < earliest <;> simp [ear1, h]
      have hear1_val : ear1.val = min fa1.val earliest.val := by
        by_cases h : fa1 < earliest
        · simp [ear1, h]; scalar_tac
        · simp [ear1, h]
          have : ¬ (fa1.val < earliest.val) := fun hc => h (by scalar_tac)
          omega
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨res, post⟩ := ih ear1 at1 (by scalar_tac) (by scalar_tac)
      have hle1 := post.res_le
      have hall1 := post.res_all
      have hex1 := post.res_witness
      refine ⟨res, { run := ?_, res_le := by omega, res_all := fun j hj1 hj2 n' hn' => ?_,
                     res_witness := ?_ }⟩
      · rw [hloop, hear1_eq, Std.bind_ok, hat1, Std.bind_ok]
        exact post.run
      · by_cases hj : j = at'.val
        · subst hj; rw [hget] at hn'; cases hn'; omega
        · exact hall1 j (by scalar_tac) hj2 n' hn'
      · rcases hex1 with heq | ⟨j, hj1, hj2, n', hn', heq⟩
        · by_cases h : fa1 < earliest
          · right; refine ⟨at'.val, le_refl _, by omega, n, hget, ?_⟩
            have : ear1 = fa1 := by simp [ear1, h]
            rw [heq, this, hfa1v]
          · left
            have : ear1 = earliest := by simp [ear1, h]
            rw [heq, this]
        · exact Or.inr ⟨j, by omega, hj2, n', hn', heq⟩
    cases kept : n.kept with
    | Empty | Resolved =>
      by_cases later : n.until > fa
      · have order : fa.val < n.until.val := by scalar_tac
        apply hcont n.until
        · simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte, ← hfav]
          omega
        · unfold freedAtLoop
          rw [fictionet_layer_link.Link.freed_at_loop.eq_1, hlen8, ite_eq_left_of_eq_true _ _ (eq_true hlt),
            hn, Std.bind_ok, hfa, Std.bind_ok]
          simp only [kept, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left later, Std.bind_ok]
      · have order : n.until.val ≤ fa.val := by scalar_tac
        apply hcont fa
        · simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte, ← hfav]
          omega
        · unfold freedAtLoop
          rw [fictionet_layer_link.Link.freed_at_loop.eq_1, hlen8, ite_eq_left_of_eq_true _ _ (eq_true hlt),
            hn, Std.bind_ok, hfa, Std.bind_ok]
          simp only [kept, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right later, Std.bind_ok]
    | Unresolved =>
      obtain ⟨ready, readyRun, readyVal⟩ := ready_at_spec s at' (by omega)
      let attempts := core.num.U8.saturating_sub ARP_ATTEMPTS n.sent
      let wide := core.convert.num.FromU64U8.from attempts
      have attemptsVal : attempts.val = 3 - n.sent.val := by
        unfold attempts core.num.U8.saturating_sub UScalar.saturating_sub
        rw [show ARP_ATTEMPTS = 3#u8 by simp [ARP_ATTEMPTS]]
        change max 0 (3 - n.sent.val) % 256 = _
        simp only [Nat.zero_le, max_eq_right]
        exact Nat.mod_eq_of_lt (by omega)
      have wideVal : wide.val = attempts.val := by
        change (UScalar.cast .U64 attempts).val = attempts.val
        have limit := attempts.hBounds
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        apply Nat.mod_eq_of_lt
        simp only [UScalarTy.numBits] at limit
        omega
      have retryVal : RETRY_MS.val = 1000 := by simp [RETRY_MS]
      have unreachableVal : UNREACHABLE_MS.val = 3000 := by simp [UNREACHABLE_MS]
      have wideBound : wide.val ≤ 3 := by rw [wideVal, attemptsVal]; omega
      have multiply : wide.val * RETRY_MS.val ≤ U64.max := by
        rw [retryVal, u64_max_nat]
        omega
      obtain ⟨retries, retriesRun, retriesVal⟩ := LinkStationSend.ok_of_spec
        (U64.mul_spec (x := wide) (y := RETRY_MS) multiply)
      have sumBound : retries.val + UNREACHABLE_MS.val ≤ U64.max := by
        rw [retriesVal, retryVal, unreachableVal, u64_max_nat]
        omega
      obtain ⟨delay, delayRun, delayVal⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := retries) (y := UNREACHABLE_MS) sumBound)
      have rowTime : (do
          let retries ← wide * RETRY_MS
          let delay ← retries + UNREACHABLE_MS
          ok (core.num.U64.saturating_add ready delay)) =
          ok (core.num.U64.saturating_add ready delay) := by
        simp only [Bind.bind, Std.bind_ok, retriesRun, delayRun]
      apply hcont (core.num.U64.saturating_add ready delay)
      · simp only [arpFreeAt, kept, ↓reduceIte, u64_saturating_add_val, readyVal n hget,
          delayVal, retriesVal, wideVal, attemptsVal, retryVal, unreachableVal]
      · unfold freedAtLoop
        rw [fictionet_layer_link.Link.freed_at_loop.eq_1, hlen8, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          hn, Std.bind_ok, hfa, Std.bind_ok]
        simp only [kept, Std.bind_ok, ↓reduceIte]
        rw [readyRun, Std.bind_ok]
        simp only [lift, Std.bind_ok]
        rw [rowTime, Std.bind_ok]

theorem freed_at_spec (s : ArrayLink) :
    ∃ res, fictionet_layer_link.Link.freed_at Mem s = ok res ∧
      (∀ n ∈ s.neighbours.val,
        res.val ≤ arpFreeAt s n) ∧
      (∃ n ∈ s.neighbours.val,
        res.val = arpFreeAt s n) := by
  unfold fictionet_layer_link.Link.freed_at
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨res, freed_at_loop_post⟩ := freed_at_loop_spec s 8 core.num.U64.MAX 0#usize (by decide) (by decide)
  have hres := freed_at_loop_post.run
  have hle := freed_at_loop_post.res_le
  have hall := freed_at_loop_post.res_all
  have hex := freed_at_loop_post.res_witness
  refine ⟨res, hres, fun n hn => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
    exact hall j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)
  · rcases hex with heq | ⟨j, -, hj8, n, hn, heq⟩
    · have h0 : 0 < s.neighbours.val.length := by rw [s.neighbours.property]; decide
      let n0 := s.neighbours.val[0]'h0
      have hget0 : s.neighbours.val[0]? = some n0 := List.getElem?_eq_getElem h0
      have hle0 := hall 0 (Nat.zero_le _) (by decide) n0 hget0
      have hmax0 := arpFreeAt_le_max s n0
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

/-- An exhausted row is due for failure after spacing, even during hold-back. -/
def arpRetryAt (s : ArrayLink) (n : Neighbour) : Nat :=
  if n.sent = ARP_ATTEMPTS then whenReady n.asked 1000
  else max (whenReady n.asked 1000) (whenReady s.unheld_since s.keep_ms.val)

theorem active_arpRetryAt_le (s : ArrayLink) (n : Neighbour) :
    activeAt (arpRetryAt s n) ≤
      activeAt (max (whenReady n.asked 1000) (whenReady s.unheld_since s.keep_ms.val)) := by
  unfold activeAt
  apply Nat.le_min.mpr
  refine ⟨(Nat.min_le_left _ _).trans ?_, Nat.min_le_right _ _⟩
  unfold arpRetryAt
  split <;> omega

/-- What `next_arp_loop_spec` gives about `res`. -/
structure NextArpLoopSpecPost (s : ArrayLink) (due : U64) (at' : Usize) (res : Aeneas.Std.U64) : Prop where
  run : fictionet_layer_link.Link.next_arp_loop Mem s.medium s.address s.addresses s.addresses_len s.ipv4_broadcasts
      s.neighbours s.keep_ms s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
      s.owed_up_len s.now s.due s.unheld_since s.arp_due 8#usize due at' = ok res
  le : res.val ≤ due.val
  before : (∀ j, at'.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Unresolved → n.want = .Yes →
      res.val ≤ activeAt (arpRetryAt s n))
  found : (res.val = due.val ∨
      ∃ j, at'.val ≤ j ∧ j < 8 ∧ ∃ n, s.neighbours.val[j]? = some n ∧
        n.kept = .Unresolved ∧ n.want = .Yes ∧
        res.val = activeAt (arpRetryAt s n))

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
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    cases hk' : n.kept <;> cases hw' : n.want
    case Unresolved.Yes =>
      have hs_eta : (Link.mk s.medium s.address s.addresses s.addresses_len s.ipv4_broadcasts s.neighbours
          s.keep_ms s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
          s.owed_up_len s.now s.due s.unheld_since s.arp_due : ArrayLink) = s := rfl
      obtain ⟨rdy, hrdy, hrdy'⟩ : ∃ rdy,
          (if n.sent = ARP_ATTEMPTS then spaced_from n.asked else
            fictionet_layer_link.Link.ready_at Mem s at') = ok rdy ∧
          rdy.val = arpRetryAt s n := by
        by_cases exhausted : n.sent = ARP_ATTEMPTS
        · obtain ⟨rdy, run, value⟩ := spaced_from_spec n.asked
          exact ⟨rdy, by rw [ite_eq_left exhausted]; exact run, by simpa [arpRetryAt, exhausted] using value⟩
        · obtain ⟨rdy, run, value⟩ := ready_at_spec s at' (by omega)
          exact ⟨rdy, by rw [ite_eq_right exhausted]; exact run,
            by simpa [arpRetryAt, exhausted] using value n hget⟩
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
        simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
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
        simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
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

theorem next_arp_spec (s : ArrayLink) :
    ∃ res, fictionet_layer_link.Link.next_arp Mem s = ok res ∧
      (s.addresses_len.val = 0 → res.val = U64.max) ∧
      (s.addresses_len.val > 0 →
        (∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
          res.val ≤ activeAt (arpRetryAt s n)) ∧
        (res.val = U64.max ∨
          ∃ n ∈ s.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes ∧
            res.val = activeAt (arpRetryAt s n))) := by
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
        simp [Slice.len, Slice.length, Array.val_to_slice, addrs_len_4]
      have hqlen : q.addrs4.length = s.addresses_len.val := by
        rw [inv.addrs4_eq, List.length_map, List.length_take, addrs_len_4]
        exact Nat.min_eq_left inv.addrs4_len
      by_cases hlt4 : s.addresses_len.val < 4
      · have hlt : s.addresses_len < 4#usize := by scalar_tac
        obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.addresses.to_slice s.addresses_len addr
            (by simp [Slice.length, Array.val_to_slice, addrs_len_4]; omega))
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
          simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mem_addrs_mut, array_as_mut_eq, Std.bind_ok]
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
                      ((hdue1_pos (by change len1.val > 0; scalar_tac)).1 n member kept want).trans
                        (active_arpRetryAt_le s1 n)))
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
          simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mem_addrs_mut, array_as_mut_eq, Std.bind_ok]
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
          s.addresses.to_slice idx (by simp [addrs_len_4]) hidx_lt rfl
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
        simp only [mem_addrs_mut, array_as_mut_eq, Std.bind_ok]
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
                    ((hdue1_pos hpos).1 n member kept want).trans (active_arpRetryAt_le s1 n)))

end LinkLayerArp
