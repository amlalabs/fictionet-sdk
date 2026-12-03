import LinkLayerState

/-! # The link's ARP cache: queries and timers

`place_of` (through the remembered neighbour or a scan of the used places),
`held`, `free`, `free_place`, the bounded-memory choice `oldest_of` and
`place_for`, `ready_at`, `freed_at`, `ask_at`, `wanted` and `next_arp`, each
read as a statement about `ArrayLink`'s neighbour rows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

local instance : DecidableEq Kept := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

theorem slice_set_val {α : Type} (s : Slice α) (i : Usize) (v : α) :
    (s.set i v).val = s.val.set i.val v := by
  simp [Slice.set, Slice.setAtNat]

theorem nb_len_8 (s : ArrayLink) : s.neighbours.val.length = 8 := s.neighbours.property

theorem neighbours_len_eq (s : ArrayLink) :
    fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
  unfold fictionet_layer_link.Link.neighbours_len
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]

/-- A pair bound from `ok`: Aeneas's `let (a, b) ← ok (x, y)`. -/
theorem bind_pair {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); f a b) = f x y := by simp only [Std.bind_ok]; rfl

theorem neighbour_matches_eq (n : Neighbour) (addr : U32) :
    neighbour_matches n addr = ok (decide (n.kept ≠ .Empty ∧ n.address = addr)) := by
  unfold neighbour_matches
  cases hk : n.kept <;> simp

/-- The scan of `place_of`: the first used place that holds `addr`, else the
cache's length. Both of its loops have this body. -/
theorem place_of_loop0_spec (v : Slice Neighbour) (hv : v.val.length = 8) (used : Usize)
    (hused : used.val ≤ 8) (addr : U32) :
    ∀ (k : Nat) (a : Usize), used.val - a.val = k → a.val ≤ used.val →
      ∃ idx, Link.place_of_loop0 used addr v a = ok idx ∧
        (idx.val = 8 ∨ (a.val ≤ idx.val ∧ idx.val < used.val ∧
          ∃ n, v.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr)) ∧
        (∀ j, a.val ≤ j → j < used.val → j < idx.val → ∀ n, v.val[j]? = some n →
          n.kept ≠ .Empty → n.address ≠ addr) := by
  intro k
  induction k with
  | zero =>
    intro a hk hle
    rw [Link.place_of_loop0.eq_1]
    have hnot : ¬ (a < used) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨Slice.len v, rfl, Or.inl ?_, fun j h1 h2 => by omega⟩
    simp [Slice.len, hv]
  | succ k ih =>
    intro a hk hle
    rw [Link.place_of_loop0.eq_1]
    have hlt : a < used := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hav : a.val < v.val.length := by rw [hv]; scalar_tac
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec v a (by simp [Slice.length]; omega))
    rw [hn, Std.bind_ok, neighbour_matches_eq, Std.bind_ok]
    have hget : v.val[a.val]? = some n := by
      rw [List.getElem?_eq_getElem hav]; rw [hnv]
    by_cases hm : n.kept ≠ .Empty ∧ n.address = addr
    · rw [decide_eq_true hm]
      simp only [↓reduceIte]
      refine ⟨a, rfl, Or.inr ⟨le_refl _, by scalar_tac, n, hget, hm⟩, fun j h1 h2 h3 => by omega⟩
    · rw [decide_eq_false hm]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ha1, Std.bind_ok]
      obtain ⟨idx, hidx, hone, hall⟩ := ih a1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, ?_, fun j h1 h2 h3 n' hn' hne => ?_⟩
      · rcases hone with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2, h3⟩
      · by_cases hj : j = a.val
        · subst hj
          rw [hget, Option.some.injEq] at hn'
          subst hn'
          exact fun he => hm ⟨hne, he⟩
        · exact hall j (by scalar_tac) h2 h3 n' hn' hne

theorem place_of_loop1_spec (v : Slice Neighbour) (hv : v.val.length = 8) (used : Usize)
    (hused : used.val ≤ 8) (addr : U32) :
    ∀ (k : Nat) (a : Usize), used.val - a.val = k → a.val ≤ used.val →
      ∃ idx, Link.place_of_loop1 used addr v a = ok idx ∧
        (idx.val = 8 ∨ (a.val ≤ idx.val ∧ idx.val < used.val ∧
          ∃ n, v.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr)) ∧
        (∀ j, a.val ≤ j → j < used.val → j < idx.val → ∀ n, v.val[j]? = some n →
          n.kept ≠ .Empty → n.address ≠ addr) := by
  intro k
  induction k with
  | zero =>
    intro a hk hle
    rw [Link.place_of_loop1.eq_1]
    have hnot : ¬ (a < used) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨Slice.len v, rfl, Or.inl ?_, fun j h1 h2 => by omega⟩
    simp [Slice.len, hv]
  | succ k ih =>
    intro a hk hle
    rw [Link.place_of_loop1.eq_1]
    have hlt : a < used := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hav : a.val < v.val.length := by rw [hv]; scalar_tac
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec v a (by simp [Slice.length]; omega))
    rw [hn, Std.bind_ok, neighbour_matches_eq, Std.bind_ok]
    have hget : v.val[a.val]? = some n := by
      rw [List.getElem?_eq_getElem hav]; rw [hnv]
    by_cases hm : n.kept ≠ .Empty ∧ n.address = addr
    · rw [decide_eq_true hm]
      simp only [↓reduceIte]
      refine ⟨a, rfl, Or.inr ⟨le_refl _, by scalar_tac, n, hget, hm⟩, fun j h1 h2 h3 => by omega⟩
    · rw [decide_eq_false hm]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      rw [ha1, Std.bind_ok]
      obtain ⟨idx, hidx, hone, hall⟩ := ih a1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, ?_, fun j h1 h2 h3 n' hn' hne => ?_⟩
      · rcases hone with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2, h3⟩
      · by_cases hj : j = a.val
        · subst hj
          rw [hget, Option.some.injEq] at hn'
          subst hn'
          exact fun he => hm ⟨hne, he⟩
        · exact hall j (by scalar_tac) h2 h3 n' hn' hne

/-- `place_of` answers the place that holds `addr`, the first one (no other
place holds it: `nb_nodup`), or the cache's length. The remembered
neighbour agrees with its place (`HintAgrees`), and places past
`neighbours_used` are empty. -/
theorem place_of_spec (s : ArrayLink) (addr : U32)
    (hused : s.neighbours_used.val ≤ 8)
    (hbeyond : ∀ i, s.neighbours_used.val ≤ i → ∀ row, s.neighbours.val[i]? = some row →
      row.kept = .Empty)
    (hhint : LinkStationSend.HintAgrees s s.neighbours.to_slice)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address) :
    ∃ idx, fictionet_layer_link.Link.place_of Mem s addr = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
  unfold fictionet_layer_link.Link.place_of
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  have hv : s.neighbours.to_slice.val.length = 8 := by simp [Array.val_to_slice, nb_len_8]
  have fromLoop : ∀ idx : Usize,
      (idx.val = 8 ∨ ((0#usize).val ≤ idx.val ∧ idx.val < s.neighbours_used.val ∧
        ∃ n, s.neighbours.to_slice.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr)) →
      (∀ j, (0#usize).val ≤ j → j < s.neighbours_used.val → j < idx.val →
        ∀ n, s.neighbours.to_slice.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) →
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
    intro idx hone hall
    simp only [Array.val_to_slice] at hone hall
    rcases hone with h8 | ⟨-, hlt, n, hn, hne, ha⟩
    · refine ⟨by omega, fun h => by omega, fun j hj n hn hne => ?_⟩
      by_cases hju : j < s.neighbours_used.val
      · exact hall j (Nat.zero_le _) hju (by omega) n hn hne
      · exact absurd (hbeyond j (by omega) n hn) hne
    · exact ⟨by omega, fun _ => ⟨n, hn, hne, ha⟩,
        fun j hj n' hn' hne' => hall j (Nat.zero_le _) (by omega) hj n' hn' hne'⟩
  split
  · rename_i hu
    split
    · rename_i ha
      have hu' : s.neighbour_hint.until ≠ 0#u64 := by simpa using hu
      obtain ⟨n, hn, hres, haddr, -⟩ := hhint hu'
      simp only [Array.val_to_slice] at hn
      have hlt : s.neighbour_hint.at.val < 8 := by
        have := (List.getElem?_eq_some_iff.mp hn).1
        rwa [nb_len_8] at this
      have hne : n.kept ≠ .Empty := by rw [hres]; decide
      refine ⟨s.neighbour_hint.at, rfl, by omega, fun _ => ⟨n, hn, hne, haddr.trans ha⟩,
        fun j hj n' hn' hne' => ?_⟩
      have := hnodup j s.neighbour_hint.at.val (by omega) hlt (by omega) n' n hn' hn hne' hne
      rwa [haddr, ha] at this
    · obtain ⟨idx, hidx, hone, hall⟩ := place_of_loop0_spec s.neighbours.to_slice hv
        s.neighbours_used hused addr _ 0#usize rfl (by simp)
      exact ⟨idx, hidx, fromLoop idx hone hall⟩
  · obtain ⟨idx, hidx, hone, hall⟩ := place_of_loop1_spec s.neighbours.to_slice hv
      s.neighbours_used hused addr _ 0#usize rfl (by simp)
    exact ⟨idx, hidx, fromLoop idx hone hall⟩

theorem held_eq_spec (s : ArrayLink) (at' : Usize) (now : U64) :
    fictionet_layer_link.Link.held Mem s at' now =
      ok (match s.neighbours.val[at'.val]? with
        | some n => decide (n.kept = .Resolved ∧ now.val < n.until.val)
        | none => false) := by
  unfold fictionet_layer_link.Link.held
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]
  rw [hlen8]
  by_cases hge : at' ≥ 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
    have hnone : s.neighbours.val[at'.val]? = none :=
      List.getElem?_eq_none (by rw [s.neighbours.property]; scalar_tac)
    rw [hnone]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
    have hlt : at'.val < 8 := by
      have : ¬ (at'.val ≥ 8) := fun hc => hge (by scalar_tac)
      omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [nb_len_8]; omega)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    rw [hget]
    cases hk : n.kept <;> simp only [Std.bind_ok, Bool.false_and, Bool.true_and, ok.injEq]
    · simp [hk]
    · simp [hk]
    · simp only [hk, true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac

theorem spaced_spec (w : When) (now : U64) :
    spaced w now = ok (match w with | .Never => true | .At t => decide (t.val + 1000 ≤ now.val)) := by
  unfold spaced
  rw [when_elapsed_spec]
  have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
  cases w <;> simp [h1000]

theorem spaced_from_spec (w : When) :
    ∃ r, spaced_from w = ok r ∧ r.val = whenReady w 1000 := by
  unfold spaced_from
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec w RETRY_MS
  have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
  exact ⟨r, hr, by cases w <;> simp [whenReady, h1000] at hrv ⊢ <;> exact hrv⟩

theorem free_spec (s : ArrayLink) (at' : Usize) (now : U64) (hlt : at'.val < 8) :
    ∃ b, fictionet_layer_link.Link.free Mem s at' now = ok b ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        (b = true ↔ ArpSlotReusable n now) := by
  have bound : at'.val < s.neighbours.val.length := by rwa [nb_len_8]
  let row := s.neighbours.val[at'.val]'bound
  have entry : s.neighbours.val[at'.val]? = some row := List.getElem?_eq_getElem bound
  obtain ⟨b, read, reflects⟩ := free_arp_neighbour_read s at' now row entry
  refine ⟨b, read, fun n sameSlot => ?_⟩
  rw [entry, Option.some.injEq] at sameSlot
  rw [← sameSlot]
  exact reflects

theorem free_place_spec (s : ArrayLink) (now : U64) :
    type_of% (free_arp_place_read s now) :=
  free_arp_place_read s now

/-- `ready_at`: a second after the place's last request (RFC 1122 section
2.3.2.1). -/
theorem ready_at_spec (s : ArrayLink) (at' : Usize) (hlt : at'.val < 8) :
    ∃ r, fictionet_layer_link.Link.ready_at Mem s at' = ok r ∧
      ∀ n, s.neighbours.val[at'.val]? = some n → r.val = whenReady n.asked 1000 := by
  unfold fictionet_layer_link.Link.ready_at
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; exact hlt
  obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; exact hlt))
  rw [hn, Std.bind_ok]
  have hget : s.neighbours.val[at'.val]? = some n := by
    rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
  obtain ⟨r1, hr1, hr1v⟩ := spaced_from_spec n.asked
  refine ⟨r1, hr1, fun n' hn' => ?_⟩
  rw [hget] at hn'; cases hn'
  exact hr1v

/-- `s` rebuilt from its fields, as the translated loops pass it. -/
theorem link_eta (s : ArrayLink) :
    (Link.mk s.medium s.device_mtu s.receive_limit s.address s.addresses s.addresses_len
      s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used
      s.neighbour_hint s.keep_ms s.unreachable_ms s.nd s.owed s.owed_start s.owed_len s.owed_up
      s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due : ArrayLink) = s := rfl

/-- When the place `row` frees for a lookup of this host's (`freed_at`): an
unresolved place once its last request fails and its cooldown ends, an
empty one once spaced and its cooldown ends, a resolved one once spaced. -/
def arpFreeAt (s : ArrayLink) (row : Neighbour) : Nat :=
  if row.kept = .Unresolved then
    min U64.max (whenReady row.asked 1000 + (3 - row.sent.val) * 1000 + s.unreachable_ms.val)
  else if row.kept = .Empty then max (whenReady row.asked 1000) row.until.val
  else whenReady row.asked 1000

private abbrev freedAtLoop (s : ArrayLink) :=
  fictionet_layer_link.Link.freed_at_loop Mem s.medium s.device_mtu s.receive_limit s.address
    s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
    s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd s.owed
    s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due
    s.arp_due s.neighbours.to_slice

theorem whenReady_le_max (w : When) : whenReady w 1000 ≤ U64.max := by
  cases w <;> simp [whenReady]

private theorem arpFreeAt_le_max (s : ArrayLink) (row : Neighbour) : arpFreeAt s row ≤ U64.max := by
  unfold arpFreeAt
  have hw := whenReady_le_max row.asked
  split
  · exact Nat.min_le_left _ _
  · split
    · apply max_le hw
      have bound := row.until.hBounds
      have maximum := u64_max_nat
      simp only [UScalarTy.numBits] at bound
      omega
    · exact hw

theorem freed_at_loop_spec (s : ArrayLink) :
    ∀ (k : Nat) (earliest : U64) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ res, freedAtLoop s earliest at' = ok res ∧
        res.val ≤ earliest.val ∧
        (∀ j, at'.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
          res.val ≤ arpFreeAt s n) ∧
        (res.val = earliest.val ∨
          ∃ j, at'.val ≤ j ∧ j < 8 ∧ ∃ n, s.neighbours.val[j]? = some n ∧
            res.val = arpFreeAt s n) := by
  intro k
  have hlen8 : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]
  induction k with
  | zero =>
    intro earliest at' hk hle
    unfold freedAtLoop
    rw [fictionet_layer_link.Link.freed_at_loop.eq_1, hlen8]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨earliest, rfl, le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro earliest at' hk hle
    unfold freedAtLoop
    rw [fictionet_layer_link.Link.freed_at_loop.eq_1, hlen8]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨fa, hfa, hfav⟩ := spaced_from_spec n.asked
    rw [hfa, Std.bind_ok]
    have hcont : ∀ fa1 : U64,
        fa1.val = arpFreeAt s n →
        ∃ res, (do
          let earliest1 ← if fa1 < earliest then ok fa1 else ok earliest
          let at1 ← at' + 1#usize
          freedAtLoop s earliest1 at1) = ok res ∧
        res.val ≤ earliest.val ∧
        (∀ j, at'.val ≤ j → j < 8 → ∀ n', s.neighbours.val[j]? = some n' →
          res.val ≤ arpFreeAt s n') ∧
        (res.val = earliest.val ∨
          ∃ j, at'.val ≤ j ∧ j < 8 ∧ ∃ n', s.neighbours.val[j]? = some n' ∧
            res.val = arpFreeAt s n') := by
      intro fa1 hfa1v
      let ear1 := if fa1 < earliest then fa1 else earliest
      have hear1_eq : (if fa1 < earliest then ok fa1 else ok earliest) = ok ear1 := by
        by_cases h : fa1 < earliest <;> simp [ear1, h]
      rw [hear1_eq, Std.bind_ok]
      have hear1_val : ear1.val = min fa1.val earliest.val := by
        by_cases h : fa1 < earliest
        · simp [ear1, h]; scalar_tac
        · simp [ear1, h]
          have : ¬ (fa1.val < earliest.val) := fun hc => h (by scalar_tac)
          omega
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨res, hres, hle1, hall1, hex1⟩ := ih ear1 at1 (by scalar_tac) (by scalar_tac)
      refine ⟨res, hres, by omega, fun j hj1 hj2 n' hn' => ?_, ?_⟩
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
    | Empty =>
      simp only [kept, bind_pair]
      simp only [Std.bind_ok, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      by_cases later : n.until > fa
      · rw [ite_eq_left (by simpa using later), Std.bind_ok]
        have order : fa.val < n.until.val := by scalar_tac
        apply hcont n.until
        simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte, ← hfav]
        omega
      · rw [ite_eq_right (by simpa using later), Std.bind_ok]
        have order : n.until.val ≤ fa.val := by scalar_tac
        apply hcont fa
        simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte, ← hfav]
        omega
    | Resolved =>
      simp only [kept, bind_pair]
      simp only [Std.bind_ok, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      apply hcont fa
      simp only [arpFreeAt, kept, reduceCtorEq, ↓reduceIte, ← hfav]
    | Unresolved =>
      simp only [kept, bind_pair]
      simp only [Std.bind_ok, ↓reduceIte]
      rw [link_eta]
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
      have wideBound : wide.val ≤ 3 := by rw [wideVal, attemptsVal]; omega
      have multiply : wide.val * RETRY_MS.val ≤ U64.max := by
        rw [retryVal, u64_max_nat]
        omega
      obtain ⟨retries, retriesRun, retriesVal⟩ := LinkStationSend.ok_of_spec
        (U64.mul_spec (x := wide) (y := RETRY_MS) multiply)
      simp only [lift, Std.bind_ok]
      have rowTime : (do
          let retry_ms ← wide * RETRY_MS
          let i19 ← fictionet_layer_link.Link.ready_at Mem s at'
          ok (core.num.U64.saturating_add (core.num.U64.saturating_add i19 retry_ms) s.unreachable_ms)) =
          ok (core.num.U64.saturating_add (core.num.U64.saturating_add ready retries) s.unreachable_ms) := by
        simp only [Bind.bind, Std.bind_ok, retriesRun, readyRun]
      rw [rowTime, Std.bind_ok]
      apply hcont
      simp only [arpFreeAt, kept, ↓reduceIte, u64_saturating_add_val, readyVal n hget,
        retriesVal, wideVal, attemptsVal, retryVal]
      omega

theorem freed_at_spec (s : ArrayLink) :
    ∃ res, fictionet_layer_link.Link.freed_at Mem s = ok res ∧
      (∀ n ∈ s.neighbours.val, res.val ≤ arpFreeAt s n) ∧
      (∃ n ∈ s.neighbours.val, res.val = arpFreeAt s n) := by
  unfold fictionet_layer_link.Link.freed_at
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨res, hres, hle, hall, hex⟩ := freed_at_loop_spec s 8 core.num.U64.MAX 0#usize (by decide) (by decide)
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

theorem ask_at_spec (s : ArrayLink) (at' : U64) :
    ∃ s', fictionet_layer_link.Link.ask_at Mem s at' = ok s' ∧
      s' = { s with arp_due := s'.arp_due } ∧
      s'.arp_due.val = min (activeAt at'.val) s.arp_due.val ∧
      s'.arp_due.val < U64.max := by
  unfold fictionet_layer_link.Link.ask_at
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
  rw [hat1, Std.bind_ok]
  have hlt1 : at1.val < U64.max := by unfold activeAt at hat1v; omega
  by_cases hlt : at1 < s.arp_due
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    exact ⟨{ s with arp_due := at1 }, rfl, rfl, by simp [hat1v]; scalar_tac, hlt1⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    have hge : s.arp_due.val ≤ at1.val := by
      have : ¬ (at1.val < s.arp_due.val) := fun hc => hlt (by scalar_tac)
      omega
    exact ⟨s, rfl, rfl, by omega, by omega⟩

theorem wanted_loop_spec (s : ArrayLink) (now : U64) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, fictionet_layer_link.Link.wanted_loop Mem s.neighbours now 8#usize at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧
          n.kept = .Unresolved ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
          (match n.asked with | .Never => True | .At t => t.val + 1000 ≤ now.val)) ∧
        (∀ j, at'.val ≤ j → j < idx.val → ∀ n, s.neighbours.val[j]? = some n →
          n.kept = .Unresolved → n.want = .Yes → n.sent.val < 3 →
          ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [fictionet_layer_link.Link.wanted_loop.eq_1]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac, fun h => by scalar_tac, fun j h1 h2 => by scalar_tac⟩
  | succ k ih =>
    intro at' hk hle
    rw [fictionet_layer_link.Link.wanted_loop.eq_1]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    rw [spaced_spec]
    have hfalse_cont :
        (n.kept = .Unresolved → n.want = .Yes → n.sent.val < 3 →
          ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000) →
        ∃ idx, (do let at1 ← at' + 1#usize
                   fictionet_layer_link.Link.wanted_loop Mem s.neighbours now 8#usize at1) = ok idx ∧
          at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
          (idx.val < 8 → ∃ n', s.neighbours.val[idx.val]? = some n' ∧
            n'.kept = .Unresolved ∧ n'.want = .Yes ∧ n'.sent.val < 3 ∧
            (match n'.asked with | .Never => True | .At t => t.val + 1000 ≤ now.val)) ∧
          (∀ j, at'.val ≤ j → j < idx.val → ∀ n', s.neighbours.val[j]? = some n' →
            n'.kept = .Unresolved → n'.want = .Yes → n'.sent.val < 3 →
            ∃ t : U64, n'.asked = .At t ∧ now.val < t.val + 1000) := by
      intro hno_here
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, h3, fun j hj1 hj2 n' hn' hku hwy tries => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hn'; cases hn'; exact hno_here hku hwy tries
      · exact h4 j (by scalar_tac) hj2 n' hn' hku hwy tries
    cases hk' : n.kept with
    | Empty | Resolved =>
      cases n.want <;> simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
        exact hfalse_cont (fun h => by rw [hk'] at h; cases h)
    | Unresolved =>
      cases hw' : n.want with
      | No =>
        simp only [Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hfalse_cont (fun _ h => by rw [hw'] at h; cases h)
      | Yes =>
        have attempts : ARP_ATTEMPTS.val = 3 := by simp [ARP_ATTEMPTS]
        by_cases available : n.sent < ARP_ATTEMPTS
        · have tries : n.sent.val < 3 := by scalar_tac
          cases asked : n.asked with
          | Never =>
            simp only [Std.bind_ok, Bool.true_and, available, decide_true, ↓reduceIte]
            exact ⟨at', rfl, le_refl _, hle,
              fun _ => ⟨n, hget, hk', hw', tries, by simp [asked]⟩, by omega⟩
          | At t =>
            by_cases spaced : t.val + 1000 ≤ now.val
            · simp only [Std.bind_ok, Bool.true_and, available, spaced, decide_true, ↓reduceIte]
              exact ⟨at', rfl, le_refl _, hle,
                fun _ => ⟨n, hget, hk', hw', tries, by simp [asked, spaced]⟩, by omega⟩
            · simp only [Std.bind_ok, Bool.true_and, available, decide_true, spaced, decide_false,
                Bool.false_eq_true, ↓reduceIte]
              exact hfalse_cont (fun _ _ _ => ⟨t, asked, by omega⟩)
        · simp only [Std.bind_ok, Bool.true_and, available, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact hfalse_cont (fun _ _ tries => False.elim (available (by scalar_tac)))

theorem wanted_spec (s : ArrayLink) (now : U64) :
    ∃ idx, fictionet_layer_link.Link.wanted Mem s now = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 →
        s.addresses_len.val > 0 ∧
        ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept = .Unresolved ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
          (match n.asked with | .Never => True | .At t => t.val + 1000 ≤ now.val)) ∧
      (idx.val = 8 →
        s.addresses_len.val = 0 ∨
        (∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes → n.sent.val < 3 →
          ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000)) := by
  unfold fictionet_layer_link.Link.wanted
  rw [neighbours_len_eq, Std.bind_ok]
  by_cases h0 : s.addresses_len = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    exact ⟨8#usize, rfl, by scalar_tac, fun h => by scalar_tac, fun _ => Or.inl (by rw [h0]; rfl)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have hpos : s.addresses_len.val > 0 := by
      have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨idx, hidx, -, hle, hok, hno⟩ := wanted_loop_spec s now 8 0#usize (by decide) (by decide)
    refine ⟨idx, hidx, hle, fun hlt => ⟨hpos, hok hlt⟩, fun h8 => Or.inr fun n hn hku hwy tries => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [nb_len_8] at hj; exact hj
    exact hno j (Nat.zero_le _) (by omega) _ (List.getElem?_eq_getElem hj) hku hwy tries

/-- When a place's next request, or its failure once its requests are spent,
is due: a second after its last request. -/
def arpRetryAt (_s : ArrayLink) (n : Neighbour) : Nat := whenReady n.asked 1000

theorem active_arpRetryAt_le (s : ArrayLink) (n : Neighbour) :
    activeAt (arpRetryAt s n) ≤ activeAt (whenReady n.asked 1000) := le_refl _

private abbrev nextArpLoop (s : ArrayLink) :=
  fictionet_layer_link.Link.next_arp_loop Mem s.medium s.device_mtu s.receive_limit s.address
    s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
    s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd s.owed
    s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due
    s.arp_due 8#usize

theorem next_arp_loop_spec (s : ArrayLink) :
    ∀ (k : Nat) (due : U64) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ res, nextArpLoop s due at' = ok res ∧
        res.val ≤ due.val ∧
        (∀ j, at'.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
          n.kept = .Unresolved → n.want = .Yes →
          res.val ≤ activeAt (arpRetryAt s n)) ∧
        (res.val = due.val ∨
          ∃ j, at'.val ≤ j ∧ j < 8 ∧ ∃ n, s.neighbours.val[j]? = some n ∧
            n.kept = .Unresolved ∧ n.want = .Yes ∧
            res.val = activeAt (arpRetryAt s n)) := by
  intro k
  induction k with
  | zero =>
    intro due at' hk hle
    unfold nextArpLoop
    rw [fictionet_layer_link.Link.next_arp_loop.eq_1]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨due, rfl, le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro due at' hk hle
    unfold nextArpLoop
    rw [fictionet_layer_link.Link.next_arp_loop.eq_1]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    cases hk' : n.kept <;> cases hw' : n.want
    case Unresolved.Yes =>
      simp only [Std.bind_ok, Bool.and_self, ↓reduceIte]
      rw [link_eta]
      obtain ⟨rdy, hrdy, hrdy'⟩ : ∃ rdy,
          (if n.sent = ARP_ATTEMPTS then spaced_from n.asked else
            fictionet_layer_link.Link.ready_at Mem s at') = ok rdy ∧
          rdy.val = arpRetryAt s n := by
        by_cases exhausted : n.sent = ARP_ATTEMPTS
        · obtain ⟨rdy, run, value⟩ := spaced_from_spec n.asked
          exact ⟨rdy, by rw [ite_eq_left exhausted]; exact run, value⟩
        · obtain ⟨rdy, run, value⟩ := ready_at_spec s at' (by omega)
          exact ⟨rdy, by rw [ite_eq_right exhausted]; exact run, value n hget⟩
      rw [hrdy, Std.bind_ok]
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
      rw [hrdy1, Std.bind_ok]
      let due1 := if rdy1 < due then rdy1 else due
      have hdue1_eq : (if rdy1 < due then ok rdy1 else ok due) = ok due1 := by
        by_cases h : rdy1 < due <;> simp [due1, h]
      rw [hdue1_eq, Std.bind_ok]
      have hdue1_val : due1.val = min rdy1.val due.val := by
        by_cases h : rdy1 < due
        · simp [due1, h]; scalar_tac
        · simp [due1, h]
          have : ¬ (rdy1.val < due.val) := fun hc => h (by scalar_tac)
          omega
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨res, hres, hle1, hall1, hex1⟩ := ih due1 at1 (by scalar_tac) (by scalar_tac)
      refine ⟨res, hres, by omega, fun j hj1 hj2 n' hn' hku hwy => ?_, ?_⟩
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
      simp only [Std.bind_ok, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨res, hres, hle1, hall1, hex1⟩ := ih due at1 (by scalar_tac) (by scalar_tac)
      refine ⟨res, hres, hle1, fun j hj1 hj2 n' hn' hku hwy => ?_, ?_⟩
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
    obtain ⟨res, hres, -, hall, hex⟩ := next_arp_loop_spec s 8 core.num.U64.MAX 0#usize (by decide) (by decide)
    refine ⟨res, hres, fun hz => absurd (UScalar.eq_of_val_eq hz) h0, fun _ => ⟨fun n hn hku hwy => ?_, ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
      exact hall j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hku hwy
    · rcases hex with heq | ⟨j, -, hj8, n, hn, hku, hwy, heq⟩
      · exact Or.inl (heq.trans u64_max_val)
      · exact Or.inr ⟨n, List.mem_of_getElem? hn, hku, hwy, heq⟩

local instance : DecidableEq Origin := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- No ARP request went for the place within the last second at `now`. -/
def SpacedAt (w : When) (now : U64) : Prop :=
  match w with | .Never => True | .At t => t.val + 1000 ≤ now.val

instance (w : When) (now : U64) : Decidable (SpacedAt w now) := by
  unfold SpacedAt; cases w <;> infer_instance

/-- A place `oldest_of` may give up for `origin`: resolved, made by
`origin`, and spaced. -/
def OldestFits (n : Neighbour) (now : U64) (origin : Origin) : Prop :=
  n.kept = .Resolved ∧ n.origin = origin ∧ SpacedAt n.asked now

theorem same_origin_eq (a b : Origin) : same_origin a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

theorem spaced_eq (w : When) (now : U64) : spaced w now = ok (decide (SpacedAt w now)) := by
  rw [spaced_spec]
  cases w <;> simp [SpacedAt]

theorem oldest_of_loop_spec (s : ArrayLink) (now : U64) (origin : Origin) :
    ∀ (k : Nat) (best : Usize) (bestUntil : U64) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      (best.val = 8 ∨ (best.val < 8 ∧ ∃ n, s.neighbours.val[best.val]? = some n ∧
        OldestFits n now origin)) →
      ∃ idx, Link.oldest_of_loop now origin s.neighbours.to_slice 8#usize best bestUntil at' = ok idx ∧
        (idx.val = 8 ∨ (idx.val < 8 ∧ ∃ n, s.neighbours.val[idx.val]? = some n ∧
          OldestFits n now origin)) ∧
        (idx.val = 8 → best.val = 8 ∧ ∀ j, at'.val ≤ j → j < 8 → ∀ n,
          s.neighbours.val[j]? = some n → ¬ OldestFits n now origin) := by
  intro k
  induction k with
  | zero =>
    intro best bestUntil at' hk hle hbest
    rw [Link.oldest_of_loop.eq_1]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨best, rfl, hbest, fun h8 => ⟨h8, fun j h1 h2 => by omega⟩⟩
  | succ k ih =>
    intro best bestUntil at' hk hle hbest
    rw [Link.oldest_of_loop.eq_1]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have skip : ¬ OldestFits n now origin →
        ∃ idx, (do
          let (best1, best_until1) ← ok (best, bestUntil)
          let at1 ← at' + 1#usize
          Link.oldest_of_loop now origin s.neighbours.to_slice 8#usize best1 best_until1 at1) = ok idx ∧
        (idx.val = 8 ∨ (idx.val < 8 ∧ ∃ n, s.neighbours.val[idx.val]? = some n ∧
          OldestFits n now origin)) ∧
        (idx.val = 8 → best.val = 8 ∧ ∀ j, at'.val ≤ j → j < 8 → ∀ n,
          s.neighbours.val[j]? = some n → ¬ OldestFits n now origin) := by
      intro fits
      rw [bind_pair, hat1, Std.bind_ok]
      obtain ⟨idx, hidx, hone, hnone⟩ := ih best bestUntil at1 (by scalar_tac) (by scalar_tac) hbest
      refine ⟨idx, hidx, hone, fun h8 => ⟨(hnone h8).1, fun j hj1 hj2 n' hn' => ?_⟩⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget, Option.some.injEq] at hn'; subst hn'; exact fits
      · exact (hnone h8).2 j (by scalar_tac) hj2 n' hn'
    cases hk : n.kept with
    | Empty | Unresolved =>
      simp only [Std.bind_ok, same_origin_eq, spaced_eq]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
      exact skip (fun h => by have h1 := h.1; rw [hk] at h1; cases h1)
    | Resolved =>
      simp only [Std.bind_ok, same_origin_eq, spaced_eq, Bool.true_and]
      by_cases fits : OldestFits n now origin
      · obtain ⟨f1, f2, f3⟩ := fits
        simp only [f2, f3, decide_true, Bool.true_and]
        by_cases take : best = 8#usize ∨ n.until < bestUntil
        · have hcond : (decide (best = 8#usize) || decide (n.until < bestUntil)) = true := by
            rcases take with h | h <;> simp [h]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), bind_pair, hat1, Std.bind_ok]
          obtain ⟨idx, hidx, hone, hnone⟩ := ih at' n.until at1 (by scalar_tac) (by scalar_tac)
            (Or.inr ⟨by scalar_tac, n, hget, f1, f2, f3⟩)
          exact ⟨idx, hidx, hone, fun h8 => absurd (hnone h8).1 (by scalar_tac)⟩
        · have hcond : ¬ (decide (best = 8#usize) || decide (n.until < bestUntil)) = true := by
            simp only [not_or] at take
            simp [take.1, take.2]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), bind_pair, hat1, Std.bind_ok]
          obtain ⟨idx, hidx, hone, hnone⟩ := ih best bestUntil at1 (by scalar_tac) (by scalar_tac) hbest
          refine ⟨idx, hidx, hone, fun h8 => ?_⟩
          have hb := (hnone h8).1
          exact absurd (UScalar.eq_of_val_eq (by simpa using hb) : best = 8#usize) (not_or.mp take).1
      · have hcond : ¬ (decide (n.origin = origin) && decide (SpacedAt n.asked now) &&
            (decide (best = 8#usize) || decide (n.until < bestUntil))) = true := by
          intro hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact fits ⟨hk, hc.1.1, hc.1.2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        exact skip fits

/-- `oldest_of`: a place made by `origin` that may be given up (resolved and
spaced), or the cache's length when there is none. -/
theorem oldest_of_spec (s : ArrayLink) (now : U64) (origin : Origin) :
    ∃ idx, fictionet_layer_link.Link.oldest_of Mem s now origin = ok idx ∧
      (idx.val = 8 ∨ (idx.val < 8 ∧ ∃ n, s.neighbours.val[idx.val]? = some n ∧
        OldestFits n now origin)) ∧
      (idx.val = 8 → ∀ n ∈ s.neighbours.val, ¬ OldestFits n now origin) := by
  unfold fictionet_layer_link.Link.oldest_of
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property]
  simp only [hlen8]
  obtain ⟨idx, hidx, hone, hnone⟩ := oldest_of_loop_spec s now origin 8 8#usize core.num.U64.MAX 0#usize
    (by decide) (by decide) (Or.inl rfl)
  refine ⟨idx, hidx, hone, fun h8 n hn => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  have hj8 : j < 8 := by rw [nb_len_8] at hj; exact hj
  exact (hnone h8).2 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)

/-- `place_for`: a place to take for a new address made by `origin`: an
empty or free one (`free_place`); else a peer's that may be given up; and,
for this host's own lookup, one of its own. -/
theorem place_for_spec (s : ArrayLink) (now : U64) (origin : Origin) :
    ∃ idx, fictionet_layer_link.Link.place_for Mem s now origin = ok idx ∧ idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ row, s.neighbours.val[idx.val]? = some row ∧
        ((row.kept = .Empty ∧ row.until = 0#u64) ∨ ArpSlotReusable row now ∨
          (OldestFits row now .Peer) ∨ (origin = .Ours ∧ OldestFits row now .Ours))) ∧
      (idx.val = 8 → ∀ row ∈ s.neighbours.val,
        ¬ (row.kept = .Empty ∧ row.until = 0#u64) ∧ ¬ ArpSlotReusable row now ∧
        ¬ OldestFits row now .Peer ∧ (origin = .Ours → ¬ OldestFits row now .Ours)) := by
  unfold fictionet_layer_link.Link.place_for
  rw [neighbours_len_eq, Std.bind_ok]
  obtain ⟨free, hfree, hfle, hfok, hfnone⟩ := free_place_spec s now
  rw [hfree, Std.bind_ok]
  by_cases hf : free < 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    have hf' : free.val < 8 := by scalar_tac
    obtain ⟨row, hrow, hcase⟩ := hfok hf'
    refine ⟨free, rfl, hfle, fun _ => ⟨row, hrow, ?_⟩, fun h => by omega⟩
    rcases hcase with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
    have hf8 : free.val = 8 := by have : ¬ free.val < 8 := fun h => hf (by scalar_tac); omega
    obtain ⟨peer, hpeer, hpone, hpnone⟩ := oldest_of_spec s now .Peer
    rw [hpeer, Std.bind_ok]
    have peerCase : peer.val < 8 → ∃ row, s.neighbours.val[peer.val]? = some row ∧
        OldestFits row now .Peer := by
      intro hlt
      rcases hpone with h | ⟨-, row, hrow, hfit⟩
      · omega
      · exact ⟨row, hrow, hfit⟩
    have noneFree := hfnone hf8
    cases origin with
    | Peer =>
      simp only [Std.bind_ok, Bool.or_true, ↓reduceIte]
      refine ⟨peer, rfl, ?_, fun hlt => ?_, fun h8 row hrow => ?_⟩
      · rcases hpone with h | ⟨h, -⟩ <;> omega
      · obtain ⟨row, hrow, hfit⟩ := peerCase hlt
        exact ⟨row, hrow, Or.inr (Or.inr (Or.inl hfit))⟩
      · exact ⟨(noneFree row hrow).1, (noneFree row hrow).2, hpnone h8 row hrow,
          fun h => by cases h⟩
    | Ours =>
      simp only [Std.bind_ok, Bool.or_false]
      by_cases hp : peer < 8#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hp))]
        have hlt : peer.val < 8 := by scalar_tac
        obtain ⟨row, hrow, hfit⟩ := peerCase hlt
        exact ⟨peer, rfl, by omega, fun _ => ⟨row, hrow, Or.inr (Or.inr (Or.inl hfit))⟩,
          fun h => by omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hp))]
        have hp8 : peer.val = 8 := by
          rcases hpone with h | ⟨h, -⟩
          · exact h
          · exact absurd (by scalar_tac) hp
        obtain ⟨own, hown, hoone, honone⟩ := oldest_of_spec s now .Ours
        refine ⟨own, hown, ?_, fun hlt => ?_, fun h8 row hrow => ?_⟩
        · rcases hoone with h | ⟨h, -⟩ <;> omega
        · rcases hoone with h | ⟨-, row, hrow, hfit⟩
          · omega
          · exact ⟨row, hrow, Or.inr (Or.inr (Or.inr ⟨trivial, hfit⟩))⟩
        · exact ⟨(noneFree row hrow).1, (noneFree row hrow).2, hpnone hp8 row hrow,
            fun _ => honone h8 row hrow⟩

/-- `remember_neighbour`: the hint names the place `at'` and copies its row. -/
theorem remember_neighbour_spec (s : ArrayLink) (at' : Usize) (hlt : at'.val < 8) (n : Neighbour)
    (hn : s.neighbours.val[at'.val]? = some n) :
    fictionet_layer_link.Link.remember_neighbour Mem s at' =
      ok { s with neighbour_hint := ⟨at', n.address, n.link, n.until⟩ } := by
  unfold fictionet_layer_link.Link.remember_neighbour
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, nb_len_8]; exact hlt))
  have : n0 = n := by
    simp only [Array.val_to_slice] at hn0v
    rw [List.getElem?_eq_getElem (by rw [nb_len_8]; exact hlt)] at hn
    exact hn0v.trans (Option.some.inj hn)
  subst this
  rw [hn0, Std.bind_ok]

/-- The cache facts `place_of` reads (all in `StateInv`): `neighbours_used`
bounds the used places, places past it are empty, the remembered neighbour
agrees with its place, and no two non-empty places hold one address. -/
def CacheWF (s : ArrayLink) : Prop :=
  s.neighbours_used.val ≤ 8 ∧
  (∀ i, s.neighbours_used.val ≤ i → ∀ row, s.neighbours.val[i]? = some row → row.kept = .Empty) ∧
  LinkStationSend.HintAgrees s s.neighbours.to_slice ∧
  (∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
      n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)

theorem StateInv.cacheWF {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) : CacheWF s :=
  ⟨inv.neighbours_used_le, fun i hi row hrow => (inv.beyond_used i hi row hrow).1,
    inv.hint_agrees, inv.nb_nodup⟩

theorem place_of_wf (s : ArrayLink) (addr : U32) (wf : CacheWF s) :
    ∃ idx, fictionet_layer_link.Link.place_of Mem s addr = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ n, s.neighbours.val[idx.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (∀ j < idx.val, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) :=
  place_of_spec s addr wf.1 wf.2.1 wf.2.2.1 wf.2.2.2

end LinkLayerArp
