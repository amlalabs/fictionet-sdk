import LinkLayer.Lemmas.KeptPlaces
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Record.SameTactic
import LinkLayer.Effect.Emptied
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Spaced
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.StationSend
import Library

/-! # `Link::fail_due_arp`: what each pass does

`fail_due_arp` walks the ARP table once. At each `Unresolved` row out of
requests it queues an unreachable notice up (`Link::queue_up`) and, when the
notice was queued, empties that row, which then remembers the failure until its
hold ends (`failedRow`); it waits while the hold of the failure the row remembers
still runs. Every other row and every other part is kept. So a
property of the link that a queued notice keeps, and that emptying such a row
keeps, holds after the pass (`fail_due_arp_preserves`).
`fail_due_arp_read` gives the pass row by row, `fail_due_arp_stalled` when it changes nothing, and
`fail_due_arp_reads` what it reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

section Any

open LinkMarkFree (bind_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- What the pass does at the row `n` in place `k`; `waits` says its lookup is open. -/
private def failRow (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (k : Usize) (n : Neighbour) (waits : Bool) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  if waits then
    if n.sent = ARP_ATTEMPTS then do
      let due ← spaced n.asked now
      if due then
        if now >= n.failed.until then do
          let limit ← Link.up_capacity mem s
          let (went, queued) ← Link.queue_up mem s (OwedUp.Unreachable4 n.address) limit
          if went then do
            let (rows, back) ← mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut queued.neighbours
            let (row, put) ← Slice.index_mut_usize rows k
            let hold ← lift (core.num.U64.saturating_add now queued.unreachable_ms)
            let empty ← emptied { row with failed := { address := row.address, «until» := hold } }
            ok { queued with neighbours := back (put empty) }
          else ok queued
        else ok s
      else ok s
    else ok s
  else ok s

private theorem fail_due_arp_round (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (k : Usize) :
    Link.fail_due_arp_loop mem s now k = (do
      let count ← Link.neighbours_len mem s
      if k < count then do
        let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
        let n ← Slice.index_usize rows k
        let waits ← pending n.kept
        let next ← failRow mem s now k n waits
        let k1 ← k + 1#usize
        Link.fail_due_arp_loop mem next now k1
      else ok s) := by
  rw [Link.fail_due_arp_loop.eq_1]
  rfl

/-- The link `t` with the ARP table and the notices owed up of `s`. -/
private abbrev withArp (t s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  { t with neighbours := s.neighbours, owed_up := s.owed_up, owed_up_len := s.owed_up_len }

private theorem failRow_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {k : Usize} {n : Neighbour}
    {waits : Bool} (run : failRow mem s now k n waits = ok s') : s' = withArp s s' := by
  unfold failRow at run
  split at run
  · split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, queued, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          split at run
          · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
            simp only [Std.uncurry_apply_pair] at run
            obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
            simp only [Std.uncurry_apply_pair] at run
            obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            cases (queue_up_effect mem _ _ _ _ _).mp queued <;> rfl
          · cases Library.ok_inj run
            cases (queue_up_effect mem _ _ _ _ _).mp queued <;> rfl
        · cases Library.ok_inj run
          rfl
      · cases Library.ok_inj run
        rfl
    · cases Library.ok_inj run
      rfl
  · cases Library.ok_inj run
    rfl

/-- What the pass reads is the same on both links. -/
private structure SameArp (a b : Link M A N O N6 R6 D6 Ow OU) : Prop where
  rows : b.neighbours = a.neighbours
  ring : b.owed_up = a.owed_up
  start : b.owed_up_start = a.owed_up_start
  count : b.owed_up_len = a.owed_up_len
  hold : b.unreachable_ms = a.unreachable_ms

variable {mem} in
private theorem SameArp.back {a b : Link M A N O N6 R6 D6 Ow OU} (same : SameArp a b) : withArp b a = b := by
  rw [withArp, ← same.rows, ← same.ring, ← same.count]

private theorem failRow_reads {a b : Link M A N O N6 R6 D6 Ow OU} (same : SameArp a b) (now : U64) (k : Usize)
    (n : Neighbour) (waits : Bool) :
    failRow mem b now k n waits = Std.bind (failRow mem a now k n waits) fun x => ok (withArp b x) := by
  unfold failRow
  cases waits with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, same.back]
  | true =>
    by_cases tries : n.sent = ARP_ATTEMPTS
    · simp only [↓reduceIte, tries, Std.bind_assoc]
      refine bind_congr' fun due => ?_
      cases due with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, same.back]
      | true =>
        by_cases over : now >= n.failed.until
        · simp only [↓reduceIte, over, Std.bind_assoc]
          rw [up_capacity_same mem same.ring]
          refine bind_congr' fun limit => ?_
          rw [queue_up_reads mem same.ring same.start same.count]
          conv_rhs => rw [queue_up_reads mem (a := a) (b := a) rfl rfl rfl]
          simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
          refine bind_congr' fun answer => ?_
          obtain ⟨went, x⟩ := answer
          cases went with
          | false => simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, withArp, ← same.rows]
          | true =>
            simp only [Std.uncurry_apply_pair, ↓reduceIte, ← same.rows, ← same.hold, Std.bind_assoc]
            refine bind_congr' fun taken => ?_
            obtain ⟨_, _⟩ := taken
            simp only [Std.uncurry_apply_pair, Std.bind_assoc]
            refine bind_congr' fun taken => ?_
            obtain ⟨_, _⟩ := taken
            simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok, emptied_eq]
        · simp only [↓reduceIte, over, Std.bind_ok, same.back]
    · simp only [↓reduceIte, tries, Std.bind_ok, same.back]

private theorem past {k count : Usize} (room : Usize.max - k.val ≤ 0) : ¬ k < count := by
  scalar_tac

private theorem fail_due_arp_loop_reads (now : U64) : ∀ (n : Nat) (a b : Link M A N O N6 R6 D6 Ow OU) (k : Usize),
    SameArp a b → Usize.max - k.val ≤ n →
      Link.fail_due_arp_loop mem b now k = Std.bind (Link.fail_due_arp_loop mem a now k) fun x => ok (withArp b x) := by
  intro n
  induction n with
  | zero =>
    intro a b k same room
    rw [fail_due_arp_round mem b, fail_due_arp_round mem a, neighbours_len_same mem same.rows]
    simp only [Std.bind_assoc]
    refine bind_congr' fun count => ?_
    rw [ite_eq_right (past room), ite_eq_right (past room), Std.bind_ok, same.back]
  | succ n ih =>
    intro a b k same room
    rw [fail_due_arp_round mem b, fail_due_arp_round mem a, neighbours_len_same mem same.rows]
    simp only [Std.bind_assoc]
    refine bind_congr' fun count => ?_
    by_cases more : k < count
    · rw [ite_eq_left more, ite_eq_left more, same.rows]
      simp only [Std.bind_assoc]
      refine bind_congr' fun rows => bind_congr' fun row => bind_congr' fun waits => ?_
      rw [failRow_reads mem same]
      conv_rhs => rw [failRow_reads mem (a := a) (b := a) ⟨rfl, rfl, rfl, rfl, rfl⟩]
      have inside : k.val < count.val := more
      have one : (1#usize).val = 1 := rfl
      obtain ⟨next, step, nextVal⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
      simp only [Std.bind_assoc, Std.bind_ok, step]
      exact bind_congr' fun x =>
        ih (withArp a x) (withArp b x) next ⟨rfl, rfl, same.start, rfl, same.hold⟩ (by omega)
    · rw [ite_eq_right more, ite_eq_right more, Std.bind_ok, same.back]

/-- From any place on, the pass reads the ARP table, the notices owed up and the hold time alone. -/
theorem fail_due_arp_from_reads {a b : Link M A N O N6 R6 D6 Ow OU} (rows : b.neighbours = a.neighbours)
    (ring : b.owed_up = a.owed_up) (start : b.owed_up_start = a.owed_up_start) (count : b.owed_up_len = a.owed_up_len)
    (hold : b.unreachable_ms = a.unreachable_ms) (now : U64) (k : Usize) :
    Link.fail_due_arp_loop mem b now k = Link.fail_due_arp_loop mem a now k >>= fun x =>
      ok { b with neighbours := x.neighbours, owed_up := x.owed_up, owed_up_len := x.owed_up_len } :=
  fail_due_arp_loop_reads mem now _ a b k ⟨rows, ring, start, count, hold⟩ (le_refl _)

/-- The pass reads the ARP table, the notices owed up and the hold time alone. -/
theorem fail_due_arp_reads {a b : Link M A N O N6 R6 D6 Ow OU} (rows : b.neighbours = a.neighbours)
    (ring : b.owed_up = a.owed_up) (start : b.owed_up_start = a.owed_up_start) (count : b.owed_up_len = a.owed_up_len)
    (hold : b.unreachable_ms = a.unreachable_ms) (now : U64) :
    Link.fail_due_arp mem b now = Link.fail_due_arp mem a now >>= fun x =>
      ok { b with neighbours := x.neighbours, owed_up := x.owed_up, owed_up_len := x.owed_up_len } :=
  fail_due_arp_from_reads mem rows ring start count hold now 0#usize

private theorem fail_due_arp_loop_frame (now : U64) : ∀ (n : Nat) (s s' : Link M A N O N6 R6 D6 Ow OU) (k : Usize),
    Usize.max - k.val ≤ n → Link.fail_due_arp_loop mem s now k = ok s' → s' = withArp s s' := by
  intro n
  induction n with
  | zero =>
    intro s s' k room run
    rw [fail_due_arp_round] at run
    obtain ⟨count, -, run⟩ := Library.bind_ok_inv run
    rw [ite_eq_right (past room)] at run
    cases Library.ok_inj run
    rfl
  | succ n ih =>
    intro s s' k room run
    rw [fail_due_arp_round] at run
    obtain ⟨count, -, run⟩ := Library.bind_ok_inv run
    by_cases more : k < count
    · rw [ite_eq_left more] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨x, ran, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
      have nextVal := Library.add_val step
      have one : (1#usize).val = 1 := rfl
      have first := failRow_frame mem ran
      calc s' = withArp x s' := ih x s' next (by omega) run
        _ = withArp (withArp s x) s' := by rw [← first]
        _ = withArp s s' := rfl
    · rw [ite_eq_right more] at run
      cases Library.ok_inj run
      rfl

/-- From any place on, the pass changes the ARP table and the notices owed up alone. -/
theorem fail_due_arp_from_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {k : Usize}
    (run : Link.fail_due_arp_loop mem s now k = ok s') :
    s' = { s with neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } :=
  fail_due_arp_loop_frame mem now _ s s' k (le_refl _) run

/-- The whole pass is the pass from the first place on. -/
theorem fail_due_arp_eq (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link.fail_due_arp mem s now = Link.fail_due_arp_loop mem s now 0#usize := rfl

/-- The pass changes the ARP table and the notices owed up alone. -/
theorem fail_due_arp_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (run : Link.fail_due_arp mem s now = ok s') :
    s' = { s with neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } :=
  fail_due_arp_from_frame mem run

theorem fail_due_arp_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (run : Link.fail_due_arp mem s now = ok s') :
    LinkRecord.Keeps [.neighbours, .owedUp, .owedUpLen] s s' := by
  have frame := fail_due_arp_frame mem run
  frame_same [frame]

end Any

/-- **`fail_due_arp` keeps what each combined notice-queue and row-clear step keeps.** -/
theorem fail_due_arp_preserves_pair {P : lm.State → Prop} {s s' : lm.State} {now : U64}
    (expired : ∀ {a b : lm.State} {at' : Usize} {n : Neighbour} {limit : Usize}
      {put : Neighbour → Slice Neighbour} {hold : U64},
      Link.up_capacity lm.mem a = ok limit →
      Link.queue_up lm.mem a (OwedUp.Unreachable4 n.address) limit = ok (true, b) →
      b.neighbours.val[at'.val]? = some n →
      isPending n.kept →
      spacedNow n.asked now = true ∧ n.failed.until.val ≤ now.val →
      Slice.index_mut_usize b.neighbours.to_slice at' = ok (n, put) →
      P a → P { b with neighbours := b.neighbours.back (put (failedRow n hold)) })
    (start : P s) (h : Link.fail_due_arp lm.mem s now = ok s') : P s' := by
  have hloop : ∀ (fuel : Nat) (st st' : lm.State) (at_ : Usize),
      st.neighbours.val.length - at_.val ≤ fuel → P st →
      Link.fail_due_arp_loop lm.mem st now at_ = ok st' → P st' := by
    intro fuel
    induction fuel with
    | zero =>
      intro st st' at_ hfuel p hl
      rw [Link.fail_due_arp_loop] at hl
      rw [neighbours_len_eq, Std.bind_ok] at hl
      have hge : ¬ (at_ < st.neighbours.to_slice.len) := by scalar_tac
      rw [ite_eq_right hge, ok.injEq] at hl
      subst hl; exact p
    | succ k ih =>
      intro st st' at_ hfuel p hl
      rw [Link.fail_due_arp_loop] at hl
      rw [neighbours_len_eq, Std.bind_ok] at hl
      by_cases hlt : at_ < st.neighbours.to_slice.len
      · rw [ite_eq_left hlt] at hl
        rw [mem_nb_ref, Std.bind_ok] at hl
        obtain ⟨n, hread, hl⟩ := Library.bind_ok_inv hl
        have hn_get : st.neighbours.val[at_.val]? = some n :=
          (nb_index_bounds st.neighbours at_ n hread).2
        obtain ⟨b, hb, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨st1, hst1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨at1, hat1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hat1; subst hat1
        have h1v : (1#usize : Usize).val = 1 := rfl
        have p1 : P st1 ∧ st1.neighbours.val.length = st.neighbours.val.length := by
          cases hb_val : b with
          | false =>
            rw [hb_val, ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
            subst hst1; exact ⟨p, rfl⟩
          | true =>
            have hunres : isPending n.kept := by
              rw [pending_eq, ok.injEq] at hb; rw [hb, hb_val]
            rw [hb_val, ite_eq_left rfl] at hst1
            by_cases hsent : n.sent = ARP_ATTEMPTS
            · rw [ite_eq_left hsent] at hst1
              obtain ⟨b1, hlate, hst1⟩ := Library.bind_ok_inv hst1
              rw [spaced_eq, ok.injEq] at hlate
              cases b1 with
              | false =>
                rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                subst hst1; exact ⟨p, rfl⟩
              | true =>
                rw [ite_eq_left rfl] at hst1
                split at hst1
                case isFalse => rw [ok.injEq] at hst1; subst hst1; exact ⟨p, rfl⟩
                rename_i over
                obtain ⟨i1, places, hst1⟩ := Library.bind_ok_inv hst1
                obtain ⟨⟨b2, st2⟩, hqu, hst1⟩ := Library.bind_ok_inv hst1
                simp only [Std.uncurry_apply_pair] at hst1
                have keep := queue_up_keeps_parts lm.mem hqu
                cases b2 with
                | false =>
                  rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                  subst hst1
                  cases (queue_up_effect lm.mem _ _ _ _ _).mp hqu
                  exact ⟨p, rfl⟩
                | true =>
                  rw [ite_eq_left rfl] at hst1
                  obtain ⟨⟨s1, back⟩, hmut0, hst1⟩ := Library.bind_ok_inv hst1
                  rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at hmut0
                  obtain ⟨rfl, rfl⟩ := hmut0
                  simp only [Std.uncurry_apply_pair] at hst1
                  obtain ⟨⟨n1, put⟩, hmut, hst1⟩ := Library.bind_ok_inv hst1
                  simp only [Std.uncurry_apply_pair] at hst1
                  obtain ⟨i2, -, hst1⟩ := Library.bind_ok_inv hst1
                  rw [emptied_eq, Std.bind_ok, ok.injEq] at hst1
                  subst hst1
                  obtain ⟨_, hn1_get, wrote⟩ :=
                    nb_index_mut_bounds st2.neighbours at_ n1 put hmut
                  obtain rfl : n = n1 := by
                    rw [keep.neighbours, hn_get] at hn1_get
                    exact Option.some.inj hn1_get
                  exact ⟨expired places hqu hn1_get hunres ⟨hlate, over⟩ hmut p,
                    (congrArg List.length (wrote _)).trans (by rw [List.length_set, keep.neighbours])⟩
            · rw [ite_eq_right hsent, ok.injEq] at hst1
              subst hst1; exact ⟨p, rfl⟩
        exact ih st1 st' v (by rw [p1.2]; omega) p1.1 hl
      · rw [ite_eq_right hlt, ok.injEq] at hl
        subst hl; exact p
  exact hloop s.neighbours.val.length s s' 0#usize (by simp) start h

/-- **`fail_due_arp` keeps what each of its steps keeps.** -/
theorem fail_due_arp_preserves {P : lm.State → Prop} {s s' : lm.State} {now : U64}
    (queued : ∀ {a b : lm.State} {item : OwedUp} {limit : Usize} {flag : Bool}
      {_places : Link.up_capacity lm.mem a = ok limit}, P a → Link.queue_up lm.mem a item limit = ok (flag, b) → P b)
    (cleared : ∀ {a : lm.State} {at' : Usize} {n : Neighbour} {put : Neighbour → Slice Neighbour}
      {hold : U64} {_late : spacedNow n.asked now = true ∧ n.failed.until.val ≤ now.val}, P a → a.neighbours.val[at'.val]? = some n →
      isPending n.kept → Slice.index_mut_usize a.neighbours.to_slice at' = ok (n, put) →
      P { a with neighbours := a.neighbours.back (put (failedRow n hold)) })
    (start : P s) (h : Link.fail_due_arp lm.mem s now = ok s') : P s' :=
  fail_due_arp_preserves_pair
    (fun places hqu here waits late hmut p => cleared (_late := late) (queued (_places := places) p hqu) here waits hmut)
    start h

end LinkEffect

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

theorem fail_due_arp_skip (s : lm.State) (t : U64) (index : Usize) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row)
    (blocked : s.owed_up.val.length ≤ s.owed_up_len.val ∨ ¬ ArpFailureDue row t) :
    ∃ next, next.val = index.val + 1 ∧
      fictionet_layer_link.Link.fail_due_arp_loop lm.mem s t index =
        fictionet_layer_link.Link.fail_due_arp_loop lm.mem s t next := by
  obtain ⟨slotBound, rowValue⟩ := List.getElem?_eq_some_iff.mp entry
  have naturalBound : index.val < s.neighbours.val.length := by omega
  have count : fictionet_layer_link.Link.neighbours_len lm.mem s = ok s.neighbours.to_slice.len :=
    LinkLayerArp.neighbours_len_eq s
  have atEntry : index < s.neighbours.to_slice.len := by scalar_tac
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, nb_slice_val] using slotBound
  obtain ⟨item, read, itemValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have itemIsRow : item = row :=
    (by simpa only [nb_slice_val] using itemValue : item = _).trans rowValue
  rw [itemIsRow] at read
  obtain ⟨next, add, nextVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  refine ⟨next, nextVal, ?_⟩
  rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_left atEntry]
  simp only [link_places, read, Std.bind_ok, LinkEffect.pending_eq]
  cases kept : LinkEffect.isPending row.kept with
  | false => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, add]
  | true =>
    by_cases attempts : row.sent = ARP_ATTEMPTS
    · have elapsed : spaced row.asked t = ok
          (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ t.val)) := by
        rw [LinkLayerArp.spaced_spec]
        cases row.asked <;> simp [LinkEffect.retry_ms_eq]
      cases due : (match row.asked with
          | .Never => true
          | .At since => decide (since.val + RETRY_MS.val ≤ t.val)) with
      | false =>
        rw [due] at elapsed
        simp only [Std.bind_ok, attempts, elapsed, Bool.false_eq_true, ↓reduceIte, add]
      | true =>
        rw [due] at elapsed
        by_cases over : row.failed.until ≤ t
        swap
        · simp only [Std.bind_ok, attempts, elapsed, ↓reduceIte, ge_iff_le, over, add]
        have full := blocked.resolve_right (fun noDue => noDue ⟨kept, attempts, elapsed, over⟩)
        have refuse : fictionet_layer_link.Link.queue_up lm.mem s (.Unreachable4 row.address) s.owed_up.to_slice.len =
            ok (false, s) :=
          (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mpr (.full (by scalar_tac))
        simp only [Std.bind_ok, attempts, elapsed, ↓reduceIte, ge_iff_le, over, up_capacity_spec s, refuse, add]
        change (ok s >>= fun state => fictionet_layer_link.Link.fail_due_arp_loop lm.mem state t next) = _
        simp only [Bind.bind, Std.bind_ok]
    · simp only [Std.bind_ok, attempts, ↓reduceIte, add]

/-- The ARP scan preserves pending work when the notice queue is full or no row is due. -/
theorem fail_due_arp_stalled (s : lm.State) (t : U64)
    (blocked : s.owed_up.val.length ≤ s.owed_up_len.val ∨ ∀ row ∈ s.neighbours.val, ¬ ArpFailureDue row t) :
    fictionet_layer_link.Link.fail_due_arp lm.mem s t = ok s := by
  have count : fictionet_layer_link.Link.neighbours_len lm.mem s = ok s.neighbours.to_slice.len :=
    LinkLayerArp.neighbours_len_eq s
  have scan : ∀ (fuel : Nat) (index : Usize), s.neighbours.val.length - index.val = fuel →
      fictionet_layer_link.Link.fail_due_arp_loop lm.mem s t index = ok s := by
    intro fuel
    induction fuel with
    | zero =>
      intro index remaining
      have atEnd : ¬ index < s.neighbours.to_slice.len := by scalar_tac
      rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right atEnd]
    | succ fuel ih =>
      intro index remaining
      have bound : index.val < s.neighbours.val.length := by omega
      let row := s.neighbours.val[index.val]'bound
      have entry : s.neighbours.val[index.val]? = some row := List.getElem?_eq_getElem bound
      obtain ⟨next, nextVal, skipped⟩ :=
        fail_due_arp_skip s t index row entry (blocked.imp_right fun noDue => noDue row (List.getElem_mem _))
      rw [skipped]
      exact ih next (by omega)
  exact scan s.neighbours.val.length 0#usize rfl

theorem fail_due_arp_empty (s : lm.State) (t : U64)
    (empty : ∀ n ∈ s.neighbours.val, n.kept = .Empty) :
    fictionet_layer_link.Link.fail_due_arp lm.mem s t = ok s :=
  fail_due_arp_stalled s t (Or.inr (fun n member due => by
    have kept := due.1
    rw [empty n member] at kept
    cases kept))

/-- What `fail_due_arp_step` gives about `updated`, `next`. -/
structure FailDueArpStepPost (s : lm.State) (now : U64) (index : Usize) (row : Neighbour) (updated : lm.State) (next : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.fail_due_arp_loop lm.mem s now index =
      fictionet_layer_link.Link.fail_due_arp_loop lm.mem updated now next
  next_eq : next.val = index.val + 1
  frame : updated = { s with
      neighbours := updated.neighbours, owed_up := updated.owed_up, owed_up_len := updated.owed_up_len }
  rows : updated.neighbours.val = s.neighbours.val.set index.val
      (LinkEffect.failedRow row (core.num.U64.saturating_add now s.unreachable_ms))
  count : updated.owed_up_len.val = s.owed_up_len.val + 1
  places : updated.owed_up.val.length = s.owed_up.val.length
  items : ringElems updated.owed_up.val updated.owed_up_start.val updated.owed_up_len.val updated.owed_up.val.length =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++ [.Unreachable4 row.address]

/-- A due IPv4 row with queue space is put into cooldown and its notice is appended
before the scan continues. -/
theorem fail_due_arp_step (s : lm.State) (now : U64) (index : Usize) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row) (pending : LinkEffect.isPending row.kept)
    (attempts : row.sent = ARP_ATTEMPTS) (elapsed : spaced row.asked now = ok true)
    (over : row.failed.until ≤ now) (start : s.owed_up_start.val < s.owed_up.val.length) (room : s.owed_up_len.val < s.owed_up.val.length) :
    ∃ updated next, FailDueArpStepPost s now index row updated next := by
  obtain ⟨indexBound, _⟩ := List.getElem?_eq_some_iff.mp entry
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, nb_slice_val] using indexBound
  have length : fictionet_layer_link.Link.neighbours_len lm.mem s = ok s.neighbours.to_slice.len :=
    LinkLayerArp.neighbours_len_eq s
  have indexEight : index.val < s.neighbours.val.length := by
    omega
  have atEntry : index < s.neighbours.to_slice.len := by scalar_tac
  have rowValue : (s.neighbours.val[index.val]'indexBound) = row := by
    rw [List.getElem?_eq_getElem indexBound] at entry
    exact Option.some.inj entry
  obtain ⟨read, readResult, readValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have readRow : read = row := by
    exact (by simpa only [nb_slice_val] using readValue : read = _).trans rowValue
  obtain ⟨queued, queue_up_post⟩ :=
    queue_up_spec s (.Unreachable4 row.address) s.owed_up.to_slice.len start (by simp) (by simpa using room)
  have queuedRun := queue_up_post.run
  have queuedLength := queue_up_post.len_eq
  have queuedState := queue_up_post.frame
  have queue := queue_up_post.ring
  have neighbours : queued.neighbours = s.neighbours := by
    have frame := congrArg (fun q : lm.State => q.neighbours) queuedState
    exact frame
  have unreachable : queued.unreachable_ms = s.unreachable_ms := by
    have frame := congrArg (fun q : lm.State => q.unreachable_ms) queuedState
    exact frame
  obtain ⟨⟨current, replace⟩, updateRun, updateValue, updateBack⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice index sliceBound)
  have currentRow : current = row := by
    exact (by simpa only [nb_slice_val] using updateValue : current = _).trans rowValue
  have canAdvance : index.val + (1#usize).val ≤ Usize.max := by
    have most := _root_.Link.Calls.LinkMemory.nb_length_le s.neighbours
    change index.val + 1 ≤ Usize.max
    omega
  obtain ⟨next, add, nextValue⟩ :=
    LinkStationSend.ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) canAdvance)
  let cooled : Neighbour := LinkEffect.failedRow row (core.num.U64.saturating_add now queued.unreachable_ms)
  let updated : lm.State :=
    { queued with neighbours := s.neighbours.back (replace cooled) }
  refine ⟨updated, next, { run := ?_,
                           next_eq := nextValue,
                           frame := ?_,
                           rows := ?_,
                           count := queuedLength,
                           places := (tablePlaces_eq.mp (queue_up_places queuedRun)).2.2,
                           items := queue }⟩
  · rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, length, Std.bind_ok, ite_eq_left atEntry]
    simp only [link_places, Std.bind_ok, readResult, readRow, LinkEffect.pending_eq, pending, attempts, elapsed,
      ge_iff_le, over, up_capacity_spec s, queuedRun, add, ↓reduceIte, lift, LinkEffect.emptied_eq]
    change ((if true = true then do
          let (current, replace) ← queued.neighbours.to_slice.index_mut_usize index
          let hold := core.num.U64.saturating_add now queued.unreachable_ms
          ok { queued with neighbours := queued.neighbours.back (replace (LinkEffect.failedRow current hold)) }
        else ok queued) >>= fun updatedState =>
      fictionet_layer_link.Link.fail_due_arp_loop lm.mem updatedState now next) = _
    rw [ite_eq_left (show true = true from rfl), neighbours, updateRun, Std.bind_ok, currentRow]
    change (ok updated >>= fun updatedState =>
      fictionet_layer_link.Link.fail_due_arp_loop lm.mem updatedState now next) = _
    simp only [Bind.bind, Std.bind_ok]
  · have frame := congrArg (fun q : lm.State => { q with neighbours := updated.neighbours }) queuedState
    exact frame
  · change (s.neighbours.back (replace cooled)).val = _
    have value : (replace cooled).val = s.neighbours.val.set index.val cooled := by
      rw [updateBack]
      simp [Slice.set, Slice.setAtNat, nb_slice_val]
    rw [Neighbours.back_val _ _ (by rw [value, List.length_set]), value]
    simp only [cooled, unreachable]

/-- The native scan has a complete finite trace of skipped and failed rows. -/
theorem fail_due_arp_read (s : lm.State) (now : U64)
    (start : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length) :
    ∃ final failed, fictionet_layer_link.Link.fail_due_arp lm.mem s now = ok final ∧
      ArpFailureScan now 0 s final failed := by
  classical
  have count (state : lm.State) : fictionet_layer_link.Link.neighbours_len lm.mem state = ok state.neighbours.to_slice.len :=
    LinkLayerArp.neighbours_len_eq state
  have scan : ∀ (fuel : Nat) (index : Usize) (state : lm.State),
      state.neighbours.val.length - index.val = fuel → index.val ≤ state.neighbours.val.length → state.owed_up_start.val < state.owed_up.val.length → state.owed_up_len.val ≤ state.owed_up.val.length →
      ∃ final failed, fictionet_layer_link.Link.fail_due_arp_loop lm.mem state now index = ok final ∧
        ArpFailureScan now index.val state final failed := by
    intro fuel
    induction fuel with
    | zero =>
      intro index state remaining upper head size
      have atEnd : ¬ index < state.neighbours.to_slice.len := by scalar_tac
      have last : index.val = state.neighbours.val.length := by omega
      rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right atEnd]
      exact ⟨state, [], rfl, by rw [last]; exact .done state⟩
    | succ fuel ih =>
      intro index state remaining upper head size
      have inArena : index.val < state.neighbours.val.length := by
        omega
      let row := state.neighbours.val[index.val]'inArena
      have entry : state.neighbours.val[index.val]? = some row := List.getElem?_eq_getElem inArena
      by_cases blocked : state.owed_up_len.val = state.owed_up.val.length ∨ ¬ ArpFailureDue row now
      · obtain ⟨next, nextValue, native⟩ := fail_due_arp_skip state now index row entry
          (blocked.imp_left fun full => Nat.le_of_eq full.symm)
        obtain ⟨final, failed, run, rest⟩ := ih next state (by omega) (by omega) head size
        rw [native, run]
        exact ⟨final, failed, rfl, .skip entry blocked (by simpa only [nextValue] using rest)⟩
      · have due : ArpFailureDue row now := Classical.not_not.mp (fun notDue => blocked (Or.inr notDue))
        have room : state.owed_up_len.val < state.owed_up.val.length := by
          have notFull : state.owed_up_len.val ≠ state.owed_up.val.length := fun full => blocked (Or.inl full)
          omega
        obtain ⟨updated, next, fail_due_arp_step_post⟩ :=
          fail_due_arp_step state now index row entry due.1 due.2.1 due.2.2.1 due.2.2.2 head room
        have native := fail_due_arp_step_post.run
        have nextValue := fail_due_arp_step_post.next_eq
        have frame := fail_due_arp_step_post.frame
        have rows := fail_due_arp_step_post.rows
        have count := fail_due_arp_step_post.count
        have places := fail_due_arp_step_post.places
        have items := fail_due_arp_step_post.items
        have size : updated.neighbours.val.length = state.neighbours.val.length := by rw [rows, List.length_set]
        have updatedHead : updated.owed_up_start.val < updated.owed_up.val.length := by
          have startFrame : updated.owed_up_start = state.owed_up_start := by rw [frame]
          rw [startFrame, places]
          exact head
        obtain ⟨final, failed, run, rest⟩ :=
          ih next updated (by omega) (by omega) updatedHead (by omega)
        rw [native, run]
        exact ⟨final, row.address :: failed, rfl,
          .expire ⟨entry, due, room, frame, rows, count, places, items⟩ (by simpa only [nextValue] using rest)⟩
  exact scan s.neighbours.val.length 0#usize s rfl (by simp) start length

end LinkLayerState
