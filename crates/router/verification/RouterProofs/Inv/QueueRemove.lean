import RouterProofs.Inv.Queue
import RouterProofs.Effect.Queue.Remove
import RouterProofs.Effect.Queue.Free

/-! # `Queue::remove` preservation of `Queue.Valid`

Removing a waiting node `place` unlinks `place.at` from the waiting chain and
yields a detached slot that can either be returned via `Queue::give_back`
(`drop_packet`) or lent as `read_by_net` (`Router::receive`), preserving
`Queue.Valid` in both cases. None of these lemmas unfolds any translated
`queue.Queue.*` definition. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- A `place` pointing to a node of the waiting chain `xs`: either at the head
(`before` past the end, `xs = place.at :: suf`), or immediately after
`place.before` (`xs = pre ++ [place.before, place.at] ++ suf`). -/
inductive PlaceIn {MTU : Usize} (slots : List (memory.Slot MTU)) :
    List Nat → queue.Place → List Nat → Prop where
  | head {place : queue.Place} {suf : List Nat}
      (hbef : slots.length ≤ place.before.val) :
      PlaceIn slots (place.at.val :: suf) place suf
  | after {pre suf : List Nat} {place : queue.Place}
      (hbef : place.before.val < slots.length)
      (hlink : (slots[place.before.val]'hbef).next = place.at) :
      PlaceIn slots (pre ++ place.before.val :: place.at.val :: suf) place (pre ++ place.before.val :: suf)

/-- Unlinking the head node from a chain leaves the tail chain. -/
private theorem chain_tail {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {x : Nat} {suf : List Nat}
    (hc : Chain slots head (x :: suf)) :
    head.val = x ∧ ∃ hlt : head.val < slots.length,
      Chain slots (slots[head.val]'hlt).next suf := by
  cases hc with
  | cons hlt tail => exact ⟨rfl, hlt, tail⟩

/-- Replacing `slots[b].next` with `nxt` when `pre ++ b :: a :: suf` is a nodup
chain yields the chain `pre ++ b :: suf` (where `nxt = slots[a].next`). -/
private theorem chain_unlink_after {MTU : Usize} :
    ∀ {slots : List (memory.Slot MTU)} {head : Usize} {pre suf : List Nat} {b a : Usize}
      (hb : b.val < slots.length) (ha : a.val < slots.length),
      Chain slots head (pre ++ b.val :: a.val :: suf) →
      (pre ++ b.val :: a.val :: suf).Nodup →
      (slots[b.val]'hb).next = a →
      Chain (slots.set b.val { slots[b.val]'hb with next := (slots[a.val]'ha).next })
        head (pre ++ b.val :: suf)
  | slots, head, [], suf, b, a, hb, ha, hc, hnd, hlink => by
    simp only [List.nil_append] at hc hnd ⊢
    generalize hxs : b.val :: a.val :: suf = xs at hc
    cases hc with
    | nil _ => exact absurd hxs (List.cons_ne_nil _ _)
    | cons hlt htail =>
      obtain ⟨hb_eq, htail_eq⟩ := List.cons.inj hxs
      subst htail_eq
      have hnd1 := List.nodup_cons.mp hnd
      have hlink' : (slots[head.val]'hlt).next = a := by
        have : head = b := UScalar.eq_of_val_eq hb_eq.symm
        subst this
        exact hlink
      rw [hlink'] at htail
      generalize hys : a.val :: suf = ys at htail
      cases htail with
      | nil _ => exact absurd hys (List.cons_ne_nil _ _)
      | cons _ hsuf =>
        obtain ⟨_, hsuf_eq⟩ := List.cons.inj hys
        subst hsuf_eq
        have hb_nsuf : b.val ∉ suf := fun hm => hnd1.1 (List.mem_cons_of_mem _ hm)
        have hlt' : head.val < (slots.set b.val { slots[b.val]'hb with next := (slots[a.val]'ha).next }).length := by
          simpa only [List.length_set] using hlt
        have hlist : b.val :: suf = head.val :: suf := by rw [hb_eq]
        rw [hlist]
        refine .cons hlt' ?_
        have hget : (slots.set b.val { slots[b.val]'hb with next := (slots[a.val]'ha).next })[head.val]'hlt' =
            { slots[b.val]'hb with next := (slots[a.val]'ha).next } := by
          simp only [← hb_eq, List.getElem_set_self (by simpa only [List.length_set] using hb)]
        rw [hget]
        exact chain_set_of_not_mem hsuf hb_nsuf
  | slots, head, p :: rest, suf, b, a, hb, ha, hc, hnd, hlink => by
    simp only [List.cons_append] at hc hnd ⊢
    cases hc with
    | cons hlt htail =>
      have hnd1 := List.nodup_cons.mp hnd
      have hne : b.val ≠ head.val := fun eq => hnd1.1 (by simp [eq])
      have hlt' : head.val < (slots.set b.val { slots[b.val]'hb with next := (slots[a.val]'ha).next }).length := by
        simpa only [List.length_set] using hlt
      refine .cons hlt' ?_
      have hget : (slots.set b.val { slots[b.val]'hb with next := (slots[a.val]'ha).next })[head.val]'hlt' =
          slots[head.val]'hlt :=
        List.getElem_set_ne hne hlt'
      rw [hget]
      exact chain_unlink_after hb ha htail hnd1.2 hlink

/-- `LastOf` after unlinking `a` from `pre ++ b :: a :: suf`. -/
private theorem lastOf_unlink_after {len : Nat} {last b a : Usize} {pre suf : List Nat}
    (hb : b.val < len) (hlast : LastOf len last (pre ++ b.val :: a.val :: suf))
    (hnd : (pre ++ b.val :: a.val :: suf).Nodup) :
    LastOf len (if last = a then b else last) (pre ++ b.val :: suf) := by
  have hne_whole : pre ++ b.val :: a.val :: suf ≠ [] := by
    cases pre <;> simp
  have hlast_pair : last.val < len ∧ (pre ++ b.val :: a.val :: suf).getLast? = some last.val := by
    cases hxs : pre ++ b.val :: a.val :: suf with
    | nil => exact absurd hxs hne_whole
    | cons _ _ =>
      have h := hlast
      simp only [LastOf, hxs] at h
      exact h
  cases suf with
  | nil =>
    have hgetLast : (pre ++ b.val :: a.val :: []).getLast? = some a.val := by
      have : pre ++ b.val :: a.val :: [] = (pre ++ [b.val]) ++ [a.val] := by simp [List.append_assoc]
      rw [this, List.getLast?_concat]
    have heq_val : last.val = a.val := Option.some.inj (hlast_pair.2.symm.trans hgetLast)
    have heq : last = a := UScalar.eq_of_val_eq heq_val
    simp only [heq, ↓reduceIte]
    cases hnew : pre ++ [b.val] with
    | nil => exact absurd hnew (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | cons _ _ =>
      refine ⟨hb, ?_⟩
      rw [← hnew, List.getLast?_concat]
  | cons s ss =>
    have hgetLast : (pre ++ b.val :: a.val :: s :: ss).getLast? = (s :: ss).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp only [List.getLast?_cons_cons]
    have hgetLast' : (pre ++ b.val :: s :: ss).getLast? = (s :: ss).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp only [List.getLast?_cons_cons]
    have hlast_mem : last.val ∈ s :: ss :=
      List.mem_of_getLast? (hgetLast.symm.trans hlast_pair.2)
    have ha_nmem : a.val ∉ s :: ss := by
      have h1 := (List.nodup_append.mp hnd).2.1
      have h2 := List.nodup_cons.mp h1
      exact (List.nodup_cons.mp h2.2).1
    have hne : last ≠ a := fun eq => ha_nmem (eq ▸ hlast_mem)
    simp only [hne, ↓reduceIte]
    cases hnew : pre ++ b.val :: s :: ss with
    | nil => cases pre <;> simp at hnew
    | cons _ _ =>
      refine ⟨hlast_pair.1, ?_⟩
      rw [← hnew, hgetLast', ← hgetLast, hlast_pair.2]

/-- Core unlinking result for `Queue::remove`: returns the next place and `q'`
with `place.at` cleanly detached from `waiting'`. -/
theorem remove_valid_detached {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (read : Option Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) (place : queue.Place) (waiting' : List Nat)
    (hpin : PlaceIn (slotsIn q.slots) waiting place waiting') :
    ∃ (out : Option queue.Place) (q' : queue.Queue P),
      queue.Queue.remove room q place = ok (out, q') ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      place.at.val < (slotsIn q'.slots).length ∧
      Chain (slotsIn q'.slots) q'.first waiting' ∧
      LastOf (slotsIn q'.slots).length q'.last waiting' ∧
      Chain (slotsIn q'.slots) q'.free free ∧
      waiting'.Nodup ∧
      (∀ i ∈ waiting', i ∉ free) ∧
      place.at.val ∉ waiting' ∧
      place.at.val ∉ free ∧
      place.at.val ≠ q'.at_hand.val ∧
      q'.at_hand = q.at_hand ∧
      (∀ i ∈ waiting', i ∈ waiting) := by
  have hat_mem : place.at.val ∈ waiting := by
    cases hpin with
    | head _ => exact List.mem_cons_self ..
    | after _ _ => simp
  have hat_lt : place.at.val < (slotsIn q.slots).length :=
    chain_lt hv.wait_chain place.at.val hat_mem
  have hat_nfree : place.at.val ∉ free := hv.disjoint_wf place.at.val hat_mem
  have hat_ne_ah : place.at.val ≠ q.at_hand.val := fun eq =>
    hv.at_hand_not_wait (eq ▸ hat_mem)
  obtain ⟨out, q', hrem, _, hfree', hah', hlast', hlt_bef, hge_bef⟩ :=
    remove_spec hRoom q place hat_lt
  cases hpin with
  | head hbef =>
    obtain ⟨hfirst', hslots'⟩ := hge_bef hbef
    have hlen' : (slotsIn q'.slots).length = (slotsIn q.slots).length := by rw [hslots']
    obtain ⟨hfh, hlt_h, htail⟩ := chain_tail hv.wait_chain
    have hnd_cons := List.nodup_cons.mp hv.wait_nodup
    have hwait_chain' : Chain (slotsIn q'.slots) q'.first waiting' := by
      have hfirst_eq : q.first = place.at := UScalar.eq_of_val_eq hfh
      rw [hslots', hfirst']
      simpa only [hfirst_eq] using htail
    have hlast_ok' : LastOf (slotsIn q'.slots).length q'.last waiting' := by
      rw [hlen', hlast']
      have hwl := hv.wait_last
      have hnd_at := hnd_cons.1
      cases waiting' with
      | nil =>
        simp only [LastOf, List.getLast?_singleton, Option.some.injEq] at hwl
        have heq : q.last = place.at := UScalar.eq_of_val_eq hwl.2.symm
        simp only [heq, ↓reduceIte, LastOf]
        exact hbef
      | cons s ss =>
        simp only [LastOf, List.getLast?_cons_cons] at hwl
        have hlast_mem : q.last.val ∈ s :: ss := List.mem_of_getLast? hwl.2
        have hne : q.last ≠ place.at := fun eq => hnd_at (eq ▸ hlast_mem)
        simp only [hne, ↓reduceIte, LastOf]
        exact hwl
    refine ⟨out, q', hrem, hlen', by rw [hlen']; exact hat_lt, hwait_chain', hlast_ok',
      by rw [hslots', hfree']; exact hv.free_chain, hnd_cons.2,
      fun i hi => hv.disjoint_wf i (List.mem_cons_of_mem _ hi),
      hnd_cons.1, hat_nfree, by rw [hah']; exact hat_ne_ah, hah',
      fun i hi => List.mem_cons_of_mem _ hi⟩
  | @after pre suf _ hbef hlink =>
    obtain ⟨hfirst', hslots'⟩ := hlt_bef hbef
    have hlen' : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
      rw [hslots', List.length_set]
    have hbef_mem : place.before.val ∈ pre ++ place.before.val :: place.at.val :: suf := by simp
    have hbef_nfree : place.before.val ∉ free := hv.disjoint_wf place.before.val hbef_mem
    have hwait_chain' : Chain (slotsIn q'.slots) q'.first (pre ++ place.before.val :: suf) := by
      rw [hslots', hfirst']
      exact chain_unlink_after hbef hat_lt hv.wait_chain hv.wait_nodup hlink
    have hlast_ok' : LastOf (slotsIn q'.slots).length q'.last (pre ++ place.before.val :: suf) := by
      rw [hlen', hlast']
      exact lastOf_unlink_after hbef hv.wait_last hv.wait_nodup
    have hfree_chain' : Chain (slotsIn q'.slots) q'.free free := by
      rw [hslots', hfree']
      exact chain_set_of_not_mem hv.free_chain hbef_nfree
    have hsub : ∀ i ∈ pre ++ place.before.val :: suf,
        i ∈ pre ++ place.before.val :: place.at.val :: suf := by
      intro i hi
      simp only [List.mem_append, List.mem_cons] at hi ⊢
      rcases hi with hp | rfl | hs
      · exact Or.inl hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hs))
    have hnd_split := List.nodup_append.mp hv.wait_nodup
    have hnd_b := List.nodup_cons.mp hnd_split.2.1
    have hnd_a := List.nodup_cons.mp hnd_b.2
    have hnd' : (pre ++ place.before.val :: suf).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_split.1, List.nodup_cons.mpr ⟨fun hm => hnd_b.1 (List.mem_cons_of_mem _ hm), hnd_a.2⟩, ?_⟩
      intro x hx y hy
      exact hnd_split.2.2 x hx y (by
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hs
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
    have hat_nmem' : place.at.val ∉ pre ++ place.before.val :: suf := by
      intro hm
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | eq | hs
      · exact hnd_split.2.2 place.at.val hp place.at.val (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
      · exact hnd_b.1 (eq ▸ List.mem_cons_self ..)
      · exact hnd_a.1 hs
    refine ⟨out, q', hrem, hlen', by rw [hlen']; exact hat_lt, hwait_chain', hlast_ok',
      hfree_chain', hnd', fun i hi => hv.disjoint_wf i (hsub i hi),
      hat_nmem', hat_nfree, by rw [hah']; exact hat_ne_ah, hah', hsub⟩

/-- `Queue::remove` followed by `Queue::give_back` (`drop_packet`) preserves
`Queue.Valid`. -/
theorem valid_remove_give_back {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (read : Option Usize)
    {waiting free : List Nat}
    (hv : Valid slotsIn q read waiting free) (place : queue.Place) (waiting' : List Nat)
    (hpin : PlaceIn (slotsIn q.slots) waiting place waiting') :
    ∃ (out : Option queue.Place) (q1 q2 : queue.Queue P),
      queue.Queue.remove room q place = ok (out, q1) ∧
      queue.Queue.give_back room q1 place.at = ok q2 ∧
      (slotsIn q2.slots).length = (slotsIn q.slots).length ∧
      Valid slotsIn q2 read waiting' (place.at.val :: free) := by
  obtain ⟨out, q1, hrem, hlen1, hat_lt1, hwc1, hwl1, hfc1, hnd1, hdisj1,
    hat_nw1, hat_nf1, hat_nah1, hah1, hsub1⟩ :=
    remove_valid_detached hRoom q read hv place waiting' hpin
  obtain ⟨q2, hgb, hslots2, hfirst2, hlast2, hfree2, hah2⟩ := give_back_spec hRoom q1 place.at hat_lt1
  have hlen2 : (slotsIn q2.slots).length = (slotsIn q.slots).length := by
    rw [hslots2, List.length_set, hlen1]
  have hat_lt2 : place.at.val < (slotsIn q2.slots).length := by rw [hlen2, ← hlen1]; exact hat_lt1
  have hat_mem : place.at.val ∈ waiting := by
    cases hpin with
    | head _ => exact List.mem_cons_self ..
    | after _ _ => simp
  have hfc2 : Chain (slotsIn q2.slots) q2.free (place.at.val :: free) := by
    rw [hfree2]
    refine .cons hat_lt2 ?_
    have hget : ((slotsIn q2.slots)[place.at.val]'hat_lt2).next = q1.free := by
      simp only [hslots2, List.getElem_set_self (by simpa only [List.length_set] using hat_lt1)]
    rw [hget, hslots2]
    exact chain_set_of_not_mem hfc1 hat_nf1
  refine ⟨out, q1, q2, hrem, hgb, hlen2,
    { len_ge_two := by rw [hlen2]; exact hv.len_ge_two
      at_hand_lt := by rw [hah2, hah1, hlen2]; exact hv.at_hand_lt
      wait_chain := by rw [hslots2, hfirst2]; exact chain_set_of_not_mem hwc1 hat_nw1
      wait_last := by rw [hlast2, hlen2, ← hlen1]; exact hwl1
      free_chain := hfc2
      wait_nodup := hnd1
      free_nodup := List.nodup_cons.mpr ⟨hat_nf1, hv.free_nodup⟩
      disjoint_wf := fun i hi hm => by
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hf
        · exact hat_nw1 hi
        · exact hdisj1 i hi hf
      at_hand_not_wait := fun hm => hv.at_hand_not_wait (hsub1 _ (by rw [← hah1, ← hah2]; exact hm))
      at_hand_not_free := fun hm => by
        rw [hah2] at hm
        simp only [List.mem_cons] at hm
        rcases hm with eq | hf
        · exact hat_nah1 eq.symm
        · exact hv.at_hand_not_free (hah1 ▸ hf)
      read_lt := fun r hr => by rw [hlen2]; exact hv.read_lt r hr
      read_not_wait := fun r hr hm => hv.read_not_wait r hr (hsub1 _ hm)
      read_not_free := fun r hr hm => by
        simp only [List.mem_cons] at hm
        rcases hm with eq | hf
        · exact hv.read_not_wait r hr (eq ▸ hat_mem)
        · exact hv.read_not_free r hr hf
      read_ne_at_hand := fun r hr => by rw [hah2, hah1]; exact hv.read_ne_at_hand r hr }⟩

/-- `Queue::remove` when `read_by_net = none` (`Router::receive`) yields
`Valid slotsIn q' (some place.at)`. -/
theorem valid_remove_to_read {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P)
    {waiting free : List Nat}
    (hv : Valid slotsIn q none waiting free) (place : queue.Place) (waiting' : List Nat)
    (hpin : PlaceIn (slotsIn q.slots) waiting place waiting') :
    ∃ (out : Option queue.Place) (q' : queue.Queue P),
      queue.Queue.remove room q place = ok (out, q') ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      Valid slotsIn q' (some place.at) waiting' free := by
  obtain ⟨out, q', hrem, hlen', hat_lt', hwc', hwl', hfc', hnd', hdisj',
    hat_nw', hat_nf', hat_nah', hah', hsub'⟩ :=
    remove_valid_detached hRoom q none hv place waiting' hpin
  refine ⟨out, q', hrem, hlen',
    { len_ge_two := by rw [hlen']; exact hv.len_ge_two
      at_hand_lt := by rw [hah', hlen']; exact hv.at_hand_lt
      wait_chain := hwc'
      wait_last := hwl'
      free_chain := hfc'
      wait_nodup := hnd'
      free_nodup := hv.free_nodup
      disjoint_wf := hdisj'
      at_hand_not_wait := fun hm => hv.at_hand_not_wait (hsub' _ (hah' ▸ hm))
      at_hand_not_free := by rw [hah']; exact hv.at_hand_not_free
      read_lt := fun r hr => by cases hr; exact hat_lt'
      read_not_wait := fun r hr => by cases hr; exact hat_nw'
      read_not_free := fun r hr => by cases hr; exact hat_nf'
      read_ne_at_hand := fun r hr => by cases hr; exact hat_nah' }⟩

end RouterProofs.Queue
