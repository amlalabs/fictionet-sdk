import RouterProofs.Effect.Router.IndexFrameTable
import RouterProofs.Contained.Top.Moves
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Inv.Queue
import RouterProofs.Inv.QueuePreserve
import RouterProofs.Inv.QueueRemove
import RouterProofs.Effect.Queue.New
import RouterProofs.Effect.Queue.First
import RouterProofs.Effect.Queue.After
import RouterProofs.Effect.Queue.Len
import RouterProofs.Effect.Memory.Slot
import RouterProofs.Effect.View.Of
import RouterProofs.Effect.Table.Waiting
import RouterProofs.Effect.Table.Count
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Router.Simple
import RouterProofs.Effect.Router.QueueLoops

/-! # Relating `queue.Queue` to `RouterAccept.View.held`

Connects the intrusive waiting chain of `queue.Queue Slots` (under `Queue.Valid`)
to `v.held : List Kept`, provides preservation lemmas for queue operations and
`view.Packet.of`, and proves `Moves` refinement for `drop_for`, `set_rule`, and
`drop_changed`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## Slot-to-`Kept` projection and `QueueViewRel` -/

section SlotHelpers

variable {MTU : Usize}

/-- Valid packet bytes stored in a slot. -/
def slotOctets (s : memory.Slot MTU) : Octets := s.octets.val.take s.len.val

/-- Abstract `Kept` packet corresponding to a waiting slot with silent proposition `silent`. -/
def slotKept (s : memory.Slot MTU) (silent : Prop) : Kept :=
  ⟨s.origin, s.held.is_made, s.time, slotOctets s,
    .waits (Packets.addrOctets s.held.stop) s.held.found s.held.hop s.held.sent.val s.held.is_asked, silent⟩

/-- Two slots agree on every packet/metadata field (everything except `next`). -/
structure SlotMetaEq (s0 s1 : memory.Slot MTU) : Prop where
  octets : s1.octets = s0.octets
  len : s1.len = s0.len
  origin : s1.origin = s0.origin
  time : s1.time = s0.time
  is_silent : s1.is_silent = s0.is_silent
  held : s1.held = s0.held

theorem slotMetaEq_refl (s : memory.Slot MTU) : SlotMetaEq s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem slotMetaEq_trans {s0 s1 s2 : memory.Slot MTU}
    (h1 : SlotMetaEq s0 s1) (h2 : SlotMetaEq s1 s2) : SlotMetaEq s0 s2 :=
  ⟨h2.octets.trans h1.octets, h2.len.trans h1.len, h2.origin.trans h1.origin,
   h2.time.trans h1.time, h2.is_silent.trans h1.is_silent, h2.held.trans h1.held⟩

theorem slotKept_of_metaEq {s0 s1 : memory.Slot MTU} {S : Prop}
    (h : SlotMetaEq s0 s1) : slotKept s1 S = slotKept s0 S := by
  simp only [slotKept, slotOctets, h.octets, h.len, h.origin, h.time, h.held]

private theorem slotMetaEq_set_next (slots : List (memory.Slot MTU))
    (k : Nat) (hk : k < slots.length) (nxt : Usize)
    (i : Nat) (hi1 : i < (slots.set k { slots[k]'hk with next := nxt }).length) (hi0 : i < slots.length) :
    SlotMetaEq (slots[i]'hi0) ((slots.set k { slots[k]'hk with next := nxt })[i]'hi1) := by
  by_cases heq : k = i
  · subst heq; simp only [List.getElem_set_self hi1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [List.getElem_set_ne heq]; exact slotMetaEq_refl _

/-- `Kept` extracted from slot index `i` of `slots`. -/
def slotAtKept (slots : List (memory.Slot MTU)) (silents : Nat → Prop) (i : Nat) : Kept :=
  match slots[i]? with | some s => slotKept s (silents i) | none => ⟨.Host, false, ⟨0#u64⟩, [], .came, False⟩

/-- Abstract `held` list induced by a waiting index chain `waiting`. -/
def heldOfChain (slots : List (memory.Slot MTU)) (silents : Nat → Prop) (waiting : List Nat) : List Kept :=
  waiting.map (slotAtKept slots silents)

theorem slotAtKept_of_lt {slots : List (memory.Slot MTU)} {silents : Nat → Prop} {i : Nat} (hi : i < slots.length) :
    slotAtKept slots silents i = slotKept (slots[i]'hi) (silents i) := by
  simp only [slotAtKept, List.getElem?_eq_getElem hi]

theorem heldOfChain_congr {slots1 slots2 : List (memory.Slot MTU)} {sil1 sil2 : Nat → Prop} {xs : List Nat}
    (hslots : ∀ i ∈ xs, slots1[i]? = slots2[i]?) (hsil : ∀ i ∈ xs, sil1 i = sil2 i) :
    heldOfChain slots1 sil1 xs = heldOfChain slots2 sil2 xs := by
  unfold heldOfChain; apply List.map_congr_left; intro i hi; simp only [slotAtKept, hslots i hi, hsil i hi]

theorem heldOfChain_set_of_not_mem {slots : List (memory.Slot MTU)} {silents : Nat → Prop} {xs : List Nat}
    {k : Nat} {v : memory.Slot MTU} (hk : k ∉ xs) :
    heldOfChain (slots.set k v) silents xs = heldOfChain slots silents xs :=
  heldOfChain_congr (fun _ hi => List.getElem?_set_ne (by rintro rfl; exact hk hi)) (fun _ _ => rfl)

end SlotHelpers

/-- Full structural and content relation between `queue.Queue` and `v.held`. -/
structure QueueViewRel {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU))
    (q : queue.Queue Slots) (readByNet : Option Usize)
    (waiting free : List Nat) (silents : Nat → Prop) (held : List Kept) : Prop where
  valid : Queue.Valid slotsIn q readByNet waiting free
  len_le : ∀ i ∈ waiting, (hi : i < (slotsIn q.slots).length) → ((slotsIn q.slots)[i]'hi).len.val ≤ MTU.val
  silent_imp : ∀ i ∈ waiting, (hi : i < (slotsIn q.slots).length) →
    silents i → ((slotsIn q.slots)[i]'hi).is_silent = true
  held_eq : held = heldOfChain (slotsIn q.slots) silents waiting

private theorem queueViewRel_of_meta {Slots : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} {q q' : queue.Queue Slots} {read read' : Option Usize}
    {waiting waiting' free free' : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read waiting free silents held)
    (hv' : Queue.Valid slotsIn q' read' waiting' free')
    (hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length)
    (hsub : ∀ i ∈ waiting', i ∈ waiting)
    (hmeta : ∀ i ∈ waiting', ∀ (hi' : i < (slotsIn q'.slots).length) (hi0 : i < (slotsIn q.slots).length),
      SlotMetaEq ((slotsIn q.slots)[i]'hi0) ((slotsIn q'.slots)[i]'hi')) :
    QueueViewRel slotsIn q' read' waiting' free' silents (heldOfChain (slotsIn q.slots) silents waiting') :=
  { valid := hv'
    len_le := fun i hi hilt => by rw [(hmeta i hi hilt (hlen ▸ hilt)).len]; exact hr.len_le i (hsub i hi) (hlen ▸ hilt)
    silent_imp := fun i hi hilt hsil => by
      rw [(hmeta i hi hilt (hlen ▸ hilt)).is_silent]; exact hr.silent_imp i (hsub i hi) (hlen ▸ hilt) hsil
    held_eq := by
      unfold heldOfChain; apply List.map_congr_left; intro i hi
      have hi0 := Queue.chain_lt hr.valid.wait_chain i (hsub i hi)
      rw [slotAtKept_of_lt hi0, slotAtKept_of_lt (hlen.symm ▸ hi0)]
      exact (slotKept_of_metaEq (hmeta i hi (hlen.symm ▸ hi0) hi0)).symm }

/-! ## Preservation lemmas for `Queue` operations -/

section QueueOps

variable {Slots : Type} {MTU : Usize}
  {slotRoom : room.Room Slots (memory.Slot MTU)}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hRoom : Keeps slotRoom slotsIn)

include hRoom

/-- `Queue.new` establishes `QueueViewRel` with an empty waiting chain and `held = []`. -/
theorem queueViewRel_new (slots : Slots) (hlen : 2 ≤ (slotsIn slots).length) :
    ∃ (q : queue.Queue Slots) (free : List Nat),
      queue.Queue.new slotRoom slots = ok q ∧
      (slotsIn q.slots).length = (slotsIn slots).length ∧
      QueueViewRel slotsIn q none [] free (fun _ => False) [] := by
  obtain ⟨q, free, hnew, hqlen, hv⟩ := Queue.new_spec hRoom slots hlen
  exact ⟨q, free, hnew, hqlen,
    { valid := hv, len_le := (fun _ h => nomatch h), silent_imp := (fun _ h => nomatch h), held_eq := rfl }⟩

/-- Mutating the `at_hand` slot preserves `QueueViewRel` with the exact same `held`. -/
theorem queueViewRel_at_hand_mut (q : queue.Queue Slots) (read : Option Usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read waiting free silents held) :
    ∃ back : memory.Slot MTU → queue.Queue Slots,
      queue.Queue.at_hand_mut slotRoom q = ok ((slotsIn q.slots)[q.at_hand.val]'hr.valid.at_hand_lt, back) ∧
      ∀ v : memory.Slot MTU,
        slotsIn (back v).slots = (slotsIn q.slots).set q.at_hand.val v ∧
        QueueViewRel slotsIn (back v) read waiting free silents held := by
  obtain ⟨back, hrun, hback⟩ := Queue.valid_at_hand_mut hRoom q read hr.valid
  refine ⟨back, hrun, fun v => ?_⟩
  obtain ⟨hslots, hv'⟩ := hback v
  refine ⟨hslots, hr.held_eq ▸ queueViewRel_of_meta hr hv' (by rw [hslots, List.length_set]) (fun _ h => h) ?_⟩
  intro i hi _ _
  have hne : q.at_hand.val ≠ i := fun eq => hr.valid.at_hand_not_wait (eq ▸ hi)
  simp only [hslots, List.getElem_set_ne hne]
  exact slotMetaEq_refl _

/-- Returning the `read_by_net` slot via `Queue.give_back` preserves `QueueViewRel` and `at_hand`. -/
theorem queueViewRel_free_read (q : queue.Queue Slots) (r : Usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q (some r) waiting free silents held) :
    ∃ q' : queue.Queue Slots,
      queue.Queue.give_back slotRoom q r = ok q' ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      q'.at_hand = q.at_hand ∧
      (∀ i, i ≠ r.val → (slotsIn q'.slots)[i]? = (slotsIn q.slots)[i]?) ∧
      QueueViewRel slotsIn q' none waiting (r.val :: free) silents held := by
  have hr_lt : r.val < (slotsIn q.slots).length := hr.valid.read_lt r rfl
  have hr_nw : r.val ∉ waiting := hr.valid.read_not_wait r rfl
  obtain ⟨q', hgb, hlen, hv'⟩ := Queue.valid_free_read hRoom q r hr.valid
  obtain ⟨q0, hgb0, hslots, _, _, _, hah⟩ := Queue.give_back_spec hRoom q r hr_lt
  obtain rfl := Library.ok_inj (hgb.symm.trans hgb0)
  refine ⟨q', hgb, hlen, hah, fun i hne => by rw [hslots, List.getElem?_set_ne (Ne.symm hne)],
    hr.held_eq ▸ queueViewRel_of_meta hr hv' hlen (fun _ h => h) ?_⟩
  intro i hi _ _
  have hne : r.val ≠ i := fun eq => hr_nw (eq ▸ hi)
  simp only [hslots, List.getElem_set_ne hne]
  exact slotMetaEq_refl _

/-- `Queue.take_free` followed by `Queue.append` appends the `at_hand` slot onto `held`. -/
theorem queueViewRel_take_free_append (q : queue.Queue Slots) (read : Option Usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read waiting free silents held) (S : Prop)
    (hlen_ah : ((slotsIn q.slots)[q.at_hand.val]'hr.valid.at_hand_lt).len.val ≤ MTU.val)
    (hsil_ah : S → ((slotsIn q.slots)[q.at_hand.val]'hr.valid.at_hand_lt).is_silent = true) :
    ∃ (out : Option Usize) (q1 : queue.Queue Slots),
      queue.Queue.take_free slotRoom q = ok (out, q1) ∧
      (out = none → q1 = q ∧ QueueViewRel slotsIn q1 read waiting free silents held) ∧
      (∀ at_, out = some at_ →
        ∃ (q2 : queue.Queue Slots) (freeRest : List Nat),
          queue.Queue.append slotRoom q1 at_ = ok q2 ∧
          (slotsIn q2.slots).length = (slotsIn q.slots).length ∧
          QueueViewRel slotsIn q2 read (waiting ++ [q.at_hand.val]) freeRest
            (Function.update silents q.at_hand.val S)
            (held ++ [slotKept ((slotsIn q.slots)[q.at_hand.val]'hr.valid.at_hand_lt) S])) := by
  obtain ⟨out, q1, htf, hnone, hsome⟩ := Queue.valid_take_free_append hRoom q read hr.valid
  obtain ⟨out0, q10, htf0, hnone0, hsome0⟩ := Queue.take_free_spec hRoom q
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (htf.symm.trans htf0)
  refine ⟨out, q1, htf, fun ho => let ⟨hq1, _⟩ := hnone ho; ⟨hq1, hq1 ▸ hr⟩, fun at_ ho => ?_⟩
  obtain ⟨q2, freeRest, happ, hlen2, hv2⟩ := hsome at_ ho
  have hlt_free : q.free.val < (slotsIn q.slots).length := by
    by_contra hge; obtain ⟨hn, _⟩ := hnone0 (by omega); rw [ho] at hn; cases hn
  obtain ⟨_, hq1_eq⟩ := hsome0 hlt_free
  have hq1_s : slotsIn q1.slots = slotsIn q.slots := by rw [hq1_eq]
  have hq1_a : q1.at_hand = q.at_hand := by rw [hq1_eq]
  have hq1_l : q1.last = q.last := by rw [hq1_eq]
  obtain ⟨q20, happ0, _, _, _, hlt_last, hge_last⟩ :=
    Queue.append_spec hRoom q1 at_ (by rw [hq1_a, hq1_s]; exact hr.valid.at_hand_lt)
  obtain rfl := Library.ok_inj (happ.symm.trans happ0)
  have hmeta : ∀ i (hi1 : i < (slotsIn q2.slots).length) (hi0 : i < (slotsIn q.slots).length),
      SlotMetaEq ((slotsIn q.slots)[i]'hi0) ((slotsIn q2.slots)[i]'hi1) := fun i hi1 hi0 => by
    let base := (slotsIn q.slots).set q.at_hand.val
      { (slotsIn q.slots)[q.at_hand.val]'hr.valid.at_hand_lt with next := queue.END }
    have hbase := slotMetaEq_set_next (slotsIn q.slots) q.at_hand.val hr.valid.at_hand_lt queue.END i
      (by simp; exact hi0) hi0
    by_cases hl : q1.last.val < (slotsIn q1.slots).length
    · obtain ⟨_, hslots2⟩ := hlt_last hl
      exact slotMetaEq_trans hbase (by
        simpa only [hslots2, hq1_s, hq1_a, hq1_l, base] using slotMetaEq_set_next base q.last.val
          (by simp [base, ← hq1_l, ← hq1_s]; exact hl) q.at_hand i
          (by simpa only [hslots2, hq1_s, hq1_a, hq1_l, base] using hi1) (by simp [base]; exact hi0))
    · obtain ⟨_, hslots2⟩ := hge_last (by omega)
      simpa only [hslots2, hq1_s, hq1_a, base] using hbase
  refine ⟨q2, freeRest, happ, hlen2,
    { valid := hv2
      len_le := fun i hi hilt => by
        rw [(hmeta i hilt (hlen2 ▸ hilt)).len]; simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with hw | rfl; exact hr.len_le i hw (hlen2 ▸ hilt); exact hlen_ah
      silent_imp := fun i hi hilt hsil => by
        rw [(hmeta i hilt (hlen2 ▸ hilt)).is_silent]; simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with hw | rfl
        · rw [Function.update_of_ne (by rintro rfl; exact hr.valid.at_hand_not_wait hw)] at hsil
          exact hr.silent_imp i hw (hlen2 ▸ hilt) hsil
        · rw [Function.update_self] at hsil; exact hsil_ah hsil
      held_eq := by
        unfold heldOfChain; rw [List.map_append, List.map_singleton]
        refine congrArg₂ List.append (hr.held_eq.trans ?_) (congrArg List.singleton ?_)
        · unfold heldOfChain; apply List.map_congr_left; intro i hi
          have hi0 := Queue.chain_lt hr.valid.wait_chain i hi
          rw [slotAtKept_of_lt hi0, slotAtKept_of_lt (hlen2.symm ▸ hi0),
            Function.update_of_ne (by rintro rfl; exact hr.valid.at_hand_not_wait hi)]
          exact (slotKept_of_metaEq (hmeta i (hlen2.symm ▸ hi0) hi0)).symm
        · rw [slotAtKept_of_lt (hlen2.symm ▸ hr.valid.at_hand_lt), Function.update_self]
          exact (slotKept_of_metaEq (hmeta q.at_hand.val (hlen2.symm ▸ hr.valid.at_hand_lt) hr.valid.at_hand_lt)).symm }⟩

omit hRoom in
private theorem queueViewRel_set_held
    {q q' : queue.Queue Slots} {read : Option Usize}
    {waiting free : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read waiting free silents held)
    (hv' : Queue.Valid slotsIn q' read waiting free)
    {at_ : Usize} (hat : at_.val < (slotsIn q.slots).length) {h' : memory.Held}
    (hslots : slotsIn q'.slots = (slotsIn q.slots).set at_.val { (slotsIn q.slots)[at_.val]'hat with held := h' }) :
    QueueViewRel slotsIn q' read waiting free silents (heldOfChain (slotsIn q'.slots) silents waiting) :=
  { valid := hv'
    len_le := fun i hi hilt => by
      have hi0 : i < (slotsIn q.slots).length := by rw [hslots, List.length_set] at hilt; exact hilt
      by_cases heq : at_.val = i
      · subst heq; simp only [hslots, List.getElem_set_self (by simpa [List.length_set] using hi0)]; exact hr.len_le _ hi hi0
      · simp only [hslots, List.getElem_set_ne heq]; exact hr.len_le i hi hi0
    silent_imp := fun i hi hilt hsil => by
      have hi0 : i < (slotsIn q.slots).length := by rw [hslots, List.length_set] at hilt; exact hilt
      by_cases heq : at_.val = i
      · subst heq; simp only [hslots, List.getElem_set_self (by simpa [List.length_set] using hi0)]; exact hr.silent_imp _ hi hi0 hsil
      · simp only [hslots, List.getElem_set_ne heq]; exact hr.silent_imp i hi hi0 hsil
    held_eq := rfl }

/-- `Queue.has_sent` updates `gone` of slot `at_`, preserving `QueueViewRel`. -/
theorem queueViewRel_has_sent (q : queue.Queue Slots) (read : Option Usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read waiting free silents held) (at_ sent : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue Slots, queue.Queue.has_sent slotRoom q at_ sent = ok q' ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      QueueViewRel slotsIn q' read waiting free silents (heldOfChain (slotsIn q'.slots) silents waiting) := by
  obtain ⟨q', hrun, hlen, hv'⟩ := Queue.valid_has_sent hRoom q read hr.valid at_ sent hat
  obtain ⟨q0, hrun0, hslots, _, _, _, _⟩ := Queue.has_sent_spec hRoom q at_ sent hat
  obtain rfl := Library.ok_inj (hrun.symm.trans hrun0)
  exact ⟨q', hrun, hlen, queueViewRel_set_held hr hv' hat hslots⟩

/-- `Queue.is_asked` sets `asked := true` on slot `at_`, preserving `QueueViewRel`. -/
theorem queueViewRel_is_asked (q : queue.Queue Slots) (read : Option Usize)
    {waiting free : List Nat} {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read waiting free silents held) (at_ : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue Slots, queue.Queue.is_asked slotRoom q at_ = ok q' ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      QueueViewRel slotsIn q' read waiting free silents (heldOfChain (slotsIn q'.slots) silents waiting) := by
  obtain ⟨q', hrun, hlen, hv'⟩ := Queue.valid_is_asked hRoom q read hr.valid at_ hat
  obtain ⟨q0, hrun0, hslots, _, _, _, _⟩ := Queue.is_asked_spec hRoom q at_ hat
  obtain rfl := Library.ok_inj (hrun.symm.trans hrun0)
  exact ⟨q', hrun, hlen, queueViewRel_set_held hr hv' hat hslots⟩

end QueueOps

/-! ## Walk cursor for queue-walking loops -/

/-- A walk cursor positioned at the split `waiting = pre ++ suf`. -/
inductive WalkCursor {MTU : Usize} (slots : List (memory.Slot MTU)) :
    List Nat → List Nat → Option queue.Place → Prop where
  | done {pre : List Nat} : WalkCursor slots pre [] none
  | head {a : Usize} {suf : List Nat} (hbef : slots.length ≤ queue.END.val) :
      WalkCursor slots [] (a.val :: suf) (some ⟨queue.END, a⟩)
  | mid {pre suf : List Nat} {b a : Usize}
      (hb : b.val < slots.length) (hlink : (slots[b.val]'hb).next = a) :
      WalkCursor slots (pre ++ [b.val]) (a.val :: suf) (some ⟨b, a⟩)

/-- A non-`none` `WalkCursor` gives `Queue.PlaceIn` for `Queue.remove`. -/
theorem walkCursor_placeIn {MTU : Usize} {slots : List (memory.Slot MTU)}
    {pre suf : List Nat} {place : queue.Place} {a : Nat}
    (hw : WalkCursor slots pre (a :: suf) (some place)) :
    a = place.at.val ∧ Queue.PlaceIn slots (pre ++ a :: suf) place (pre ++ suf) := by
  cases hw with
  | @head a' _ hbef => exact ⟨rfl, Queue.PlaceIn.head (place := ⟨queue.END, a'⟩) hbef⟩
  | @mid pre0 _ b a' hb hlink =>
    exact ⟨rfl, by
      simpa only [List.append_assoc, List.singleton_append] using
        (Queue.PlaceIn.after (pre := pre0) (suf := suf) (place := ⟨b, a'⟩) hb hlink)⟩

private theorem chain_suffix_after {MTU : Usize} {slots : List (memory.Slot MTU)}
    {a : Nat} {suf : List Nat} (hat : a < slots.length) :
    ∀ {head : Usize} {p : List Nat},
      Queue.Chain slots head (p ++ a :: suf) → Queue.Chain slots (slots[a]'hat).next suf
  | _, [], hc => by
    simp only [List.nil_append] at hc
    cases hc with | cons _ tail => exact tail
  | _, _ :: _, hc => by
    simp only [List.cons_append] at hc
    cases hc with | cons _ tail => exact chain_suffix_after hat tail

private theorem walkCursor_suf_nil {MTU : Usize} {slots : List (memory.Slot MTU)}
    {pre : List Nat} {next : Option queue.Place} (hw : WalkCursor slots pre [] next) : next = none := by
  cases hw; rfl

private theorem walkCursor_nil_pre_cons {MTU : Usize} {slots : List (memory.Slot MTU)}
    {a : Nat} {suf : List Nat} {next : Option queue.Place}
    (hw : WalkCursor slots [] (a :: suf) next) :
    ∃ a' : Usize, a = a'.val ∧ next = some ⟨queue.END, a'⟩ ∧ slots.length ≤ queue.END.val := by
  generalize hpre : ([] : List Nat) = pre at hw
  generalize hsuf : (a :: suf) = s at hw
  cases hw with
  | done => cases hsuf
  | @head a' _ hbef => cases hsuf; exact ⟨a', rfl, rfl, hbef⟩
  | mid _ _ => exact absurd (congrArg List.length hpre) (by simp)

section WalkOps

variable {Slots : Type} {MTU : Usize}
  {slotRoom : room.Room Slots (memory.Slot MTU)}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hRoom : Keeps slotRoom slotsIn)

include hRoom

/-- `Queue.first` initializes a `WalkCursor` at `pre = []`, `suf = waiting`. -/
theorem walkCursor_first (q : queue.Queue Slots) (read : Option Usize)
    {waiting free : List Nat} (hv : Queue.Valid slotsIn q read waiting free) :
    ∃ first : Option queue.Place,
      queue.Queue.impl.first slotRoom q = ok first ∧
      WalkCursor (slotsIn q.slots) [] waiting first := by
  have hf := Queue.first_spec hRoom q
  have hend : (slotsIn q.slots).length ≤ queue.END.val := by
    have hmax : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
    rw [hmax]; exact Room.length_le_max hRoom q.slots
  cases hv.wait_chain with
  | nil done => rw [ite_eq_right (by omega)] at hf; exact ⟨none, hf, .done⟩
  | cons lt _ => rw [ite_eq_left lt] at hf; exact ⟨some ⟨queue.END, q.first⟩, hf, .head hend⟩

/-- `Queue.after` advances `WalkCursor` by one slot. -/
theorem walkCursor_after (q : queue.Queue Slots) (read : Option Usize)
    {pre suf free : List Nat} {a : Nat} {place : queue.Place}
    (hv : Queue.Valid slotsIn q read (pre ++ a :: suf) free)
    (hw : WalkCursor (slotsIn q.slots) pre (a :: suf) (some place)) :
    ∃ next : Option queue.Place,
      queue.Queue.after slotRoom q place = ok next ∧
      WalkCursor (slotsIn q.slots) (pre ++ [a]) suf next := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
  have hat := Queue.chain_lt hv.wait_chain place.at.val (by simp)
  have haft := Queue.after_spec hRoom q place hat
  cases chain_suffix_after hat hv.wait_chain with
  | nil done => rw [ite_eq_right (by omega)] at haft; exact ⟨none, haft, .done⟩
  | cons lt _ =>
    rw [ite_eq_left lt] at haft
    exact ⟨some ⟨place.at, ((slotsIn q.slots)[place.at.val]'hat).next⟩, haft, .mid hat rfl⟩

/-- `Queue.remove` followed by `Queue.give_back` removes `a` from `suf` and updates `WalkCursor`. -/
theorem queueViewRel_remove_give_back (q : queue.Queue Slots) (read : Option Usize)
    {pre suf free : List Nat} {a : Nat} {place : queue.Place}
    {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q read (pre ++ a :: suf) free silents held)
    (hw : WalkCursor (slotsIn q.slots) pre (a :: suf) (some place)) :
    ∃ (out : Option queue.Place) (q1 q2 : queue.Queue Slots),
      queue.Queue.remove slotRoom q place = ok (out, q1) ∧
      queue.Queue.give_back slotRoom q1 place.at = ok q2 ∧
      (slotsIn q2.slots).length = (slotsIn q.slots).length ∧
      q2.at_hand = q.at_hand ∧
      (∀ i (hi2 : i < (slotsIn q2.slots).length) (hi0 : i < (slotsIn q.slots).length),
        i ≠ place.at.val → SlotMetaEq ((slotsIn q.slots)[i]'hi0) ((slotsIn q2.slots)[i]'hi2)) ∧
      held = heldOfChain (slotsIn q.slots) silents pre ++
        slotAtKept (slotsIn q.slots) silents a :: heldOfChain (slotsIn q.slots) silents suf ∧
      QueueViewRel slotsIn q2 read (pre ++ suf) (place.at.val :: free) silents
        (heldOfChain (slotsIn q.slots) silents pre ++ heldOfChain (slotsIn q.slots) silents suf) ∧
      WalkCursor (slotsIn q2.slots) pre suf out := by
  have hcursor_step : ∀ {slots' : List (memory.Slot MTU)} {nxt : Usize} {suf' : List Nat}
      (hlen' : slots'.length = (slotsIn q.slots).length),
      (∀ (hb : place.before.val < (slotsIn q.slots).length),
        place.before.val ∈ pre →
        (slots'[place.before.val]'(hlen'.symm ▸ hb)).next = nxt) →
      WalkCursor slots' pre (nxt.val :: suf') (some ⟨place.before, nxt⟩) := by
    intro slots' nxt suf' hlen' hupd
    cases hw with
    | head hbef => exact .head (by rw [hlen']; exact hbef)
    | @mid _ _ b _ hb _ => exact .mid (hlen'.symm ▸ hb) (hupd hb (by simp))
  obtain ⟨rfl, hpin⟩ := walkCursor_placeIn hw
  have hat := Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  obtain ⟨out, q1, q2, hrem, hgb, hlen2, hv2⟩ :=
    Queue.valid_remove_give_back hRoom q read hr.valid place (pre ++ suf) hpin
  obtain ⟨out0, q10, hrem0, hout_eq, _, hah1, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hRoom q place hat
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hrem0)
  have hlen1 : (slotsIn q1.slots).length = (slotsIn q.slots).length := by
    by_cases hbef : place.before.val < (slotsIn q.slots).length
    · rw [(hlt_bef hbef).2, List.length_set]
    · rw [(hge_bef (by omega)).2]
  obtain ⟨q20, hgb0, hslots2, _, _, _, hah2⟩ := Queue.give_back_spec hRoom q1 place.at (by omega)
  obtain rfl := Library.ok_inj (hgb.symm.trans hgb0)
  have hmeta : ∀ i (hi2 : i < (slotsIn q2.slots).length) (hi0 : i < (slotsIn q.slots).length),
      i ≠ place.at.val → SlotMetaEq ((slotsIn q.slots)[i]'hi0) ((slotsIn q2.slots)[i]'hi2) := by
    intro i hi2 hi0 hne
    simp only [hslots2, List.getElem_set_ne (Ne.symm hne)]
    by_cases hbef : place.before.val < (slotsIn q.slots).length
    · simpa only [(hlt_bef hbef).2] using slotMetaEq_set_next (slotsIn q.slots) place.before.val hbef
        ((slotsIn q.slots)[place.at.val]'hat).next i (by rw [← (hlt_bef hbef).2, hlen1]; exact hi0) hi0
    · simp only [(hge_bef (by omega)).2]; exact slotMetaEq_refl _
  have hnd_split := List.nodup_append.mp hr.valid.wait_nodup
  have hnd_a := List.nodup_cons.mp hnd_split.2.1
  have hne_pre_suf : ∀ i ∈ pre ++ suf, i ≠ place.at.val := by
    intro i hi eq; subst eq; simp only [List.mem_append] at hi
    rcases hi with hp | hs
    · exact hnd_split.2.2 place.at.val hp place.at.val (List.mem_cons_self ..) rfl
    · exact hnd_a.1 hs
  have hsub : ∀ i ∈ pre ++ suf, i ∈ pre ++ place.at.val :: suf := fun _ hi => by
    simp only [List.mem_append, List.mem_cons] at hi ⊢; rcases hi with h | h <;> simp [h]
  have hcursor' : WalkCursor (slotsIn q2.slots) pre suf out := by
    cases chain_suffix_after hat hr.valid.wait_chain with
    | nil done => rw [hout_eq, ite_eq_right (by omega)]; exact .done
    | cons lt _ =>
      rw [hout_eq, ite_eq_left lt]
      exact hcursor_step hlen2 (fun hb hmem => by
        simp only [hslots2, List.getElem_set_ne (Ne.symm (hne_pre_suf place.before.val (List.mem_append_left _ hmem))),
          (hlt_bef hb).2, List.getElem_set_self (by simpa [List.length_set] using hb)])
  refine ⟨out, q1, q2, hrem, hgb, hlen2, hah2.trans hah1, hmeta,
    by rw [hr.held_eq]; unfold heldOfChain; rw [List.map_append, List.map_cons],
    by simpa only [heldOfChain, List.map_append] using
      queueViewRel_of_meta hr hv2 hlen2 hsub (fun i hi hi' hi0 => hmeta i hi' hi0 (hne_pre_suf i hi)),
    hcursor'⟩

/-- `Queue.remove` when `read_by_net = none` (`Router.receive`) detaches `place.at` as `read_by_net`. -/
theorem queueViewRel_remove_to_read (q : queue.Queue Slots)
    {pre suf free : List Nat} {a : Nat} {place : queue.Place}
    {silents : Nat → Prop} {held : List Kept}
    (hr : QueueViewRel slotsIn q none (pre ++ a :: suf) free silents held)
    (hw : WalkCursor (slotsIn q.slots) pre (a :: suf) (some place)) :
    ∃ (out : Option queue.Place) (q' : queue.Queue Slots),
      queue.Queue.remove slotRoom q place = ok (out, q') ∧
      (slotsIn q'.slots).length = (slotsIn q.slots).length ∧
      q'.at_hand = q.at_hand ∧
      (∀ i (hi' : i < (slotsIn q'.slots).length) (hi0 : i < (slotsIn q.slots).length),
        SlotMetaEq ((slotsIn q.slots)[i]'hi0) ((slotsIn q'.slots)[i]'hi')) ∧
      held = heldOfChain (slotsIn q.slots) silents pre ++
        slotAtKept (slotsIn q.slots) silents a :: heldOfChain (slotsIn q.slots) silents suf ∧
      QueueViewRel slotsIn q' (some place.at) (pre ++ suf) free silents
        (heldOfChain (slotsIn q.slots) silents pre ++ heldOfChain (slotsIn q.slots) silents suf) := by
  obtain ⟨rfl, hpin⟩ := walkCursor_placeIn hw
  have hat := Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  obtain ⟨out, q', hrem, hlen', hv'⟩ := Queue.valid_remove_to_read hRoom q hr.valid place (pre ++ suf) hpin
  obtain ⟨out0, q0, hrem0, _, _, hah', _, hlt_bef, hge_bef⟩ := Queue.remove_spec hRoom q place hat
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hrem0)
  have hmeta : ∀ i (hi' : i < (slotsIn q'.slots).length) (hi0 : i < (slotsIn q.slots).length),
      SlotMetaEq ((slotsIn q.slots)[i]'hi0) ((slotsIn q'.slots)[i]'hi') := by
    intro i hi' hi0
    by_cases hbef : place.before.val < (slotsIn q.slots).length
    · simpa only [(hlt_bef hbef).2] using slotMetaEq_set_next (slotsIn q.slots) place.before.val hbef
        ((slotsIn q.slots)[place.at.val]'hat).next i (by rw [← (hlt_bef hbef).2]; exact hi') hi0
    · simp only [(hge_bef (by omega)).2]; exact slotMetaEq_refl _
  have hsub : ∀ i ∈ pre ++ suf, i ∈ pre ++ place.at.val :: suf := by
    intro i hi; simp only [List.mem_append, List.mem_cons] at hi ⊢; rcases hi with h | h <;> simp [h]
  refine ⟨out, q', hrem, hlen', hah', hmeta,
    by rw [hr.held_eq]; unfold heldOfChain; rw [List.map_append, List.map_cons],
    by simpa only [heldOfChain, List.map_append] using
      queueViewRel_of_meta hr hv' hlen' hsub (fun i _ hi' hi0 => hmeta i hi' hi0)⟩

omit hRoom in
/-- `Queue.Chain` uniquely determines the waiting index list from `slots` and `head`. -/
theorem queue_chain_det {slots : List (memory.Slot MTU)} {head : Usize}
    {w1 w2 : List Nat} (h1 : Queue.Chain slots head w1) (h2 : Queue.Chain slots head w2) :
    w1 = w2 := by
  induction h1 generalizing w2 with
  | nil hge => cases h2 with | nil _ => rfl | cons hlt _ => omega
  | cons hlt _ ih => cases h2 with | nil hge => omega | cons _ t2 => exact congrArg _ (ih t2)

omit hRoom in
private theorem mem_of_getLast?_cons {α : Type} {x y : α} {xs : List α}
    (h : (x :: xs).getLast? = some y) : y ∈ x :: xs := by
  induction xs generalizing x with
  | nil => cases Option.some.inj h; exact List.mem_cons_self ..
  | cons z zs ih => exact List.mem_cons_of_mem x (ih h)

omit hRoom in
private theorem getLast?_append_cons {α : Type} (pre : List α) (x : α) (suf : List α) :
    (pre ++ x :: suf).getLast? = (x :: suf).getLast? := by
  induction pre with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.cons_append]
    cases h : tl ++ x :: suf with
    | nil => exact absurd (congrArg List.length h) (by simp)
    | cons _ _ => rw [← ih, h]; rfl

/-- With a non-empty free chain (`f0 :: freeRest`), `Queue.take_free` immediately returns
`some q.free`, and `Queue.append` appends `q.at_hand` to the tail of `pre ++ suf` while
preserving `WalkCursor` whenever `suf ≠ []`. -/
theorem queueValid_take_free_append_cursor (q : queue.Queue Slots) (read : Option Usize)
    {pre suf : List Nat} {f0 : Nat} {freeRest : List Nat} {next : Option queue.Place}
    (hv : Queue.Valid slotsIn q read (pre ++ suf) (f0 :: freeRest))
    (hw : WalkCursor (slotsIn q.slots) pre suf next) :
    ∃ (q1 q2 : queue.Queue Slots) (free' : List Nat),
      queue.Queue.take_free slotRoom q = ok (some q.free, q1) ∧
      queue.Queue.append slotRoom q1 q.free = ok q2 ∧
      Queue.Valid slotsIn q2 read (pre ++ (suf ++ [q.at_hand.val])) free' ∧
      (suf = [] → next = none) ∧
      (suf ≠ [] → WalkCursor (slotsIn q2.slots) pre (suf ++ [q.at_hand.val]) next) := by
  have hlt_free : q.free.val < (slotsIn q.slots).length := by
    cases hv.free_chain with | cons lt _ => exact lt
  obtain ⟨out, q1, htf, _, hsome⟩ := Queue.valid_take_free_append hRoom q read hv
  obtain ⟨out0, q10, htf0, _, hsome0⟩ := Queue.take_free_spec hRoom q
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (htf.symm.trans htf0)
  obtain ⟨hout, hq1_eq⟩ := hsome0 hlt_free
  obtain ⟨q2, free', happ, hlen2, hv2⟩ := hsome q.free hout
  have hq1_s : slotsIn q1.slots = slotsIn q.slots := by rw [hq1_eq]
  have hq1_a : q1.at_hand = q.at_hand := by rw [hq1_eq]
  have hq1_l : q1.last = q.last := by rw [hq1_eq]
  obtain ⟨q20, happ0, _, _, _, hlt_last, hge_last⟩ :=
    Queue.append_spec hRoom q1 q.free (by rw [hq1_a, hq1_s]; exact hv.at_hand_lt)
  obtain rfl := Library.ok_inj (happ.symm.trans happ0)
  refine ⟨q1, q2, free', hout ▸ htf, happ, by simpa only [List.append_assoc] using hv2,
    fun hs => walkCursor_suf_nil (hs ▸ hw), fun hsne => ?_⟩
  cases hw with
  | done => exact absurd rfl hsne
  | head hbef => exact .head (by rw [hlen2]; exact hbef)
  | @mid pre0 suf0 b a hb hlink =>
    have hne_ah : q.at_hand.val ≠ b.val := fun eq => hv.at_hand_not_wait (by rw [eq]; simp)
    refine .mid (hlen2.symm ▸ hb) ?_
    by_cases hl : q1.last.val < (slotsIn q1.slots).length
    · obtain ⟨_, hslots2⟩ := hlt_last hl
      have hlast_mem : q.last.val ∈ a.val :: suf0 := by
        have hwlast := hv.wait_last
        cases hne_w : (pre0 ++ [b.val]) ++ a.val :: suf0 with
        | nil => exact absurd (congrArg List.length hne_w) (by simp)
        | cons _ _ =>
          rw [hne_w] at hwlast
          have hgl := hwlast.2
          rw [← hne_w, getLast?_append_cons] at hgl
          exact mem_of_getLast?_cons hgl
      have hne_last : q1.last.val ≠ b.val := by
        rw [hq1_l]; intro eq
        have hnd := (List.nodup_append.mp hv.wait_nodup).2.2 b.val (by simp) q.last.val hlast_mem
        exact hnd eq.symm
      simp only [hslots2, hq1_s, hq1_a, List.getElem_set_ne hne_last, List.getElem_set_ne hne_ah]
      exact hlink
    · obtain ⟨_, hslots2⟩ := hge_last (by omega)
      simp only [hslots2, hq1_s, hq1_a, List.getElem_set_ne hne_ah]
      exact hlink

end WalkOps

/-! ## Shared frame & `Moves` refinement for `drop_for`, `set_rule`, and `drop_changed` -/

/-- Convenience wrapper for `Effect.Interface.at_mut_ok` matching `Table.AtMutFrame`. -/
theorem interface_at_mut_frame {D : Type} (s : Slice (interface.Port D)) (p : Usize) :
    ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
      interface.at_mut s p = ok (o, at_back) ∧ Table.AtMutFrame s p o at_back := by
  obtain ⟨cur, back, hmut, hcur, hback⟩ := Effect.Interface.at_mut_ok s p
  exact ⟨cur, back, hmut, fun o => (hback o).1, fun o j hj => (hback o).2.2 j hj,
    fun o => (hback o).2.1, hcur⟩

/-- `Table.PortsOnlyMeta` is transitive. -/
theorem portsOnlyMeta_trans {D : Type} {ps1 ps2 ps3 : List (interface.Port D)}
    (h12 : Table.PortsOnlyMeta ps1 ps2) (h23 : Table.PortsOnlyMeta ps2 ps3) :
    Table.PortsOnlyMeta ps1 ps3 := by
  refine ⟨h23.1.trans h12.1, fun j => ?_⟩
  have m12 := h12.2 j; have m23 := h23.2 j
  cases h1 : ps1[j]? with
  | none =>
    cases h2 : ps2[j]? with
    | none => cases h3 : ps3[j]? with | none => rfl | some _ => simp only [h2, h3] at m23; cases m23
    | some _ => simp only [h1, h2] at m12; cases m12
  | some p1 =>
    cases h2 : ps2[j]? with
    | none => simp only [h1, h2] at m12; cases m12
    | some p2 =>
      cases h3 : ps3[j]? with
      | none => simp only [h2, h3] at m23; cases m23
      | some p3 =>
        simp only [h1, h2, h3] at m12 m23 ⊢
        cases u1 : p1.used with
        | none =>
          cases u2 : p2.used with
          | none => cases u3 : p3.used with | none => rfl | some _ => simp only [u2, u3] at m23; cases m23
          | some _ => simp only [u1, u2] at m12; cases m12
        | some _ =>
          cases u2 : p2.used with
          | none => simp only [u1, u2] at m12; cases m12
          | some _ =>
            cases u3 : p3.used with
            | none => simp only [u2, u3] at m23; cases m23
            | some _ =>
              simp only [u1, u2, u3] at m12 m23 ⊢
              exact ⟨m23.1.trans m12.1, m23.2.1.trans m12.2.1, m23.2.2.1.trans m12.2.2.1,
                m23.2.2.2.1.trans m12.2.2.2.1, m23.2.2.2.2.1.trans m12.2.2.2.2.1,
                m23.2.2.2.2.2.trans m12.2.2.2.2.2⟩

/-- Frame preserved by `drop_for`, `set_rule_loop`, and `drop_changed_loop`. -/
structure RouterDropFrame {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port D))
    (slotsIn : Slots → List (memory.Slot MTU))
    (s s' : router.Router Ports Routes Slots R) : Prop where
  ports_meta : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn s'.table.ports)
  routes : s'.table.routes = s.table.routes
  index : s'.table.index = s.table.index
  now : s'.table.now = s.table.now
  expiry : s'.table.expiry = s.table.expiry
  has_net : s'.table.has_net = s.table.has_net
  limit : s'.table.limit = s.table.limit
  identification : s'.table.identification = s.table.identification
  rule : s'.rule = s.rule
  is_lent : s'.is_lent = s.is_lent
  read_by_net : s'.read_by_net = s.read_by_net
  at_hand : s'.queue.at_hand = s.queue.at_hand
  slots_len : (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length
  at_hand_slot : ∀ (h1 : s'.queue.at_hand.val < (slotsIn s'.queue.slots).length)
      (h0 : s.queue.at_hand.val < (slotsIn s.queue.slots).length),
    SlotMetaEq ((slotsIn s.queue.slots)[s.queue.at_hand.val]'h0)
      ((slotsIn s'.queue.slots)[s'.queue.at_hand.val]'h1)

theorem routerDropFrame_refl {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port D)) (slotsIn : Slots → List (memory.Slot MTU))
    (s : router.Router Ports Routes Slots R) : RouterDropFrame portsIn slotsIn s s :=
  ⟨Table.portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => slotMetaEq_refl _⟩

theorem routerDropFrame_trans {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port D)} {slotsIn : Slots → List (memory.Slot MTU)}
    {s0 s1 s2 : router.Router Ports Routes Slots R}
    (h1 : RouterDropFrame portsIn slotsIn s0 s1) (h2 : RouterDropFrame portsIn slotsIn s1 s2) :
    RouterDropFrame portsIn slotsIn s0 s2 :=
  ⟨portsOnlyMeta_trans h1.ports_meta h2.ports_meta, h2.routes.trans h1.routes, h2.index.trans h1.index, h2.now.trans h1.now,
   h2.expiry.trans h1.expiry, h2.has_net.trans h1.has_net, h2.limit.trans h1.limit,
   h2.identification.trans h1.identification, h2.rule.trans h1.rule, h2.is_lent.trans h1.is_lent,
   h2.read_by_net.trans h1.read_by_net, h2.at_hand.trans h1.at_hand, h2.slots_len.trans h1.slots_len,
   fun h2' h0 => slotMetaEq_trans (h1.at_hand_slot (by rw [h1.at_hand, h1.slots_len]; exact h0) h0)
     (h2.at_hand_slot h2' (by rw [h1.at_hand, h1.slots_len]; exact h0))⟩

section DropLoops

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port D)}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

include hPorts hSlots

/-- Single `Router.drop_for` step on a `WalkCursor`. -/
theorem drop_for_rel (s : router.Router Ports Routes Slots R) (v : View R)
    {pre suf free : List Nat} {a : Nat} {place : queue.Place} {silents : Nat → Prop}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ a :: suf) free silents v.held)
    (hw : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place))
    (end_ : table.End)
    {next' : Option queue.Place} {s' : router.Router Ports Routes Slots R}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule dev s place end_ = ok (next', s')) :
    RouterDropFrame portsIn slotsIn s s' ∧
    ∃ held',
      QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents held' ∧
      WalkCursor (slotsIn s'.queue.slots) pre suf next' ∧
      held'.Sublist v.held ∧
      Moves rule v [] { v with held := held' } := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
  have hat : place.at.val < (slotsIn s.queue.slots).length :=
    Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  have hslot := Queue.slot_spec hSlots s.queue place.at hat
  obtain ⟨out, q1, q2, hrem, hgb, hlen2, hah2, hmeta, hsplit, hr2, hw2⟩ :=
    queueViewRel_remove_give_back hSlots s.queue s.read_by_net hr hw
  unfold router.Router.drop_for at hrun
  rw [hslot, bind_ok] at hrun
  have hdrop_tail : ∀ t0, Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t0.ports) →
      t0.routes = s.table.routes → t0.index = s.table.index → t0.now = s.table.now → t0.expiry = s.table.expiry →
      t0.has_net = s.table.has_net → t0.limit = s.table.limit → t0.identification = s.table.identification →
      router.Router.drop_packet portRoom routeRoom slotRoom rule dev { s with table := t0 } place = ok (next', s') →
      RouterDropFrame portsIn slotsIn s s' ∧
      ∃ held',
        QueueViewRel slotsIn s'.queue s'.read_by_net (pre ++ suf) (place.at.val :: free) silents held' ∧
        WalkCursor (slotsIn s'.queue.slots) pre suf next' ∧
        held'.Sublist v.held ∧
        Moves rule v [] { v with held := held' } := by
    intro t0 hpm0 hrt0 hidx0 hnow0 hexp0 hnet0 hlim0 hid0 hdp
    obtain ⟨t1, hgoes, hpm1, hrt1, hnow1, hexp1, hnet1, hlim1, hid1⟩ :=
      Table.one_goes_frame hPorts routeRoom t0 ((slotsIn s.queue.slots)[place.at.val]'hat).origin
        (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩)
        (fun ps p => interface_at_mut_frame ps p)
    have hidx1 := Effect.Router.table_one_goes_index hgoes
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hdp.symm.trans (Effect.Router.drop_packet_ok
      portRoom routeRoom slotRoom rule dev { s with table := t0 } place hslot hgoes hrem hgb))
    refine ⟨⟨portsOnlyMeta_trans hpm0 hpm1, hrt1.trans hrt0, hidx1.trans hidx0, hnow1.trans hnow0,
      hexp1.trans hexp0, hnet1.trans hnet0, hlim1.trans hlim0, hid1.trans hid0,
      rfl, rfl, rfl, hah2, hlen2, fun h1 h0 => by
        simpa only [hah2] using hmeta s.queue.at_hand.val (by simpa only [hah2] using h1) h0
          (fun eq => hr.valid.at_hand_not_wait (by simp [eq]))⟩,
      _, hr2, hw2, by rw [hsplit]; exact List.Sublist.append_left (List.sublist_cons_self _ _) _,
      moves_drop_packet rule hsplit⟩
  cases hmade : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made with
  | true =>
    simp only [hmade, ↓reduceIte, bind_ok] at hrun
    exact hdrop_tail s.table (Table.portsOnlyMeta_refl _) rfl rfl rfl rfl rfl rfl rfl hrun
  | false =>
    simp only [hmade, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨t0, hcnt, hpm0, hrt0, hnow0, hexp0, hnet0, _, hlim0, hid0⟩ :=
      Table.count_frame hPorts routeRoom s.table ((slotsIn s.queue.slots)[place.at.val]'hat).origin end_
        (fun ps p => interface_at_mut_frame ps p)
    rw [hcnt, bind_ok] at hrun; exact hdrop_tail t0 hpm0 hrt0 (Effect.Router.table_count_index hcnt) hnow0 hexp0 hnet0 hlim0 hid0 hrun

private theorem set_rule_loop_rel :
    ∀ (k : Nat) (next : Option queue.Place) (s after : router.Router Ports Routes Slots R)
      (steps : Usize) (v : View R) (suf free : List Nat) (silents : Nat → Prop),
      suf.length = k →
      steps.val + suf.length < (slotsIn s.queue.slots).length →
      QueueViewRel slotsIn s.queue s.read_by_net suf free silents v.held →
      WalkCursor (slotsIn s.queue.slots) [] suf next →
      router.Router.set_rule_loop portRoom routeRoom slotRoom rule dev next s steps = ok after →
      RouterDropFrame portsIn slotsIn s after ∧
      ∃ free', QueueViewRel slotsIn after.queue after.read_by_net [] free' silents [] := by
  intro k
  induction k with
  | zero =>
    intro next s after steps v suf free silents hk _ hr hw hrun
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk
    subst hsuf
    have hnext : next = none := walkCursor_suf_nil hw
    subst hnext
    rw [router.Router.set_rule_loop.eq_def] at hrun; obtain rfl := Library.ok_inj hrun
    have hv0 : v.held = [] := hr.held_eq
    exact ⟨routerDropFrame_refl portsIn slotsIn s, free, hv0 ▸ hr⟩
  | succ k ih =>
    intro next s after steps v suf free silents hk hbound hr hw hrun
    cases suf with
    | nil => cases hk
    | cons a suf' =>
      obtain ⟨a', rfl, rfl, hbef⟩ := walkCursor_nil_pre_cons hw
      rw [router.Router.set_rule_loop.eq_def] at hrun; dsimp only at hrun
      obtain ⟨n, hlenQ, hnv⟩ := Queue.len_spec hSlots s.queue; rw [hlenQ, bind_ok] at hrun
      have hlt : steps < n := by show steps.val < n.val; rw [hnv]; simp only [List.length_cons] at hbound; omega
      rw [ite_eq_left hlt] at hrun
      obtain ⟨⟨next1, s1⟩, hdrop, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
      simp only [uncurry_apply_pair, hsteps1, bind_ok] at h1
      obtain ⟨hf1, held1, hr1, hw1, _, _⟩ :=
        drop_for_rel portRoom routeRoom slotRoom hPorts hSlots rule dev s v hr (.head hbef) .Changed hdrop
      obtain ⟨hf2, free', hr2⟩ :=
        ih next1 s1 after steps1 { v with held := held1 } suf' _ silents
          (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
          (by rw [hf1.slots_len]; simp only [List.length_cons] at hbound; omega) hr1 hw1 h1
      exact ⟨routerDropFrame_trans hf1 hf2, free', hr2⟩

/-- `Router.set_rule` empties the waiting queue completely (`waiting' = []`, `held' = []`). -/
theorem set_rule_rel (s after : router.Router Ports Routes Slots R) (newRule : R) (v : View R)
    {waiting free : List Nat} {silents : Nat → Prop}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents v.held)
    (hrun : router.Router.set_rule portRoom routeRoom slotRoom rule dev s newRule = ok after) :
    RouterDropFrame portsIn slotsIn { s with rule := newRule } after ∧
    ∃ free', QueueViewRel slotsIn after.queue after.read_by_net [] free' silents [] := by
  unfold router.Router.set_rule at hrun
  obtain ⟨first, hfirst, hwc⟩ := walkCursor_first hSlots s.queue s.read_by_net hr.valid
  rw [hfirst, bind_ok] at hrun
  have hlt := hr.valid.waiting_length_lt
  exact set_rule_loop_rel portRoom routeRoom slotRoom hPorts hSlots rule dev
    waiting.length first { s with rule := newRule } after 0#usize v waiting free silents
    rfl (by dsimp only; change 0 + waiting.length < _; omega) hr hwc hrun

end DropLoops

end RouterProofs.Contained.Top
