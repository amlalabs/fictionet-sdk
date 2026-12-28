import RouterProofs.Top.GluePollV4Work
import RouterProofs.Top.BridgePollInvTimers
import RouterProofs.Top.BridgePollInvSend

/-! # Waiting-queue potentials and amortized `send_from` for Glue D

Defines deterministic `chainList`, `slotPot`, `glueAsked`, and `gluePot` over
`PollReachInv` states, proves their exact update laws across queue mutations
(`at_hand_mut`, `has_sent`, `is_asked`, `drop_for`, `enter`), and proves the
outcome-aware per-slot amortized step bound for `Router::send_from` (paying for
IPv4 fragmentation via `fragPot 8 760 1`, IPv6 single-shot `wrap` via `K_wrap6`,
and first-time `Link::want` via the `is_asked` credit `K_want`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

private theorem pot_chain_split_after {MTU : Usize} :
    ∀ {slots : List (memory.Slot MTU)} {head : Usize} {pre suf : List Nat} {a : Nat},
      Queue.Chain slots head (pre ++ a :: suf) →
      ∃ ha : a < slots.length, Queue.Chain slots (slots[a]'ha).next suf
  | _, _, [], _, _, hc => by
    simp only [List.nil_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons lt tail => obtain ⟨rfl, rfl⟩ := List.cons.inj hxs; exact ⟨lt, tail⟩
  | _, _, _ :: _, _, _, hc => by
    simp only [List.cons_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons _ tail => obtain ⟨_, rfl⟩ := List.cons.inj hxs; exact pot_chain_split_after tail

private theorem pot_chain_cons_of_lt {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {xs : List Nat}
    (hc : Queue.Chain slots head xs) (hlt : head.val < slots.length) :
    ∃ suf, xs = head.val :: suf ∧ Queue.Chain slots (slots[head.val]'hlt).next suf := by
  cases hc with | nil _ => omega | cons _ tail => exact ⟨_, rfl, tail⟩

/-! ## 1. Deterministic waiting list, `slotPot`, `glueAsked`, and `gluePot` -/

/-- Follow `next` pointers starting from `head` for at most `fuel` steps. -/
def chainList {MTU : Usize} (sl : List (memory.Slot MTU)) (head : Usize) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if h : head.val < sl.length then
      head.val :: chainList sl (sl[head.val]'h).next fuel
    else []

theorem chainList_eq_of_chain {MTU : Usize} {sl : List (memory.Slot MTU)} {head : Usize}
    {xs : List Nat} (hc : Queue.Chain sl head xs) :
    ∀ fuel, xs.length ≤ fuel → chainList sl head fuel = xs := by
  induction hc with
  | nil hge =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold chainList
      split
      · omega
      · rfl
  | cons hlt _ ih =>
    intro fuel hle
    cases fuel with
    | zero => simp at hle
    | succ f =>
      simp only [chainList, hlt, ↓reduceDIte]
      exact congrArg (_ :: ·) (ih f (by simpa using hle))

/-- Canonical list of waiting slot indices in `q`. -/
def waitingList {Slots : Type} {MTU : Usize} (slotsIn : Slots → List (memory.Slot MTU))
    (q : queue.Queue Slots) : List Nat :=
  chainList (slotsIn q.slots) q.first (slotsIn q.slots).length

theorem waitingList_eq_of_valid {Slots : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} {q : queue.Queue Slots}
    {rb : Option Usize} {w f : List Nat} (hv : Queue.Valid slotsIn q rb w f) :
    waitingList slotsIn q = w :=
  chainList_eq_of_chain hv.wait_chain _ (Nat.le_of_lt hv.waiting_length_lt)

/-- Whether slot `sl` carries an IPv4 packet (`octets[0] / 16 = 4`). -/
def isV4Slot {MTU : Usize} (sl : memory.Slot MTU) : Bool :=
  decide (sl.octets.val[0]!.val / 16 = 4)

/-- Whether slot `sl` carries a plain 20-byte IPv4 header (sends ≥ 48 octets per fragment). -/
def isPlainV4Slot {MTU : Usize} (sl : memory.Slot MTU) : Bool :=
  decide (sl.octets.val[0]!.val / 16 = 4 ∧ (sl.octets.val[0]!.val % 16) * 4 = 20)

/-- Per-slot transmission potential: plain 20-byte IPv4 pays `fragPot 48 560 1`,
option-bearing IPv4 pays `fragPot 8 760 1`, non-IPv4 sends in a single round
(`760 + K_wrap6 + len`). -/
noncomputable def slotFragPot {MTU : Usize} (K_wrap6 : Nat) (sl : memory.Slot MTU) : Nat :=
  if isPlainV4Slot sl then
    Counted.fragPot 48 560 1 (sl.len.val - sl.held.sent.val)
  else if isV4Slot sl then
    Counted.fragPot 8 760 1 (sl.len.val - sl.held.sent.val)
  else if sl.held.sent.val = 0 then
    (760 + K_wrap6) + sl.len.val
  else 0

/-- Full per-slot potential: transmission potential + first-time `Link::want`
credit (`K_want4` for IPv4 slots, `max K_want4 K_want6` for non-IPv4 slots,
while `is_asked = false`) + `drop_for` cost. -/
noncomputable def slotPot {MTU : Usize} (K_wrap6 K_want4 K_want6 : Nat) (sl : memory.Slot MTU) : Nat :=
  slotFragPot K_wrap6 sl +
    (if sl.held.is_asked then 0 else if isV4Slot sl then K_want4 else max K_want4 K_want6) +
    Counted.sendWaitingDropCost

theorem sendWaitingDropCost_le : Counted.sendWaitingDropCost ≤ 32 := by
  unfold Counted.sendWaitingDropCost; cost_norm; omega

private theorem slotPot_plainV4_arith (b : Bool) {q r len drop kw : Nat}
    (hq : q ≤ 12 * len) (hr : r ≤ len) (hd : drop ≤ 32) :
    q + 560 + r + (if b then 0 else kw) + drop ≤ 13 * len + (600 + kw) := by
  split <;> omega

private theorem slotPot_v4_arith (b : Bool) {q r len drop kw : Nat}
    (hq : q ≤ 95 * len) (hr : r ≤ len) (hd : drop ≤ 32) :
    q + 760 + r + (if b then 0 else kw) + drop ≤ 96 * len + (800 + kw) := by
  split <;> omega

theorem slotPot_plainV4_le {MTU : Usize} (K_wrap6 K_want4 K_want6 : Nat) (sl : memory.Slot MTU)
    (hp : isPlainV4Slot sl = true) :
    slotPot K_wrap6 K_want4 K_want6 sl ≤ 13 * sl.len.val + (600 + K_want4) := by
  have hv4 : isV4Slot sl = true := by
    unfold isPlainV4Slot at hp
    unfold isV4Slot
    simp only [decide_eq_true_eq] at hp ⊢; exact hp.1
  have hdrop := sendWaitingDropCost_le
  unfold slotPot slotFragPot Counted.fragPot
  simp only [hp, hv4, ↓reduceIte]
  have hrem : sl.len.val - sl.held.sent.val ≤ sl.len.val := Nat.sub_le _ _
  have hq : (sl.len.val - sl.held.sent.val) / 48 * 560 ≤ 12 * sl.len.val := by
    have h1 : (sl.len.val - sl.held.sent.val) / 48 * 48 ≤ sl.len.val :=
      Nat.le_trans (Nat.div_mul_le_self _ 48) hrem
    have h2 : (sl.len.val - sl.held.sent.val) / 48 * 560 ≤ (sl.len.val - sl.held.sent.val) / 48 * (12 * 48) :=
      Nat.mul_le_mul_left _ (by decide)
    rw [← Nat.mul_assoc, Nat.mul_comm _ 12, Nat.mul_assoc] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left 12 h1)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_one]
  exact slotPot_plainV4_arith sl.held.is_asked hq hrem hdrop

theorem slotPot_v4_le {MTU : Usize} (K_wrap6 K_want4 K_want6 : Nat) (sl : memory.Slot MTU)
    (hv4 : isV4Slot sl = true) :
    slotPot K_wrap6 K_want4 K_want6 sl ≤ 96 * sl.len.val + (800 + K_want4) := by
  by_cases hp : isPlainV4Slot sl = true
  · have := slotPot_plainV4_le K_wrap6 K_want4 K_want6 sl hp; omega
  · have hdrop := sendWaitingDropCost_le
    unfold slotPot slotFragPot Counted.fragPot
    simp only [hp, hv4, Bool.false_eq_true, ↓reduceIte]
    have hrem : sl.len.val - sl.held.sent.val ≤ sl.len.val := Nat.sub_le _ _
    have hq : (sl.len.val - sl.held.sent.val) / 8 * 760 ≤ 95 * sl.len.val := by
      have h1 : (sl.len.val - sl.held.sent.val) / 8 * 8 ≤ sl.len.val :=
        Nat.le_trans (Nat.div_mul_le_self _ 8) hrem
      have h2 : (sl.len.val - sl.held.sent.val) / 8 * 760 ≤ (sl.len.val - sl.held.sent.val) / 8 * (95 * 8) :=
        Nat.mul_le_mul_left _ (by decide)
      rw [← Nat.mul_assoc, Nat.mul_comm _ 95, Nat.mul_assoc] at h2
      exact Nat.le_trans h2 (Nat.mul_le_mul_left 95 h1)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_one]
    exact slotPot_v4_arith sl.held.is_asked hq hrem hdrop

theorem slotPot_non4_le {MTU : Usize} (K_wrap6 K_want4 K_want6 : Nat) (sl : memory.Slot MTU)
    (hnon4 : isV4Slot sl = false) :
    slotPot K_wrap6 K_want4 K_want6 sl ≤ sl.len.val + (800 + K_wrap6 + max K_want4 K_want6) := by
  have hnp : isPlainV4Slot sl = false := by
    unfold isV4Slot at hnon4
    unfold isPlainV4Slot
    simp only [decide_eq_false_iff_not] at hnon4 ⊢
    exact fun h => hnon4 h.1
  have hdrop := sendWaitingDropCost_le
  unfold slotPot slotFragPot
  simp only [hnp, hnon4, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> omega

theorem slotPot_le {MTU : Usize} (K_wrap6 K_want4 K_want6 : Nat) (sl : memory.Slot MTU)
    (hlen : sl.len.val ≤ MTU.val) :
    slotPot K_wrap6 K_want4 K_want6 sl ≤ 96 * MTU.val + (800 + K_wrap6 + max K_want4 K_want6) := by
  cases hv4 : isV4Slot sl with
  | true =>
    have h1 := slotPot_v4_le K_wrap6 K_want4 K_want6 sl hv4
    have h2 := Nat.mul_le_mul_left 96 hlen
    omega
  | false =>
    have h1 := slotPot_non4_le K_wrap6 K_want4 K_want6 sl hv4
    omega

/-- Per-index slot weight helper. -/
def slotWeight {MTU : Usize} (f : memory.Slot MTU → Nat) (sl : List (memory.Slot MTU)) (i : Nat) : Nat :=
  match sl[i]? with
  | some s => f s
  | none => 0

/-- Sum of `f` across all waiting slots in `s`. -/
def waitingSum {Ports Routes Slots R : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (f : memory.Slot MTU → Nat)
    (s : router.Router Ports Routes Slots R) : Nat :=
  ((waitingList slotsIn s.queue).map (slotWeight f (slotsIn s.queue.slots))).sum

/-- Number of waiting slots with `held.is_asked = true`. -/
def glueAsked {Ports Routes Slots R : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (s : router.Router Ports Routes Slots R) : Nat :=
  waitingSum slotsIn (fun sl => if sl.held.is_asked then 1 else 0) s

/-- Total transmission + `Link::want` + `drop_for` potential over all waiting slots. -/
noncomputable def gluePot {Ports Routes Slots R : Type} {MTU : Usize}
    (K_wrap6 K_want4 K_want6 : Nat) (slotsIn : Slots → List (memory.Slot MTU))
    (s : router.Router Ports Routes Slots R) : Nat :=
  waitingSum slotsIn (slotPot K_wrap6 K_want4 K_want6) s

/-! ## 2. List-sum arithmetic and queue-update laws -/

private theorem list_sum_map_le {α : Type _} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem list_sum_map_congr {α : Type _} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_sum_map_update_unique {xs : List Nat} {a : Nat} {f g : Nat → Nat}
    (hnd : xs.Nodup) (hmem : a ∈ xs) (hother : ∀ x ∈ xs, x ≠ a → f x = g x) :
    (xs.map f).sum + g a = (xs.map g).sum + f a := by
  induction xs with
  | nil => cases hmem
  | cons h t ih =>
    obtain ⟨hnm, hndt⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | ht
    · have hcongr := list_sum_map_congr t f g (fun x hx => hother x (List.mem_cons_of_mem _ hx)
        (fun heq => hnm (heq ▸ hx)))
      omega
    · have hne : h ≠ a := fun heq => hnm (heq ▸ ht)
      have hh := hother h (List.mem_cons_self ..) hne
      have hih := ih hndt ht (fun x hx hnx => hother x (List.mem_cons_of_mem _ hx) hnx)
      omega

theorem glueAsked_le {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {slotsIn : Slots → List (memory.Slot MTU)} {slots : Slots}
    {s : router.Router Ports Routes Slots R}
    (hs : RouterBaseInv portsIn slotsIn slots s) :
    glueAsked slotsIn s ≤ (slotsIn slots).length := by
  obtain ⟨w, f, hv, _⟩ := hs.queue_valid
  unfold glueAsked waitingSum
  rw [waitingList_eq_of_valid hv]
  have h1 := list_sum_map_le w (slotWeight (fun sl => if sl.held.is_asked then 1 else 0) (slotsIn s.queue.slots)) 1
    (fun i _ => by
      unfold slotWeight
      cases (slotsIn s.queue.slots)[i]? with
      | none => exact Nat.zero_le 1
      | some sl => dsimp only; split <;> omega)
  have hlen := hv.waiting_length_lt
  rw [hs.slots_len] at hlen
  omega

theorem gluePot_le {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {slotsIn : Slots → List (memory.Slot MTU)} {slots : Slots}
    (K_wrap6 K_want4 K_want6 : Nat) {s : router.Router Ports Routes Slots R}
    (hs : RouterBaseInv portsIn slotsIn slots s) :
    gluePot K_wrap6 K_want4 K_want6 slotsIn s ≤
      (slotsIn slots).length * (96 * MTU.val + (800 + K_wrap6 + max K_want4 K_want6)) := by
  obtain ⟨w, f, hv, hfit⟩ := hs.queue_valid
  unfold gluePot waitingSum
  rw [waitingList_eq_of_valid hv]
  have h1 := list_sum_map_le w (slotWeight (slotPot K_wrap6 K_want4 K_want6) (slotsIn s.queue.slots))
    (96 * MTU.val + (800 + K_wrap6 + max K_want4 K_want6)) (fun i hi => by
      have hlt := Queue.chain_lt hv.wait_chain i hi
      unfold slotWeight
      rw [List.getElem?_eq_getElem hlt]
      exact slotPot_le K_wrap6 K_want4 K_want6 _ (hfit.waiting_fit i hi hlt))
  have hlen := hv.waiting_length_lt
  rw [hs.slots_len] at hlen
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_of_lt hlen))

theorem waitingSum_table_eq {Ports Routes Slots R : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (f : memory.Slot MTU → Nat)
    (s : router.Router Ports Routes Slots R) (t : table.Table Ports Routes) :
    waitingSum slotsIn f { s with table := t } = waitingSum slotsIn f s := rfl

theorem waitingSum_rule_eq {Ports Routes Slots R : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU)) (f : memory.Slot MTU → Nat)
    (s : router.Router Ports Routes Slots R) (r : R) :
    waitingSum slotsIn f { s with rule := r } = waitingSum slotsIn f s := rfl

theorem waitingSum_at_hand_mut {Ports Routes Slots R : Type} {MTU : Usize}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {slotsIn : Slots → List (memory.Slot MTU)} (hSlots : Keeps slotRoom slotsIn)
    (f : memory.Slot MTU → Nat)
    {s : router.Router Ports Routes Slots R} {w fr : List Nat}
    (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    {sl : memory.Slot MTU} {back : memory.Slot MTU → queue.Queue Slots}
    (hmut : queue.Queue.at_hand_mut slotRoom s.queue = ok (sl, back))
    (v : memory.Slot MTU) :
    waitingSum slotsIn f { s with queue := back v } = waitingSum slotsIn f s := by
  obtain ⟨back0, hmut0, hback0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut.symm.trans hmut0)
  obtain ⟨hset, hv'⟩ := hback0 v
  unfold waitingSum
  rw [waitingList_eq_of_valid hv', waitingList_eq_of_valid hv]
  refine list_sum_map_congr w _ _ fun i hi => ?_
  have hne : s.queue.at_hand.val ≠ i := fun heq => hv.at_hand_not_wait (heq ▸ hi)
  unfold slotWeight
  rw [hset, List.getElem?_set_ne hne]

theorem waitingSum_set_waiting_slot {Ports Routes Slots R : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} (f : memory.Slot MTU → Nat)
    {s s' : router.Router Ports Routes Slots R} {w fr : List Nat} {idx : Nat}
    {sl0 sl1 : memory.Slot MTU}
    (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hv' : Queue.Valid slotsIn s'.queue s'.read_by_net w fr)
    (hmem : idx ∈ w)
    (hget0 : (slotsIn s.queue.slots)[idx]? = some sl0)
    (hget1 : (slotsIn s'.queue.slots)[idx]? = some sl1)
    (hother : ∀ j ∈ w, j ≠ idx → (slotsIn s'.queue.slots)[j]? = (slotsIn s.queue.slots)[j]?) :
    waitingSum slotsIn f s' + f sl0 = waitingSum slotsIn f s + f sl1 := by
  unfold waitingSum
  rw [waitingList_eq_of_valid hv', waitingList_eq_of_valid hv]
  have h := list_sum_map_update_unique (xs := w) (a := idx)
    (f := slotWeight f (slotsIn s'.queue.slots))
    (g := slotWeight f (slotsIn s.queue.slots))
    hv.wait_nodup hmem (fun j hj hne => by unfold slotWeight; rw [hother j hj hne])
  unfold slotWeight at h
  rw [hget0, hget1] at h
  exact h

theorem waitingSum_set_nonwaiting_slot {Ports Routes Slots R : Type} {MTU : Usize}
    {slotsIn : Slots → List (memory.Slot MTU)} (f : memory.Slot MTU → Nat)
    {s s' : router.Router Ports Routes Slots R} {w fr : List Nat} {idx : Nat}
    (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hv' : Queue.Valid slotsIn s'.queue s'.read_by_net w fr)
    (hnmem : idx ∉ w)
    (hother : ∀ j ∈ w, j ≠ idx → (slotsIn s'.queue.slots)[j]? = (slotsIn s.queue.slots)[j]?) :
    waitingSum slotsIn f s' = waitingSum slotsIn f s := by
  unfold waitingSum
  rw [waitingList_eq_of_valid hv', waitingList_eq_of_valid hv]
  refine list_sum_map_congr w _ _ fun j hj => ?_
  have hne : j ≠ idx := fun heq => hnmem (heq ▸ hj)
  unfold slotWeight; rw [hother j hj hne]

private theorem list_sum_placeIn_remove {MTU : Usize} (f : memory.Slot MTU → Nat)
    {sl1 sl2 : List (memory.Slot MTU)} {w w' : List Nat} {place : queue.Place}
    {slAt : memory.Slot MTU}
    (hpin : Queue.PlaceIn sl1 w place w')
    (hgetAt : sl1[place.at.val]? = some slAt)
    (hkeep : ∀ j ∈ w', sl2[j]? = sl1[j]? ∨
      ∃ s1 s2, sl1[j]? = some s1 ∧ sl2[j]? = some s2 ∧ f s2 = f s1) :
    (w'.map (slotWeight f sl2)).sum + f slAt = (w.map (slotWeight f sl1)).sum := by
  have hcongr : (w'.map (slotWeight f sl2)).sum = (w'.map (slotWeight f sl1)).sum := by
    refine list_sum_map_congr w' _ _ fun j hj => ?_
    unfold slotWeight
    rcases hkeep j hj with heq | ⟨s1, s2, h1, h2, hfeq⟩
    · rw [heq]
    · rw [h1, h2]; exact hfeq
  rw [hcongr]
  cases hpin with
  | head _ =>
    simp only [List.map_cons, List.sum_cons, slotWeight, hgetAt]; omega
  | after _ _ =>
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, slotWeight, hgetAt]
    omega

/-- `drop_for` removes `place.at` from `waiting` and preserves `f` on all other waiting
slots (for any `f` that does not depend on `Slot.next`). -/
theorem waitingSum_drop_for {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {slotsIn : Slots → List (memory.Slot MTU)} {rule : rules.Rule R}
    {dev : fictionet_stack.device.Device D}
    (hSlots : Keeps slotRoom slotsIn)
    (f : memory.Slot MTU → Nat) (hfNext : ∀ (sl : memory.Slot MTU) nxt, f { sl with next := nxt } = f sl)
    {s s' : router.Router Ports Routes Slots R} {place : queue.Place} {e : table.End}
    {next1 : Option queue.Place} {slAt : memory.Slot MTU}
    (hvp : ValidPlace slotsIn s place)
    (hgetAt : (slotsIn s.queue.slots)[place.at.val]? = some slAt)
    (hdf : router.Router.drop_for portRoom routeRoom slotRoom rule dev s place e = ok (next1, s')) :
    waitingSum slotsIn f s' + f slAt = waitingSum slotsIn f s := by
  obtain ⟨w, fr, w', hv, hpin⟩ := hvp
  unfold router.Router.drop_for router.Router.drop_packet at hdf
  obtain ⟨_, _, d1⟩ := Library.bind_ok_inv hdf
  obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
  obtain ⟨_, _, d3⟩ := Library.bind_ok_inv d2
  obtain ⟨_, _, d4⟩ := Library.bind_ok_inv d3
  obtain ⟨⟨out, q1⟩, hrem, d5⟩ := Library.bind_ok_inv d4
  dsimp only at hrem d5
  obtain ⟨q2, hgb, d6⟩ := Library.bind_ok_inv d5
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj d6)
  obtain ⟨out0, q10, q20, hrem0, hgb0, _, hv2⟩ :=
    Queue.valid_remove_give_back hSlots s.queue s.read_by_net hv place w' hpin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrem.symm.trans hrem0))
  obtain rfl := Library.ok_inj (hgb.symm.trans hgb0)
  have hat_lt : place.at.val < (slotsIn s.queue.slots).length :=
    Queue.chain_lt hv.wait_chain _ (by cases hpin with | head _ => exact List.mem_cons_self .. | after _ _ => simp)
  have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
    obtain ⟨_, _, h1, hlen1', _, _, _, _, _, _, _, _, _, _, _⟩ :=
      Queue.remove_valid_detached hSlots s.queue s.read_by_net hv place w' hpin
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrem.symm.trans h1))
    exact hlen1'
  obtain ⟨q2', hgb', hslots2, _, _, _, _⟩ := Queue.give_back_spec hSlots q1 place.at (by omega)
  obtain rfl := Library.ok_inj (hgb.symm.trans hgb')
  have hat_nw' : place.at.val ∉ w' := by
    obtain ⟨_, _, h1, _, _, _, _, _, _, _, hnw, _, _, _, _⟩ :=
      Queue.remove_valid_detached hSlots s.queue s.read_by_net hv place w' hpin
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrem.symm.trans h1))
    exact hnw
  have hkeep : ∀ j ∈ w', (slotsIn q2.slots)[j]? = (slotsIn s.queue.slots)[j]? ∨
      ∃ s1 s2, (slotsIn s.queue.slots)[j]? = some s1 ∧ (slotsIn q2.slots)[j]? = some s2 ∧ f s2 = f s1 := by
    intro j hj
    have hneAt : place.at.val ≠ j := fun heq => hat_nw' (heq ▸ hj)
    have hq2j : (slotsIn q2.slots)[j]? = (slotsIn q1.slots)[j]? := by
      rw [hslots2, List.getElem?_set_ne hneAt]
    rw [hq2j]
    obtain ⟨_, _, hremS, _, _, _, _, hltS, hgeS⟩ := Queue.remove_spec hSlots s.queue place hat_lt
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrem.symm.trans hremS))
    by_cases hbef : place.before.val < (slotsIn s.queue.slots).length
    · have hset1 := (hltS hbef).2
      by_cases hjb : place.before.val = j
      · subst hjb; right
        refine ⟨(slotsIn s.queue.slots)[place.before.val]'hbef,
          { (slotsIn s.queue.slots)[place.before.val]'hbef with
            next := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next },
          List.getElem?_eq_getElem hbef, ?_, hfNext _ _⟩
        rw [hset1, List.getElem?_set_self hbef]
      · left; rw [hset1, List.getElem?_set_ne hjb]
    · left; rw [(hgeS (by omega)).2]
  unfold waitingSum
  rw [waitingList_eq_of_valid hv2, waitingList_eq_of_valid hv]
  exact list_sum_placeIn_remove f hpin hgetAt hkeep

/-- `Router::enter` appends `at_hand` to `waiting` (possibly after evicting one
waiting slot via `make_room`), so `waitingSum f s' ≤ waitingSum f s + f sl_ah`. -/
theorem waitingSum_enter_le {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {slotsIn : Slots → List (memory.Slot MTU)} {rule : rules.Rule R}
    {dev : fictionet_stack.device.Device D}
    (hSlots : Keeps slotRoom slotsIn)
    (f : memory.Slot MTU → Nat) (hfNext : ∀ (sl : memory.Slot MTU) nxt, f { sl with next := nxt } = f sl)
    {s s' : router.Router Ports Routes Slots R} {w fr : List Nat} {slAh : memory.Slot MTU}
    (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hgetAh : (slotsIn s.queue.slots)[s.queue.at_hand.val]? = some slAh)
    (hent : router.Router.enter portRoom routeRoom slotRoom rule dev s = ok s') :
    waitingSum slotsIn f s' ≤ waitingSum slotsIn f s + f slAh := by
  have hmk : ∀ (orig : rules.Origin) (o : Option Usize) (s1 : router.Router Ports Routes Slots R),
      router.Router.make_room portRoom routeRoom slotRoom rule dev s orig = ok (o, s1) →
      (o = none → waitingSum slotsIn f s1 ≤ waitingSum slotsIn f s) ∧
      (∀ at_, o = some at_ →
        ∀ q2, queue.Queue.append slotRoom s1.queue at_ = ok q2 →
          waitingSum slotsIn f { s1 with queue := q2 } ≤ waitingSum slotsIn f s + f slAh) := by
    intro orig o s1 hmr
    have htf_append : ∀ (sx : router.Router Ports Routes Slots R) (wx frx : List Nat),
        Queue.Valid slotsIn sx.queue sx.read_by_net wx frx →
        (slotsIn sx.queue.slots)[sx.queue.at_hand.val]? = some slAh →
        ∀ (ox : Option Usize) (qx : queue.Queue Slots),
          queue.Queue.take_free slotRoom sx.queue = ok (ox, qx) →
          (ox = none → qx = sx.queue) ∧
          (∀ at_, ox = some at_ →
            ∀ q2, queue.Queue.append slotRoom qx at_ = ok q2 →
              waitingSum slotsIn f { sx with queue := q2 } = waitingSum slotsIn f sx + f slAh) := by
      intro sx wx frx hvx hgetx ox qx htf
      obtain ⟨ox0, qx0, htf0, hnone0, hsome0⟩ := Queue.valid_take_free_append hSlots sx.queue sx.read_by_net hvx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (htf.symm.trans htf0))
      obtain ⟨_, _, htfS, hnoneS, hsomeS⟩ := Queue.take_free_spec hSlots sx.queue
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (htf.symm.trans htfS))
      have hqEq : slotsIn qx.slots = slotsIn sx.queue.slots ∧ qx.at_hand = sx.queue.at_hand := by
        by_cases hf : sx.queue.free.val < (slotsIn sx.queue.slots).length
        · obtain ⟨_, hq⟩ := hsomeS hf; rw [hq]; exact ⟨rfl, rfl⟩
        · obtain ⟨_, hq⟩ := hnoneS (by omega); rw [hq]; exact ⟨rfl, rfl⟩
      refine ⟨fun hne => (hnone0 hne).1, fun at_ ho q2 happIn => ?_⟩
      obtain ⟨q20, _, happ0, _, hv2⟩ := hsome0 at_ ho
      obtain rfl := Library.ok_inj (happIn.symm.trans happ0)
      have hah_lt : qx.at_hand.val < (slotsIn qx.slots).length := by
        rw [hqEq.1, hqEq.2]; exact hvx.at_hand_lt
      obtain ⟨q2', happ', _, _, _, hltL, hgeL⟩ := Queue.append_spec hSlots qx at_ hah_lt
      obtain rfl := Library.ok_inj (happIn.symm.trans happ')
      have hcongr : ∀ j ∈ wx, slotWeight f (slotsIn q2.slots) j = slotWeight f (slotsIn sx.queue.slots) j := by
        intro j hj
        have hneAh : qx.at_hand.val ≠ j := fun heq => hvx.at_hand_not_wait (hqEq.2 ▸ heq ▸ hj)
        unfold slotWeight
        by_cases hl : qx.last.val < (slotsIn qx.slots).length
        · obtain ⟨_, hset2⟩ := hltL hl
          by_cases hjl : qx.last.val = j
          · subst hjl
            have hl' : qx.last.val < ((slotsIn qx.slots).set qx.at_hand.val
                { (slotsIn qx.slots)[qx.at_hand.val]'hah_lt with next := queue.END }).length := by
              rw [List.length_set]; exact hl
            rw [hset2, List.getElem?_set_self hl']
            dsimp only
            rw [hfNext, List.getElem_set_ne hneAh]
            have hltS : qx.last.val < (slotsIn sx.queue.slots).length := hqEq.1 ▸ hl
            rw [List.getElem?_eq_getElem hltS]
            dsimp only
            congr 1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem hl, ← List.getElem?_eq_getElem hltS, hqEq.1])
          · rw [hset2, List.getElem?_set_ne hjl, List.getElem?_set_ne hneAh, hqEq.1]
        · obtain ⟨_, hset2⟩ := hgeL (by omega)
          rw [hset2, List.getElem?_set_ne hneAh, hqEq.1]
      have hahSlot : slotWeight f (slotsIn q2.slots) sx.queue.at_hand.val = f slAh := by
        unfold slotWeight
        have hget2 : (slotsIn q2.slots)[qx.at_hand.val]? = some { slAh with next := queue.END } := by
          by_cases hl : qx.last.val < (slotsIn qx.slots).length
          · obtain ⟨_, hset2⟩ := hltL hl
            have hneL : qx.last.val ≠ qx.at_hand.val := by
              intro heq
              have hq1last : qx.last = sx.queue.last := by
                by_cases hf : sx.queue.free.val < (slotsIn sx.queue.slots).length
                · obtain ⟨_, hq⟩ := hsomeS hf; rw [hq]
                · obtain ⟨_, hq⟩ := hnoneS (by omega); rw [hq]
              have hlm : sx.queue.last.val ∈ wx := by
                have hwl := hvx.wait_last
                cases hwx : wx with
                | nil =>
                  rw [hwx] at hwl; unfold Queue.LastOf at hwl
                  rw [hq1last, hqEq.1] at hl; omega
                | cons a t =>
                  rw [hwx] at hwl; unfold Queue.LastOf at hwl
                  exact List.mem_of_getLast? hwl.2
              have hmem : sx.queue.at_hand.val ∈ wx := by
                rw [← hqEq.2, ← heq, hq1last]; exact hlm
              exact hvx.at_hand_not_wait hmem
            rw [hset2, List.getElem?_set_ne hneL, List.getElem?_set_self hah_lt]
            have hgetQx : (slotsIn qx.slots)[qx.at_hand.val]? = some slAh := by
              rw [hqEq.1, hqEq.2]; exact hgetx
            have hgetElem := Option.some.inj ((List.getElem?_eq_getElem hah_lt).symm.trans hgetQx)
            rw [hgetElem]
          · obtain ⟨_, hset2⟩ := hgeL (by omega)
            rw [hset2, List.getElem?_set_self hah_lt]
            have hgetQx : (slotsIn qx.slots)[qx.at_hand.val]? = some slAh := by
              rw [hqEq.1, hqEq.2]; exact hgetx
            have hgetElem := Option.some.inj ((List.getElem?_eq_getElem hah_lt).symm.trans hgetQx)
            rw [hgetElem]
        rw [← hqEq.2, hget2]; exact hfNext slAh queue.END
      unfold waitingSum
      rw [waitingList_eq_of_valid hv2, waitingList_eq_of_valid hvx, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [list_sum_map_congr wx _ _ hcongr, hahSlot]
    unfold router.Router.make_room at hmr
    obtain ⟨⟨o0, q0⟩, htf0, hmr1⟩ := Library.bind_ok_inv hmr
    obtain ⟨hnone0, hsome0⟩ := htf_append s w fr hv hgetAh o0 q0 htf0
    cases o0 with
    | some at_ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hmr1)
      exact ⟨(fun h => by cases h), fun at1 h q2 happ => by
        obtain rfl := Option.some.inj h
        exact Nat.le_of_eq (hsome0 at_ rfl q2 happ)⟩
    | none =>
      have hq0eq : q0 = s.queue := hnone0 rfl
      subst hq0eq
      obtain ⟨busiest, _, hmr2⟩ := Library.bind_ok_inv hmr1
      obtain ⟨next0, hfst, hmr3⟩ := Library.bind_ok_inv hmr2
      have hfst_vp : ∀ p, next0 = some p → ValidPlace slotsIn s p := by
        rw [Queue.first_spec hSlots s.queue] at hfst
        intro p hp
        by_cases hlt : s.queue.first.val < (slotsIn s.queue.slots).length
        · simp only [hlt, ↓reduceIte, ok.injEq] at hfst
          rw [← hfst] at hp; obtain rfl := Option.some.inj hp
          obtain ⟨suf, hwait, _⟩ := pot_chain_cons_of_lt hv.wait_chain hlt
          have hend : (slotsIn s.queue.slots).length ≤ queue.END.val := by
            have hmax := Room.length_le_max hSlots s.queue.slots
            have hE : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
            omega
          exact ⟨w, fr, suf, hv,
            by rw [hwait]; exact Queue.PlaceIn.head (place := ⟨queue.END, s.queue.first⟩) (suf := suf) hend⟩
        · simp only [hlt, ↓reduceIte, ok.injEq] at hfst; rw [← hfst] at hp; cases hp
      let mkS (res : Option Usize × table.Table Ports Routes × queue.Queue Slots × R × Bool × Option Usize)
          (q : queue.Queue Slots) : router.Router Ports Routes Slots R :=
        ⟨res.2.1, q, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩
      have hloop : ∀ (next : Option queue.Place) (steps : Usize),
          (∀ p, next = some p → ValidPlace slotsIn s p) →
          Counted.OkThen (router.Router.make_room_loop portRoom routeRoom slotRoom rule dev
            next s.table s.queue s.rule s.is_lent s.read_by_net busiest steps)
            (fun res =>
              (res.1 = none → waitingSum slotsIn f (mkS res res.2.2.1) ≤ waitingSum slotsIn f s) ∧
              (∀ at_, res.1 = some at_ →
                ∀ q2, queue.Queue.append slotRoom res.2.2.1 at_ = ok q2 →
                  waitingSum slotsIn f (mkS res q2) ≤ waitingSum slotsIn f s + f slAh)) := by
        apply router.Router.make_room_loop.fixpoint_induct
          (motive := fun F => ∀ next steps,
            (∀ p, next = some p → ValidPlace slotsIn s p) →
            Counted.OkThen (F next steps)
              (fun res =>
                (res.1 = none → waitingSum slotsIn f (mkS res res.2.2.1) ≤ waitingSum slotsIn f s) ∧
                (∀ at_, res.1 = some at_ →
                  ∀ q2, queue.Queue.append slotRoom res.2.2.1 at_ = ok q2 →
                    waitingSum slotsIn f (mkS res q2) ≤ waitingSum slotsIn f s + f slAh)))
        · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
          apply Counted.okThen_func_admissible
        · intro _ ih next' steps' hvp'
          rw [Counted.okThen_iff]; intro res hr
          cases next' with
          | none =>
            dsimp only at hr; obtain rfl := Library.ok_inj hr
            exact ⟨fun _ => Nat.le_refl _, fun _ h => nomatch h⟩
          | some place =>
            dsimp only at hr
            obtain ⟨i, _, hr1⟩ := Library.bind_ok_inv hr
            by_cases hlt : steps' < i
            · rw [ite_eq_left hlt] at hr1
              obtain ⟨sl1, _, hr2⟩ := Library.bind_ok_inv hr1
              obtain ⟨b1, _, hr3⟩ := Library.bind_ok_inv hr2
              cases b1 with
              | true =>
                simp only [↓reduceIte] at hr3
                obtain ⟨⟨_, sD⟩, hdf, hr4⟩ := Library.bind_ok_inv hr3
                obtain ⟨⟨o2, q2⟩, htf2, hr5⟩ := Library.bind_ok_inv hr4
                obtain rfl := Library.ok_inj hr5
                obtain ⟨wP, _, wP', hvP, hpinP⟩ := hvp' place rfl
                have hwEq : wP = w := poll_chain_det hvP.wait_chain hv.wait_chain
                rw [hwEq] at hpinP
                have hatP_lt := Queue.chain_lt hv.wait_chain _
                  (by cases hpinP with | head _ => exact List.mem_cons_self .. | after _ _ => simp)
                have hsumD := waitingSum_drop_for hSlots f hfNext ⟨w, fr, wP', hv, hpinP⟩
                  (List.getElem?_eq_getElem hatP_lt) hdf
                have hsD_info : sD.read_by_net = s.read_by_net ∧ sD.queue.at_hand = s.queue.at_hand ∧
                    (slotsIn sD.queue.slots)[sD.queue.at_hand.val]? = some slAh ∧
                    Queue.Valid slotsIn sD.queue sD.read_by_net wP' (place.at.val :: fr) := by
                  unfold router.Router.drop_for router.Router.drop_packet at hdf
                  obtain ⟨_, _, d1⟩ := Library.bind_ok_inv hdf; obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
                  obtain ⟨_, _, d3⟩ := Library.bind_ok_inv d2; obtain ⟨_, _, d4⟩ := Library.bind_ok_inv d3
                  obtain ⟨⟨_, q1⟩, hrem, d5⟩ := Library.bind_ok_inv d4
                  dsimp only at hrem d5
                  obtain ⟨q2', hgb, d6⟩ := Library.bind_ok_inv d5
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj d6)
                  obtain ⟨_, q10, q20, hrem0, hgb0, _, hvD⟩ :=
                    Queue.valid_remove_give_back hSlots s.queue s.read_by_net hv place wP' hpinP
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrem.symm.trans hrem0))
                  obtain rfl := Library.ok_inj (hgb.symm.trans hgb0)
                  have hneAt : place.at.val ≠ s.queue.at_hand.val := fun heq =>
                    hv.at_hand_not_wait (by rw [← heq]; cases hpinP with | head _ => exact List.mem_cons_self .. | after _ _ => simp)
                  obtain ⟨_, _, hremS, _, _, hah1, _, hltS, hgeS⟩ := Queue.remove_spec hSlots s.queue place hatP_lt
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrem.symm.trans hremS))
                  have hq1Ah : q1.at_hand = s.queue.at_hand ∧ (slotsIn q1.slots)[s.queue.at_hand.val]? = some slAh := by
                    by_cases hbef : place.before.val < (slotsIn s.queue.slots).length
                    · have hset1 := (hltS hbef).2
                      have hneB : place.before.val ≠ s.queue.at_hand.val := by
                        cases hpinP with
                        | head hge => omega
                        | after _ _ => intro heq; exact hv.at_hand_not_wait (by rw [← heq]; simp)
                      exact ⟨hah1, by rw [hset1, List.getElem?_set_ne hneB]; exact hgetAh⟩
                    · exact ⟨hah1, by rw [(hgeS (by omega)).2]; exact hgetAh⟩
                  have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
                    by_cases hbef : place.before.val < (slotsIn s.queue.slots).length
                    · rw [(hltS hbef).2, List.length_set]
                    · rw [(hgeS (by omega)).2]
                  obtain ⟨_, hgbS, hslots2, _, _, _, hah2⟩ := Queue.give_back_spec hSlots q1 place.at (by omega)
                  obtain rfl := Library.ok_inj (hgb.symm.trans hgbS)
                  exact ⟨rfl, hah2.trans hq1Ah.1, by rw [hah2, hq1Ah.1, hslots2, List.getElem?_set_ne hneAt]; exact hq1Ah.2, hvD⟩
                obtain ⟨hnone2, hsome2⟩ := htf_append sD wP' (place.at.val :: fr) hsD_info.2.2.2 hsD_info.2.2.1 o2 q2 htf2
                refine ⟨fun ho2 => ?_, fun at_ ho2 q3 happ3 => ?_⟩
                · have hq2e : q2 = sD.queue := hnone2 ho2
                  dsimp only [mkS]; rw [hq2e]
                  change waitingSum slotsIn f sD ≤ waitingSum slotsIn f s
                  omega
                · dsimp only [mkS]
                  have h3 := hsome2 at_ ho2 q3 happ3
                  change waitingSum slotsIn f { sD with queue := q3 } ≤ waitingSum slotsIn f s + f slAh
                  omega
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hr3
                obtain ⟨next2, hafter, hr4⟩ := Library.bind_ok_inv hr3
                obtain ⟨steps2, _, hr5⟩ := Library.bind_ok_inv hr4
                have hvp2 : ∀ p, next2 = some p → ValidPlace slotsIn s p := by
                  obtain ⟨wA, frA, waitingA, hvA, hpinA⟩ := hvp' place rfl
                  have hatA := Queue.chain_lt hvA.wait_chain _ (by cases hpinA with | head _ => exact List.mem_cons_self .. | after _ _ => simp)
                  rw [Queue.after_spec hSlots s.queue place hatA] at hafter
                  intro p hp
                  set nxtA := ((slotsIn s.queue.slots)[place.at.val]'hatA).next
                  by_cases hn : nxtA.val < (slotsIn s.queue.slots).length
                  · simp only [hn, ↓reduceIte, ok.injEq] at hafter
                    rw [← hafter] at hp; obtain rfl := Option.some.inj hp
                    cases hpinA with
                    | head _ =>
                      have ⟨_, hcn⟩ := pot_chain_split_after (pre := []) (a := place.at.val) hvA.wait_chain
                      obtain ⟨suf2, hsuf, _⟩ := pot_chain_cons_of_lt hcn hn
                      exact ⟨place.at.val :: waitingA, frA, [] ++ place.at.val :: suf2, hvA,
                        by rw [hsuf]; exact Queue.PlaceIn.after (pre := []) (suf := suf2) (place := ⟨place.at, nxtA⟩) hatA rfl⟩
                    | @after pre suf _ _ _ =>
                      have hrew : pre ++ place.before.val :: place.at.val :: suf =
                          (pre ++ [place.before.val]) ++ place.at.val :: suf := by simp [List.append_assoc]
                      have ⟨_, hcn⟩ := pot_chain_split_after (hrew ▸ hvA.wait_chain)
                      obtain ⟨suf2, hsuf, _⟩ := pot_chain_cons_of_lt hcn hn
                      exact ⟨pre ++ place.before.val :: place.at.val :: suf, frA,
                        (pre ++ [place.before.val]) ++ place.at.val :: suf2, hvA,
                        by rw [hrew, hsuf]; exact Queue.PlaceIn.after (pre := pre ++ [place.before.val]) (suf := suf2) (place := ⟨place.at, nxtA⟩) hatA rfl⟩
                  · simp only [hn, ↓reduceIte, ok.injEq] at hafter; rw [← hafter] at hp; cases hp
                exact (Counted.okThen_iff _ _).mp (ih next2 steps2 hvp2) res hr5
            · rw [ite_eq_right hlt] at hr1
              obtain rfl := Library.ok_inj hr1
              exact ⟨fun _ => Nat.le_refl _, fun _ h => nomatch h⟩
      obtain ⟨⟨o1, t1, q1, r1, il1, rbn1⟩, hlp, hmr4⟩ := Library.bind_ok_inv hmr3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hmr4)
      exact (Counted.okThen_iff _ _).mp (hloop next0 0#usize hfst_vp) (o1, t1, q1, r1, il1, rbn1) hlp
  unfold router.Router.enter at hent
  obtain ⟨sl, _, e1⟩ := Library.bind_ok_inv hent
  obtain ⟨⟨o, s1⟩, hmr, e2⟩ := Library.bind_ok_inv e1
  obtain ⟨hnone, hsome⟩ := hmk sl.origin o s1 hmr
  cases o with
  | none =>
    obtain rfl := Library.ok_inj e2
    exact Nat.le_trans (hnone rfl) (Nat.le_add_right _ _)
  | some at_ =>
    obtain ⟨q2, happ, e3⟩ := Library.bind_ok_inv e2
    obtain ⟨t2, _, e4⟩ := Library.bind_ok_inv e3
    obtain rfl := Library.ok_inj e4
    exact hsome at_ rfl q2 happ

end RouterProofs.Top
