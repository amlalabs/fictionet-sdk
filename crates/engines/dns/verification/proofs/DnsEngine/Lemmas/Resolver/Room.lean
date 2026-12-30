import DnsEngine.Lemmas.Resolver.LogReplyBase
import DnsEngine.Effect.Dns.Room
import DnsEngine.Effect.Table.DropWhere
import DnsEngine.Effect.Table.QueueAny

/-! # The room the queue keeps and the credits lookups hold

`Room m k s`: at most `m` lookups are live, the output queue has a place for
the result of each of them and `k` more, and `client_credits` is what the
live lookups hold: two credits for each unit of work left and one for the
result. A run keeps `Room m 0`. A true `Dns::room` gives `Room m 1`, one
queued output takes that place, and a lookup that leaves gives its own. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverRoom

open DnsResolverInv DnsResolverLog DnsEngineCancel DnsResolverRecord

variable {L S A C Q P X : Usize}

/-- The credits of a live lookup. -/
def held (p : Pending S A) : Nat := 2 * p.remaining.val + 1

/-- The credits of all live lookups. -/
def reserved (sl : slots.Slots (Pending S A) L) : Nat := ((live sl).map held).sum

/-- At most `m` live lookups, a place in the queue for the result of each and
`k` more, and the credits counted. -/
structure Room (m k : Nat) (s : Dns L S A C Q P X) : Prop where
  slots : SlotsOk s.lookups
  listed : s.lookups.count.val ≤ m
  queue : ∃ xs, QueueProofs.Holds s.output xs ∧ xs.length + s.lookups.count.val + k ≤ Q.val
  credits : s.client_credits.val = reserved s.lookups

variable {m k : Nat} {s s' : Dns L S A C Q P X}

/-! ## The queue -/

/-- A queue that holds no more than before keeps the room. -/
theorem Room.shorter (h : Room m k s)
    (hq : ∀ xs, QueueProofs.Holds s.output xs →
      ∃ ys, QueueProofs.Holds s'.output ys ∧ ys.length ≤ xs.length)
    (hl : s'.lookups = s.lookups := by rfl)
    (hc : s'.client_credits = s.client_credits := by rfl) : Room m k s' := by
  obtain ⟨xs, hxs, hle⟩ := h.queue
  obtain ⟨ys, hys, hlen⟩ := hq xs hxs
  exact {
    slots := by rw [hl]; exact h.slots
    listed := by rw [hl]; exact h.listed
    queue := ⟨ys, hys, by rw [hl]; omega⟩
    credits := by rw [hl, hc]; exact h.credits }

/-- A change of neither the queue, the lookups nor the credits. -/
theorem Room.same (h : Room m k s) (ho : s'.output = s.output := by rfl)
    (hl : s'.lookups = s.lookups := by rfl)
    (hc : s'.client_credits = s.client_credits := by rfl) : Room m k s' :=
  h.shorter (fun xs hxs => ⟨xs, by rw [ho]; exact hxs, Nat.le_refl _⟩) hl hc

/-- `drop_where` leaves no more than the queue held. -/
theorem drop_where_shorter {K : Type} (inst : table.Test K Queued)
    {q q' : fictionet_core.queue.Queue Queued Q} {test : K}
    (h : table.drop_where inst q test = ok q') (xs : List Queued) (hxs : QueueProofs.Holds q xs) :
    ∃ ys, QueueProofs.Holds q' ys ∧ ys.length ≤ xs.length := by
  have w := (DnsEffect.Table.drop_where_effect inst q test q').mp h
  obtain ⟨p, htest⟩ := w.tests hxs
  exact ⟨_, w.holds hxs htest, List.length_filter_le _ _⟩

/-- `queue_any` puts back what the queue held. -/
theorem queue_any_shorter {K : Type} (inst : table.Test K Queued)
    {q : fictionet_core.queue.Queue Queued Q} {test : K}
    {r : Bool × fictionet_core.queue.Queue Queued Q}
    (h : table.queue_any inst q test = ok r) (xs : List Queued) (hxs : QueueProofs.Holds q xs) :
    ∃ ys, QueueProofs.Holds r.2 ys ∧ ys.length ≤ xs.length := by
  have w := (DnsEffect.Table.queue_any_effect inst q test r).mp h
  obtain ⟨p, htest⟩ := w.tests hxs
  exact ⟨xs, w.holds hxs htest, Nat.le_refl _⟩

/-- `Dns::enqueue` stores its output in a place kept free. -/
theorem Room.enqueue (h : Room m (k + 1) s) {x : Queued} (run : Dns.enqueue s x = ok s') :
    Room m k s' := by
  obtain ⟨xs, hxs, hle⟩ := h.queue
  obtain ⟨q, hq, hh⟩ := DnsEffect.Dns.enqueue_room s x xs hxs (by omega)
  rw [run, ok_eq_ok] at hq
  subst hq
  exact {
    slots := h.slots
    listed := h.listed
    queue := ⟨_, hh, by simp only [List.length_append, List.length_singleton]; omega⟩
    credits := h.credits }

/-- A true `Dns::room` is a place more. -/
theorem Room.one (h : Room m k s) (room : Dns.room s = ok true) : Room m 1 s := by
  obtain ⟨xs, hxs, -⟩ := h.queue
  have hr := DnsEffect.Lib.room_true room
  unfold DnsEffect.Lib.roomFor at hr
  have hlen := hxs.1
  exact { h with queue := ⟨xs, hxs, by omega⟩ }

/-! ## The lookups -/

/-- The slots name the same rows, each with the work it had left. -/
structure SameLeft (sl sl' : slots.Slots (Pending S A) L) : Prop where
  order : sl'.order = sl.order
  count : sl'.count = sl.count
  left : sl'.rows.val.map (·.remaining) = sl.rows.val.map (·.remaining)

theorem SameLeft.refl (sl : slots.Slots (Pending S A) L) : SameLeft sl sl := ⟨rfl, rfl, rfl⟩

theorem SameLeft.trans {a b c : slots.Slots (Pending S A) L} (h : SameLeft a b)
    (h' : SameLeft b c) : SameLeft a c :=
  ⟨h'.order.trans h.order, h'.count.trans h.count, h'.left.trans h.left⟩

/-- A row written back with the work it had left. -/
theorem SameLeft.set {sl : slots.Slots (Pending S A) L} {slot : Usize} {row row' : Pending S A}
    (read : Array.index_usize sl.rows slot = ok row) (hr : row'.remaining = row.remaining) :
    SameLeft sl { sl with rows := Std.Array.set sl.rows slot row' } := by
  obtain ⟨hsl, rfl⟩ := rows_index _ _ _ read
  refine ⟨rfl, rfl, ?_⟩
  rw [Std.Array.set_val_eq, List.map_set, hr]
  apply List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · rename_i he
    subst he
    simp [sl.rows.property, hsl]
  · rfl

theorem SameLeft.reserved {sl sl' : slots.Slots (Pending S A) L} (h : SameLeft sl sl') :
    reserved sl' = reserved sl := by
  have hrow : ∀ o : U16, (sl'.rows.val[o.val]?).map held = (sl.rows.val[o.val]?).map held := by
    intro o
    have := congrArg (fun l => (l[o.val]?).map fun r : U32 => 2 * r.val + 1) h.left
    simpa only [List.getElem?_map, Option.map_map] using! this
  unfold DnsResolverRoom.reserved live
  rw [List.map_filterMap, List.map_filterMap, h.order, h.count]
  simp only [hrow]

/-- Rows rewritten with the work they had left keep the room. -/
theorem Room.rows (h : Room m k s) (hl : SameLeft s.lookups s'.lookups)
    (ho : s'.output = s.output := by rfl)
    (hc : s'.client_credits = s.client_credits := by rfl) : Room m k s' where
  slots := h.slots.frame hl.count hl.order
  listed := by rw [hl.count]; exact h.listed
  queue := by rw [ho, hl.count]; exact h.queue
  credits := by rw [hc, hl.reserved]; exact h.credits

/-- A row written back with the work it had left keeps the room. -/
theorem Room.row (h : Room m k s) {slot : Usize} {row row' : Pending S A}
    (read : Array.index_usize s.lookups.rows slot = ok row)
    (hr : row'.remaining = row.remaining := by rfl) : Room m k (withRow s slot row') :=
  h.rows (.set read hr)

/-- One entry of a list replaced: its share of a sum goes, the new one comes. -/
theorem sum_set {α : Type _} (f : α → Nat) : ∀ (l : List α) (i : Nat) (x y : α), l[i]? = some x →
    ((l.set i y).map f).sum + f x = (l.map f).sum + f y
  | [], i, x, y, h => by simp at h
  | a :: l, 0, x, y, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
    omega
  | a :: l, i + 1, x, y, h => by
    have := sum_set f l i x y (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    omega

/-- One entry of a list removed: its share of a sum goes. -/
theorem sum_eraseIdx {α : Type _} (f : α → Nat) : ∀ (l : List α) (i : Nat) (x : α),
    l[i]? = some x → ((l.eraseIdx i).map f).sum + f x = (l.map f).sum
  | [], i, x, h => by simp at h
  | a :: l, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.eraseIdx_cons_zero, List.map_cons, List.sum_cons]
    omega
  | a :: l, i + 1, x, h => by
    have := sum_eraseIdx f l i x (by simpa using h)
    simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
    omega

/-- The row a live position's slot holds is live there. -/
theorem live_read (h : SlotsOk s.lookups) {at_ slot : Usize} {row : Pending S A}
    (hp : LivePos s at_ slot) (read : Array.index_usize s.lookups.rows slot = ok row) :
    (live s.lookups)[at_.val]? = some row := by
  obtain ⟨hsl, hlive⟩ := livePos_row h hp
  obtain ⟨-, rfl⟩ := rows_index _ _ _ read
  exact hlive

/-- A live lookup that spends one unit of its work pays two credits. -/
theorem Room.spent (h : Room m k s) {at_ slot : Usize} (hp : LivePos s at_ slot)
    {row row' : Pending S A} {cred : U64}
    (read : Array.index_usize s.lookups.rows slot = ok row)
    (work : row'.remaining.val + 1 = row.remaining.val)
    (charge : s.client_credits - 2#u64 = ok cred) :
    Room m k { withRow s slot row' with client_credits := cred } := by
  obtain ⟨o, hord, hso⟩ := (rowAt_slot _ _ h.slots at_ slot hp.1 hp.2).order
  have hlive := set_live s.lookups h.slots slot row' at_.val o hord hso
  simp only [hp.1, ↓reduceIte] at hlive
  have hsum := sum_set held _ at_.val row row' (live_read h.slots hp read)
  have hsub := UScalar.sub_equiv s.client_credits 2#u64
  rw [charge] at hsub
  simp only [Result.match.ok] at hsub
  refine {
    slots := h.slots.frame rfl rfl, listed := h.listed, queue := h.queue, credits := ?_ }
  have hc := h.credits
  have hwork : held row' + 2 = held row := by unfold held; omega
  have htwo : (2#u64).val = 2 := rfl
  unfold reserved at hc ⊢
  dsimp only [DnsResolverRecord.withRow]
  rw [hlive]
  omega

/-- A lookup that leaves the list: its credits go and its place is free. -/
theorem Room.leaves (h : Room m k s) {at_ slot : Usize} (hp : LivePos s at_ slot)
    {row : Pending S A} (read : Array.index_usize s.lookups.rows slot = ok row)
    (remove : slots.Slots.remove_at (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ =
      ok s'.lookups)
    (credits : s'.client_credits.val + held row = s.client_credits.val)
    (hq : ∀ xs, QueueProofs.Holds s.output xs →
      ∃ ys, QueueProofs.Holds s'.output ys ∧ ys.length ≤ xs.length) :
    Room m (k + 1) s' := by
  obtain ⟨hok, hlive⟩ := remove_at_live _ _ _ h.slots at_ hp.1 remove
  have hcount := ((DnsEffect.Slots.remove_at_effect _ _ _ _).mp remove).count_val hp.1
    h.slots.count_le
  have hsum := sum_eraseIdx held _ at_.val row (live_read h.slots hp read)
  have hpos := hp.1
  have hlisted := h.listed
  have hc := h.credits
  obtain ⟨xs, hxs, hle⟩ := h.queue
  obtain ⟨ys, hys, hlen⟩ := hq xs hxs
  refine { slots := hok, listed := by omega, queue := ⟨ys, hys, by omega⟩, credits := ?_ }
  unfold reserved at hc ⊢
  rw [hlive]
  omega

end DnsResolverRoom
