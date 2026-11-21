module

public import NetRelease
public import NetAdvanceModel

@[expose] public section

/-! # The machine while the clock moves

Between two calls a machine stands for a model state (`Inv`). Inside
`advance` it does not: the clock has moved, some pairs of ports have been
looked at again and others not, and the rows a window drops are still stored
in their pairs until `drop_marked` hands them over.

`Mid c m u pend` is what holds in between: the machine `m` stands for the
model state `u` except that it still stores the rows `pend`, which the model
has dropped already. Each of those rows is still counted in its link's
`held`, in the network's `held`, and not yet in the `condition` count. A
pair's rows from `next` on are its rows of `pend`, in order, and the
`drops_due` heap has one head for each pair with rows in `pend`: the
occurrence number of the first of them. The keys in `edges` are left to the
caller (`EdgesAt`), since `settle` changes them pair by pair.

With no row pending and the edges right, `Mid` is `Inv` (`mid_of_inv`,
`inv_of_mid`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild NetHeap NetRanked
open NetModel NetBasics NetAdvanceModel

namespace NetMid

abbrev Held := NetworkSpec.Held

/-! ## Small facts -/

theorem length_somes {T : Type} : ∀ l : List (Option T), (∀ x ∈ l, x.isSome) →
    (l.filterMap id).length = l.length
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (by simp)
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 hx
    subst e
    show (y :: l.filterMap id).length = (some y :: l).length
    rw [List.length_cons, List.length_cons, length_somes l (fun z hz => h z (by simp [hz]))]

/-- A heap of `len` rows holds `len` items. -/
theorem contents_length {T : Type} {lt : T → T → Bool} {rows : List (Option T)} {len : Nat}
    (h : Heap lt rows len) : (contents rows len).length = len := by
  unfold contents
  rw [length_somes, List.length_take, Nat.min_eq_left h.le]
  intro x hx
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hx
  rw [List.length_take] at hi
  have hl := h.le
  have := h.full i (by omega)
  rw [get_eq _ _ (by omega)] at this
  rw [← e, List.getElem_take]
  exact this

/-- A list of distinct numbers below `n` has at most `n` of them. -/
theorem nodup_bound : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ h
    cases l with
    | nil => simp
    | cons x l => exact absurd (h x (by simp)) (by omega)
  | succ n ih =>
    intro l nd h
    by_cases m : n ∈ l
    · have := ih (l.erase n) (nd.erase n) (by
        intro x hx
        have hx' := (List.Nodup.mem_erase_iff nd).1 hx
        have := h x hx'.2
        omega)
      rw [List.length_erase_of_mem m] at this
      omega
    · have := ih l nd (by
        intro x hx
        have := h x hx
        have : x ≠ n := fun e => m (e ▸ hx)
        omega)
      omega

/-- Two keys of one pair are one key. -/
theorem key_of_pair {W : fictionet_network.timeline.Windows} {A : List NetworkSpec.Window} (h : Keys W A)
    {k k' : Key} (hk : k ∈ W.keys.val) (hk' : k' ∈ W.keys.val) (e : k.pair = k'.pair) : k = k' := by
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 hk
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hk'
  subst ei ej
  have := h.inj i j hi hj e
  subst this
  rfl

/-- Two keys of the same ports are one key. -/
theorem key_of_ports {W : fictionet_network.timeline.Windows} {A : List NetworkSpec.Window} (h : Keys W A)
    {k k' : Key} (hk : k ∈ W.keys.val) (hk' : k' ∈ W.keys.val) (e1 : k.from.val = k'.from.val)
    (e2 : k.to.val = k'.to.val) : k = k' := by
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 hk
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hk'
  subst ei ej
  have := keys_unique h i j hi hj e1 e2
  subst this
  rfl

/-- Stored rows that stand for model rows: the items, in order, are those rows. -/
theorem rows_model : ∀ (l : List (Option (fictionet_network.Waiting Packet))) (xs : List Held),
    l.map (Option.map waitRow) = xs.map (fun x => some (waitModel x)) →
    (l.filterMap id).map waitRow = xs.map waitModel ∧ l.length = xs.length ∧ ∀ o ∈ l, o.isSome
  | [], [], _ => ⟨rfl, rfl, by simp⟩
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | o :: l, x :: xs, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    obtain ⟨r1, r2, r3⟩ := rows_model l xs e2
    cases o with
    | none => simp at e1
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at e1
      refine ⟨?_, by simp [r2], ?_⟩
      · show waitRow w :: (l.filterMap id).map waitRow = waitModel x :: xs.map waitModel
        rw [e1, r1]
      · intro o ho
        rcases List.mem_cons.1 ho with q | q
        · subst q; rfl
        · exact r3 o q

theorem get_set_eq {α : Type} {l l' : List α} {i : Nat} {x : α} (e : l' = l.set i x)
    (h : i < l'.length) : l'[i] = x := by
  subst e; simp

theorem get_set_ne {α : Type} {l l' : List α} {i j : Nat} {x : α} (e : l' = l.set i x)
    (hij : i ≠ j) (h : j < l'.length) : ∃ h' : j < l.length, l'[j] = l[j] := by
  subst e
  exact ⟨by simpa using h, by simp [hij]⟩

/-- A time by the links within two delays of a 64-bit clock leaves room for
a clock time and a delay in a `u128`. -/
theorem fits_bound (b now : Nat) (hn : now ≤ U64.max) (h : b < now + 2 * NetworkSpec.Limit) :
    b + U64.max ≤ U128.max := by
  unfold NetworkSpec.Limit at h
  scalar_tac

theorem vec_len_le {α : Type} (v : alloc.vec.Vec α) : v.val.length ≤ Usize.max := by scalar_tac

theorem counts_ext {a b : NetworkSpec.Counts} (h1 : a.malformed = b.malformed)
    (h2 : a.unrouted = b.unrouted) (h3 : a.full = b.full) (h4 : a.condition = b.condition) :
    a = b := by
  cases a; cases b; simp_all

/-! ## The relation -/

/-- A link's heap stands for the due rows at port `t`; its count also has the
pending rows for the port. -/
structure LaneMid (held pend : List Held) (t : Nat) (l : fictionet_network.Lane Packet) (first : Option U128) :
    Prop where
  heap : Heap dueLt l.rows.val l.scheduled.val
  rows : ((contents l.rows.val l.scheduled.val).map dueRow).Perm ((dueAt held t).map dueModel)
  held : l.held.val = occ held t + pendFor pend t
  first : first.map (·.val) = (get l.rows.val 0).map (fun d => d.deadline.val)

/-- A pair's rows from `next` on stand for the rows held between its ports,
or for its pending rows, in order. -/
structure HoldMid (held pend : List Held) (k : fictionet_network.timeline.Key) (h : fictionet_network.Hold Packet) : Prop where
  le : h.len.val ≤ h.rows.val.length
  rows : ((h.rows.val.take h.len.val).drop h.next.val).map (Option.map waitRow) =
    (heldAt held k.from.val k.to.val ++ pendAt pend k.from.val k.to.val).map
      (fun x => some (waitModel x))
  apart : heldAt held k.from.val k.to.val = [] ∨ pendAt pend k.from.val k.to.val = []
  next : pendAt pend k.from.val k.to.val = [] → h.next.val = 0

/-- The machine `m` stands for the model state `u`, and still stores the
rows `pend` the model has dropped. -/
structure Mid (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (u : NetworkSpec.State)
    (pend : List Held) : Prop where
  config : CInv m.config c
  room : ∀ l ∈ c.links, l.holds ≤ Usize.max
  lanes_len : m.lanes.val.length = c.links.length
  holds_len : m.holds.val.length = m.config.windows.pairs.val.length
  firsts : RInv u128Lt m.firsts c.links.length
  edges : RInv u128Lt m.edges m.config.windows.pairs.val.length
  now : tval m.now = u.now
  taken : m.taken.val = u.taken
  delivered : m.delivered.val = u.delivered
  drops : m.drops.malformed.val = u.drops.malformed ∧ m.drops.unrouted.val = u.drops.unrouted ∧
    m.drops.full.val = u.drops.full ∧ m.drops.condition.val + pend.length = u.drops.condition
  held : m.held.val = u.held.length + pend.length
  lanes : ∀ t (ht : t < m.lanes.val.length), LaneMid u.held pend t (m.lanes.val[t]) (keyOf m.firsts t)
  holds : ∀ k ∈ m.config.windows.keys.val, ∀ (hp : k.pair.val < m.holds.val.length),
    HoldMid u.held pend k (m.holds.val[k.pair.val])
  sorted : pend.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal)
  keyed : ∀ h ∈ pend, ∃ k ∈ m.config.windows.keys.val,
    k.from.val = h.packet.source ∧ k.to.val = h.target
  ported : ∀ h ∈ pend, h.target < c.links.length
  heads : Heap headLt m.drops_due.val m.dropping.val
  heads_one : ((contents m.drops_due.val m.dropping.val).map (fun hd => hd.pair.val)).Nodup
  heads_sound : ∀ hd ∈ contents m.drops_due.val m.dropping.val, ∃ k ∈ m.config.windows.keys.val,
    k.pair = hd.pair ∧ ∃ x rest, pendAt pend k.from.val k.to.val = x :: rest ∧
      hd.ordinal.val = x.packet.ordinal
  heads_all : ∀ k ∈ m.config.windows.keys.val, pendAt pend k.from.val k.to.val ≠ [] →
    ∃ hd ∈ contents m.drops_due.val m.dropping.val, hd.pair = k.pair
  lane_cap : ∀ t (ht : t < m.lanes.val.length), (m.lanes.val[t]).rows.val.length ≤ roomOf c t
  hold_cap : ∀ k ∈ m.config.windows.keys.val, ∀ (hp : k.pair.val < m.holds.val.length),
    (m.holds.val[k.pair.val]).rows.val.length ≤ roomOf c k.to.val
  marked_cap : m.drops_due.val.length ≤ m.config.windows.pairs.val.length

/-- Each pair's key in `edges` is the next start or stop of one of its
windows after the model's clock, while it holds rows. -/
def EdgesAt (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (u : NetworkSpec.State) : Prop :=
  ∀ k ∈ m.config.windows.keys.val, (keyOf m.edges k.pair.val).map (·.val) =
    if heldAt u.held k.from.val k.to.val = [] then none
    else nextBoundary (pairOf c.windows k.from.val k.to.val) u.now

/-- A key's pair has a row of holds. -/
theorem Mid.pair_lt {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) {k : Key} (hk : k ∈ m.config.windows.keys.val) :
    k.pair.val < m.holds.val.length := by
  obtain ⟨h, _⟩ := mid.config.windows.keys.answer k hk
  rw [mid.holds_len]; exact h

theorem mid_of_inv {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {s : NetworkSpec.State}
    (inv : Inv c m s) : Mid c m s [] ∧ EdgesAt c m s := by
  have hd0 : m.dropping.val = 0 := inv.marked.2
  have hc0 : contents m.drops_due.val m.dropping.val = [] := by rw [hd0]; rfl
  refine ⟨⟨inv.config, inv.room, inv.lanes_len, inv.holds_len, inv.firsts, inv.edges, inv.now,
    inv.taken, inv.delivered, ?_, by rw [inv.held]; rfl, ?_, ?_, List.Pairwise.nil, by simp, by simp,
    ?_, ?_, ?_, ?_, inv.lane_cap, inv.hold_cap, inv.marked_cap⟩, ?_⟩
  · have := inv.drops
    rw [← this]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro t ht
    have li := inv.lanes t ht
    exact ⟨li.heap, li.rows, li.held, li.first⟩
  · intro k hk hp
    have hi := inv.holds k hk hp
    refine ⟨hi.le, ?_, .inr rfl, fun _ => hi.next⟩
    rw [hi.next, List.drop_zero, hi.rows]
    show _ = List.map _ (heldAt s.held k.from.val k.to.val ++ [])
    rw [List.append_nil]
    rfl
  · rw [hd0]; exact inv.marked.1
  · rw [hc0]; exact List.nodup_nil
  · rw [hc0]; intro hd h; cases h
  · intro k _ h; exact absurd rfl h
  · intro k hk
    obtain ⟨h, _⟩ := inv.config.windows.keys.answer k hk
    exact (inv.holds k hk (by rw [inv.holds_len]; exact h)).edge

theorem inv_of_mid {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    (mid : Mid c m u []) (e : EdgesAt c m u) : Inv c m u := by
  have hd0 : m.dropping.val = 0 := by
    rcases Nat.eq_zero_or_pos m.dropping.val with h | h
    · exact h
    · obtain ⟨hd, hhd⟩ := some_of_full mid.heads.full h
      obtain ⟨k, _, _, x, rest, hx, _⟩ := mid.heads_sound hd ((mem_contents _ _ _).2 ⟨0, h, hhd⟩)
      cases hx
  obtain ⟨d1, d2, d3, d4⟩ := mid.drops
  refine ⟨mid.config, mid.room, mid.lanes_len, mid.holds_len, mid.firsts, mid.edges, mid.now,
    mid.taken, mid.delivered, ?_, by rw [mid.held]; rfl, ?_, ?_, ⟨?_, hd0⟩, mid.lane_cap,
    mid.hold_cap, mid.marked_cap⟩
  · exact counts_ext d1 d2 d3 (by rw [← d4]; rfl)
  · intro t ht
    have li := mid.lanes t ht
    exact ⟨li.heap, li.rows, by rw [li.held]; rfl, li.first⟩
  · intro k hk hp
    have hi := mid.holds k hk hp
    have hn := hi.next rfl
    refine ⟨hi.le, hn, ?_, e k hk⟩
    have := hi.rows
    rw [hn, List.drop_zero] at this
    rw [this]
    show List.map _ (heldAt u.held k.from.val k.to.val ++ []) = _
    rw [List.append_nil]
    rfl
  · have := mid.heads
    rw [hd0] at this
    exact this

/-- A pair with no pending row has no head. -/
theorem Mid.no_head {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) {k : Key} (hk : k ∈ m.config.windows.keys.val)
    (hpe : pendAt pend k.from.val k.to.val = []) :
    k.pair.val ∉ (contents m.drops_due.val m.dropping.val).map (fun hd => hd.pair.val) := by
  intro hm
  obtain ⟨hd, hhd, e⟩ := List.mem_map.1 hm
  obtain ⟨k', hk', e', x, rest, hx, _⟩ := mid.heads_sound hd hhd
  have : k' = k := key_of_pair mid.config.windows.keys hk' hk
    (UScalar.eq_of_val_eq (by rw [e', e]))
  subst this
  rw [hpe] at hx
  cases hx

/-- Every head is for a pair. -/
theorem Mid.head_lt {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) :
    ∀ x ∈ (contents m.drops_due.val m.dropping.val).map (fun hd => hd.pair.val),
      x < m.config.windows.pairs.val.length := by
  intro x hm
  obtain ⟨hd, hhd, e⟩ := List.mem_map.1 hm
  obtain ⟨k', hk', e', _⟩ := mid.heads_sound hd hhd
  obtain ⟨h, _⟩ := mid.config.windows.keys.answer k' hk'
  rw [← e, ← e']; exact h

/-- While a pair has no head, there are fewer heads than pairs. -/
theorem Mid.head_slot {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) {k : Key} (hk : k ∈ m.config.windows.keys.val)
    (hpe : pendAt pend k.from.val k.to.val = []) :
    m.dropping.val < m.config.windows.pairs.val.length := by
  obtain ⟨hlt, _⟩ := mid.config.windows.keys.answer k hk
  have nd : (k.pair.val :: (contents m.drops_due.val m.dropping.val).map (fun hd => hd.pair.val)).Nodup :=
    List.nodup_cons.2 ⟨mid.no_head hk hpe, mid.heads_one⟩
  have := nodup_bound m.config.windows.pairs.val.length _ nd (by
    intro x hx
    rcases List.mem_cons.1 hx with q | q
    · rw [q]; exact hlt
    · exact mid.head_lt x q)
  rw [List.length_cons, List.length_map, contents_length mid.heads] at this
  omega

/-- While a pair has no head, the heap of heads has room for one more. -/
theorem Mid.head_room {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) {k : Key} (hk : k ∈ m.config.windows.keys.val)
    (hpe : pendAt pend k.from.val k.to.val = []) : m.dropping.val < Usize.max := by
  have := mid.head_slot hk hpe
  have := vec_len_le m.config.windows.pairs
  omega

/-- The edges may change freely: `Mid` does not read their keys. -/
theorem Mid.with_edges {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) (r : fictionet_network.heap.Ranked U128)
    (hr : RInv u128Lt r m.config.windows.pairs.val.length) :
    Mid c { m with edges := r } u pend :=
  ⟨mid.config, mid.room, mid.lanes_len, mid.holds_len, mid.firsts, hr, mid.now, mid.taken,
    mid.delivered, mid.drops, mid.held, mid.lanes, mid.holds, mid.sorted, mid.keyed, mid.ported,
    mid.heads, mid.heads_one, mid.heads_sound, mid.heads_all, mid.lane_cap, mid.hold_cap,
    mid.marked_cap⟩

end NetMid
