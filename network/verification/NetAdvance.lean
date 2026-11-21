module

public import NetSettle

@[expose] public section

/-! # Moving the clock

`Network::advance` refines the spec's `advance`: on a machine that stands for
a reachable model state, moving the clock leaves a machine that stands for
the spec's next state, and hands over the spec's drop notes in the spec's
order.

`settle` leaves the rows the spec drops stored in their pairs (`Mid`).
`drop_marked` hands them over one at a time. The head it pops is the least
of the heads, each head is the first pending row of its pair, and the
pending rows are in the order taken, so the row handed over is the first
pending row of all: the notes come out in the order taken, which is the
spec's.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild NetHeap NetRanked
open NetModel NetBasics NetAdvanceModel NetRelease NetMid NetSettle

namespace NetAdvance

theorem usize_le (x : Usize) : x.val ≤ Usize.max := by scalar_tac

/-! ## Pending rows -/

theorem pendAt_on {x : Held} {rest : List Held} {f g : Nat}
    (h : x.packet.source = f ∧ x.target = g) :
    pendAt (x :: rest) f g = x :: pendAt rest f g := by
  unfold pendAt
  rw [List.filter_cons]
  simp [h.1, h.2]

theorem pendAt_off {x : Held} {rest : List Held} {f g : Nat}
    (h : ¬ (x.packet.source = f ∧ x.target = g)) :
    pendAt (x :: rest) f g = pendAt rest f g := by
  unfold pendAt
  rw [List.filter_cons]
  have : (x.packet.source == f && x.target == g) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases q : x.packet.source = f
    · exact .inr (fun y => h ⟨q, y⟩)
    · exact .inl q
  rw [this]; rfl

theorem pendFor_on {x : Held} {rest : List Held} {tg : Nat} (h : x.target = tg) :
    pendFor (x :: rest) tg = pendFor rest tg + 1 := by
  unfold pendFor
  rw [List.filter_cons]
  simp [h]

theorem pendFor_off {x : Held} {rest : List Held} {tg : Nat} (h : x.target ≠ tg) :
    pendFor (x :: rest) tg = pendFor rest tg := by
  unfold pendFor
  rw [List.filter_cons]
  simp [h]

/-- While a row is pending, a pair is marked. -/
theorem dropping_pos {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {x : Held} {rest : List Held} (mid : Mid c m u (x :: rest)) : 0 < m.dropping.val := by
  obtain ⟨kx, hkx, fx, tx⟩ := mid.keyed x List.mem_cons_self
  obtain ⟨hd, hhd, _⟩ := mid.heads_all kx hkx (by rw [pendAt_on ⟨fx.symm, tx.symm⟩]; simp)
  obtain ⟨i, hi, _⟩ := (mem_contents _ _ _).1 hhd
  omega

/-- The least head is the head of the pair of the first pending row. -/
theorem head_first {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {x : Held} {rest : List Held} (mid : Mid c m u (x :: rest)) (hd : fictionet_network.Head)
    (hmem : hd ∈ contents m.drops_due.val m.dropping.val)
    (hmin : ∀ y ∈ contents m.drops_due.val m.dropping.val, headLt y hd = false) :
    ∃ k ∈ m.config.windows.keys.val, k.pair = hd.pair ∧ k.from.val = x.packet.source ∧
      k.to.val = x.target := by
  have keys := mid.config.windows.keys
  obtain ⟨kx, hkx, fx, tx⟩ := mid.keyed x List.mem_cons_self
  have hpx := pendAt_on (rest := rest) ⟨fx.symm, tx.symm⟩
  obtain ⟨hdx, hhdx, epx⟩ := mid.heads_all kx hkx (by rw [hpx]; simp)
  obtain ⟨k1, hk1, e1, x1, r1, hx1, o1⟩ := mid.heads_sound hdx hhdx
  have hk1x : k1 = kx := key_of_pair keys hk1 hkx (e1.trans epx)
  subst hk1x
  rw [hpx] at hx1
  cases hx1
  obtain ⟨k, hk, e, x', r', hx', o'⟩ := mid.heads_sound hd hmem
  have hle := hmin hdx hhdx
  simp only [headLt, decide_eq_false_iff_not] at hle
  have hx'm : x' ∈ pendAt (x :: rest) k.from.val k.to.val := by rw [hx']; exact List.mem_cons_self
  obtain ⟨hin, hports⟩ := List.mem_filter.1 hx'm
  simp only [Bool.and_eq_true, beq_iff_eq] at hports
  rcases List.mem_cons.1 hin with q | q
  · subst q
    exact ⟨k, hk, e, hports.1.symm, hports.2.symm⟩
  · have := (List.pairwise_cons.1 mid.sorted).1 x' q
    omega

/-- The rows of a pair with a pending row: the row at `next` is the first
pending row, and the rows after it are the pair's other pending rows. -/
theorem hold_front {held : List Held} {x : Held} {rest : List Held} {k : Key} {h : fictionet_network.Hold Packet}
    (HM : HoldMid held (x :: rest) k h) (hxf : k.from.val = x.packet.source)
    (hxt : k.to.val = x.target) :
    ∃ w, h.next.val < h.len.val ∧ h.rows.val[h.next.val]? = some (some w) ∧
      waitRow w = waitModel x ∧ heldAt held k.from.val k.to.val = [] ∧
      ((h.rows.val.take h.len.val).drop (h.next.val + 1)).map (Option.map waitRow) =
        (pendAt rest k.from.val k.to.val).map (fun x => some (waitModel x)) := by
  have hp := pendAt_on (rest := rest) ⟨hxf.symm, hxt.symm⟩
  have hnil : heldAt held k.from.val k.to.val = [] := by
    rcases HM.apart with q | q
    · exact q
    · rw [hp] at q; cases q
  have hrows := HM.rows
  rw [hnil, List.nil_append, hp] at hrows
  have hle := HM.le
  have hlt : h.next.val < (h.rows.val.take h.len.val).length := by
    rcases Nat.lt_or_ge h.next.val (h.rows.val.take h.len.val).length with q | q
    · exact q
    · rw [List.drop_eq_nil_of_le q] at hrows; simp at hrows
  rw [List.drop_eq_getElem_cons hlt] at hrows
  simp only [List.map_cons, List.cons.injEq] at hrows
  obtain ⟨e1, e2⟩ := hrows
  rw [List.length_take] at hlt
  rw [List.getElem_take] at e1
  cases hr : h.rows.val[h.next.val]'(by omega) with
  | none => rw [hr] at e1; simp at e1
  | some w =>
    rw [hr] at e1
    simp only [Option.map_some, Option.some.injEq] at e1
    refine ⟨w, by omega, ?_, e1, hnil, e2⟩
    rw [List.getElem?_eq_getElem (by omega), hr]

/-- One pending row handed over: the machine stands for the same model state
with one row less pending. -/
theorem mid_pop {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {x : Held} {rest : List Held} (mid : Mid c m u (x :: rest)) {k : Key}
    (hk : k ∈ m.config.windows.keys.val) (hxf : k.from.val = x.packet.source)
    (hxt : k.to.val = x.target) (ht : k.to.val < m.lanes.val.length)
    (m' : fictionet_network.Network Packet) (l' : fictionet_network.Lane Packet) (h' : fictionet_network.Hold Packet)
    (L1 : m'.lanes.val = m.lanes.val.set k.to.val l')
    (L2 : l'.rows = (m.lanes.val[k.to.val]).rows)
    (L3 : l'.scheduled = (m.lanes.val[k.to.val]).scheduled)
    (L4 : l'.held.val + 1 = (m.lanes.val[k.to.val]).held.val)
    (H1 : m'.holds.val = m.holds.val.set k.pair.val h') (H2 : HoldMid u.held rest k h')
    (H3 : h'.rows.val.length ≤ roomOf c k.to.val)
    (C7 : m'.drops_due.val.length ≤ m.drops_due.val.length)
    (hd : fictionet_network.Head) (cs nh : List fictionet_network.Head)
    (C1 : (contents m.drops_due.val m.dropping.val).Perm (hd :: cs)) (C2 : hd.pair = k.pair)
    (C3 : Heap headLt m'.drops_due.val m'.dropping.val)
    (C4 : (contents m'.drops_due.val m'.dropping.val).Perm (nh ++ cs))
    (C5 : pendAt rest k.from.val k.to.val = [] → nh = [])
    (C6 : ∀ y ys, pendAt rest k.from.val k.to.val = y :: ys →
      ∃ o : U64, nh = [⟨o, k.pair⟩] ∧ o.val = y.packet.ordinal)
    (N1 : m'.held.val + 1 = m.held.val)
    (N2 : m'.drops.malformed = m.drops.malformed ∧ m'.drops.unrouted = m.drops.unrouted ∧
      m'.drops.full = m.drops.full ∧ m'.drops.condition.val = m.drops.condition.val + 1)
    (F1 : m'.config = m.config) (F2 : m'.firsts = m.firsts) (F3 : m'.edges = m.edges)
    (F4 : m'.now = m.now) (F5 : m'.taken = m.taken) (F6 : m'.delivered = m.delivered) :
    Mid c m' u rest := by
  have keys := mid.config.windows.keys
  obtain ⟨d1, d2, d3, d4⟩ := mid.drops
  obtain ⟨n1, n2, n3, n4⟩ := N2
  have hheld := mid.held
  have other : ∀ k' ∈ m.config.windows.keys.val, k' ≠ k →
      ¬ (x.packet.source = k'.from.val ∧ x.target = k'.to.val) ∧ k.pair.val ≠ k'.pair.val :=
    fun k' hk' e1 => ⟨fun q => e1 (key_of_ports keys hk' hk (q.1.symm.trans hxf.symm)
      (q.2.symm.trans hxt.symm)),
      fun q => e1 (key_of_pair keys hk' hk (UScalar.eq_of_val_eq q.symm))⟩
  -- The heads before: the popped one and the others, one for each pair.
  have nd : (hd.pair.val :: cs.map (fun hd => hd.pair.val)).Nodup := by
    have := mid.heads_one
    rw [(C1.map _).nodup_iff] at this
    exact this
  obtain ⟨hnot, ndcs⟩ := List.nodup_cons.1 nd
  have old : ∀ hd' ∈ cs, hd' ∈ contents m.drops_due.val m.dropping.val := fun hd' q =>
    C1.symm.subset (List.mem_cons_of_mem _ q)
  have cs_key : ∀ hd' ∈ cs, ∀ k' ∈ m.config.windows.keys.val, k'.pair = hd'.pair → k' ≠ k := by
    intro hd' q k' _ e' e1
    subst e1
    exact hnot (List.mem_map.2 ⟨hd', q, by rw [C2, e']⟩)
  obtain ⟨cfg, lanes', firsts', holds', edges', dd, dr, at'', now', held', taken', del', drops'⟩ := m'
  simp only at L1 H1 C3 C4 C7 N1 n1 n2 n3 n4 F1 F2 F3 F4 F5 F6
  subst F1 F2 F3 F4 F5 F6
  refine ⟨mid.config, mid.room, ?_, ?_, mid.firsts, mid.edges, mid.now, mid.taken, mid.delivered,
    ⟨by show drops'.malformed.val = _; rw [n1]; exact d1,
     by show drops'.unrouted.val = _; rw [n2]; exact d2,
     by show drops'.full.val = _; rw [n3]; exact d3,
     by show drops'.condition.val + rest.length = _; rw [List.length_cons] at d4; omega⟩,
    ?_, ?_, ?_, (List.pairwise_cons.1 mid.sorted).2,
    fun h hh => mid.keyed h (List.mem_cons_of_mem _ hh),
    fun h hh => mid.ported h (List.mem_cons_of_mem _ hh), C3, ?_, ?_, ?_, ?_, ?_,
    Nat.le_trans C7 mid.marked_cap⟩
  · show lanes'.val.length = _
    rw [L1, List.length_set]; exact mid.lanes_len
  · show holds'.val.length = _
    rw [H1, List.length_set]; exact mid.holds_len
  · show held'.val = u.held.length + rest.length
    rw [List.length_cons] at hheld; omega
  · intro tg htg
    by_cases e1 : tg = k.to.val
    · subst e1
      have hg : lanes'.val[k.to.val]'htg = l' := get_set_eq L1 htg
      have LM := mid.lanes k.to.val ht
      show LaneMid _ rest k.to.val (lanes'.val[k.to.val]) (keyOf m.firsts k.to.val)
      rw [hg]
      refine ⟨by rw [L2, L3]; exact LM.heap, by rw [L2, L3]; exact LM.rows, ?_,
        by rw [L2]; exact LM.first⟩
      have := LM.held
      rw [pendFor_on hxt.symm] at this
      omega
    · obtain ⟨h'', eq⟩ := get_set_ne L1 (Ne.symm e1) htg
      have LMt := mid.lanes tg h''
      show LaneMid _ rest tg (lanes'.val[tg]) (keyOf m.firsts tg)
      rw [eq]
      refine ⟨LMt.heap, LMt.rows, ?_, LMt.first⟩
      have := LMt.held
      rw [pendFor_off (fun q => e1 (q.symm.trans hxt.symm))] at this
      exact this
  · intro k' hk' hp'
    by_cases e1 : k' = k
    · subst e1
      have hg : holds'.val[k'.pair.val]'hp' = h' := get_set_eq H1 hp'
      show HoldMid _ rest k' (holds'.val[k'.pair.val])
      rw [hg]; exact H2
    · obtain ⟨o1, o2⟩ := other k' hk' e1
      obtain ⟨h'', eq⟩ := get_set_ne H1 o2 hp'
      have HM' := mid.holds k' hk' h''
      show HoldMid _ rest k' (holds'.val[k'.pair.val])
      rw [eq]
      have hsame := pendAt_off (rest := rest) o1
      exact ⟨HM'.le, by rw [← hsame]; exact HM'.rows, by rw [← hsame]; exact HM'.apart,
        by rw [← hsame]; exact HM'.next⟩
  · show ((contents dd.val dr.val).map (fun hd => hd.pair.val)).Nodup
    rw [(C4.map _).nodup_iff, List.map_append]
    cases hq : pendAt rest k.from.val k.to.val with
    | nil => rw [C5 hq]; exact ndcs
    | cons y ys =>
      obtain ⟨o, hnh, _⟩ := C6 y ys hq
      rw [hnh]
      show (k.pair.val :: cs.map (fun hd => hd.pair.val)).Nodup
      rw [← C2]; exact nd
  · intro hd' hhd'
    rcases List.mem_append.1 (C4.subset hhd') with q | q
    · cases hq : pendAt rest k.from.val k.to.val with
      | nil => rw [C5 hq] at q; cases q
      | cons y ys =>
        obtain ⟨o, hnh, ho⟩ := C6 y ys hq
        rw [hnh] at q
        rw [List.mem_singleton.1 q]
        exact ⟨k, hk, rfl, y, ys, hq, ho⟩
    · obtain ⟨k', hk', e', x', r', hx', ho'⟩ := mid.heads_sound hd' (old hd' q)
      have e1 := cs_key hd' q k' hk' e'
      rw [pendAt_off (other k' hk' e1).1] at hx'
      exact ⟨k', hk', e', x', r', hx', ho'⟩
  · intro k' hk' hne'
    by_cases e1 : k' = k
    · subst e1
      cases hq : pendAt rest k'.from.val k'.to.val with
      | nil => exact absurd hq hne'
      | cons y ys =>
        obtain ⟨o, hnh, _⟩ := C6 y ys hq
        exact ⟨⟨o, k'.pair⟩, C4.symm.subset (List.mem_append_left _ (by rw [hnh]; simp)), rfl⟩
    · rw [← pendAt_off (x := x) (other k' hk' e1).1] at hne'
      obtain ⟨hd', hhd', e'⟩ := mid.heads_all k' hk' hne'
      rcases List.mem_cons.1 (C1.subset hhd') with q | q
      · subst q
        exact absurd (key_of_pair keys hk' hk (e'.symm.trans C2)) e1
      · exact ⟨hd', C4.symm.subset (List.mem_append_right _ q), e'⟩
  · intro tg htg
    by_cases e1 : tg = k.to.val
    · subst e1
      have hg : lanes'.val[k.to.val]'htg = l' := get_set_eq L1 htg
      show (lanes'.val[k.to.val]).rows.val.length ≤ _
      rw [hg, L2]; exact mid.lane_cap k.to.val ht
    · obtain ⟨h'', eq⟩ := get_set_ne L1 (Ne.symm e1) htg
      show (lanes'.val[tg]).rows.val.length ≤ _
      rw [eq]; exact mid.lane_cap tg h''
  · intro k' hk' hp'
    by_cases e1 : k' = k
    · subst e1
      have hg : holds'.val[k'.pair.val]'hp' = h' := get_set_eq H1 hp'
      show (holds'.val[k'.pair.val]).rows.val.length ≤ _
      rw [hg]; exact H3
    · obtain ⟨o1, o2⟩ := other k' hk' e1
      obtain ⟨h'', eq⟩ := get_set_ne H1 o2 hp'
      show (holds'.val[k'.pair.val]).rows.val.length ≤ _
      rw [eq]; exact mid.hold_cap k' hk' h''

/-! ## `drop_marked` -/

/-- With no row pending, no pair is marked. -/
theorem dropping_zero {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    (mid : Mid c m u []) : m.dropping.val = 0 := by
  rcases Nat.eq_zero_or_pos m.dropping.val with h | h
  · exact h
  · obtain ⟨hd, hhd⟩ := some_of_full mid.heads.full h
    obtain ⟨k, _, _, x, rest, hx, _⟩ := mid.heads_sound hd ((mem_contents _ _ _).2 ⟨0, h, hhd⟩)
    cases hx

/-- The parts `drop_marked`'s loop hands back. -/
abbrev DropParts := fictionet_network.setup.Config × alloc.vec.Vec (fictionet_network.Lane Packet) × fictionet_network.heap.Ranked U128 ×
  alloc.vec.Vec (fictionet_network.Hold Packet) × fictionet_network.heap.Ranked U128 × Usize × Usize × Time × U64 × U64 × U64 ×
  fictionet_network.Counts × List (fictionet_network.Dropped Packet) × alloc.vec.Vec (Option fictionet_network.Head)

/-- The network those parts make. -/
def ofDrop : DropParts → fictionet_network.Network Packet
  | (c, v, r, v1, r1, i, i1, t, i2, i3, i4, c1, _, back) =>
    { config := c, lanes := v, firsts := r, holds := v1, edges := r1, drops_due := back,
      dropping := i, «at» := i1, now := t, held := i2, taken := i3, delivered := i4, drops := c1 }

/-- The notes among those parts. -/
def notesOf : DropParts → List (fictionet_network.Dropped Packet)
  | (_, _, _, _, _, _, _, _, _, _, _, _, notes, _) => notes

/-- The note of a pending row, as shown. -/
def pendNote (h : Held) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (h.packet.bytes, NetworkSpec.DropReason.condition)

/-- What handing over the pending rows leaves: no row is pending, and the
notes have grown by the pending rows' notes, in order. -/
def Handed (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (u : NetworkSpec.State)
    (pend : List Held) (notes : List (fictionet_network.Dropped Packet)) (m' : fictionet_network.Network Packet)
    (notes' : List (fictionet_network.Dropped Packet)) : Prop :=
  Mid c m' u [] ∧ (∃ ds, notes' = notes ++ ds ∧ ds.map noteOf = pend.map pendNote) ∧
    m'.edges = m.edges ∧ m'.config = m.config ∧ m'.«at» = m.«at»

theorem drop_marked_loop_unfold (m : fictionet_network.Network Packet) (notes : List (fictionet_network.Dropped Packet)) :
    fictionet_network.Network.drop_marked_loop collect m notes =
      Std.bind (fictionet_network.Network.drop_marked_loop.body collect m notes) (fun r =>
        match r with
        | cont x => fictionet_network.Network.drop_marked_loop collect x.1 x.2
        | done x => ok x) := by
  unfold fictionet_network.Network.drop_marked_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

/-- The loop of `drop_marked` hands over every pending row, in the order
taken. -/
theorem drop_marked_loop_spec (c : NetworkSpec.Config) :
    ∀ (pend : List Held) (m : fictionet_network.Network Packet) (u : NetworkSpec.State)
      (notes : List (fictionet_network.Dropped Packet)), Mid c m u pend → u.drops.total ≤ U64.max →
      fictionet_network.Network.drop_marked_loop collect m notes ⦃ x =>
        Handed c m u pend notes (ofDrop x) (notesOf x) ⦄ := by
  intro pend
  induction pend with
  | nil =>
    intro m u notes mid hb
    have hd0 := dropping_zero mid
    rw [drop_marked_loop_unfold]
    simp only [fictionet_network.Network.drop_marked_loop.body]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    step with pop_spec fictionet_network.Head.Insts.Fictionet_networkHeapBefore headLt head_order head_pure _
      m.dropping mid.heads as ⟨res, hzero, hsome⟩
    obtain ⟨o1, s1⟩ := res
    obtain ⟨ho, hs⟩ := hzero hd0
    simp only at ho hs
    subst ho hs
    show spec (Std.bind (ok (done _)) _) _
    simp only [bind_ok]
    refine (spec_ok _).2 ?_
    exact ⟨mid, ⟨[], by rw [List.append_nil]; rfl, rfl⟩, rfl, rfl, rfl⟩
  | cons x rest ih =>
    intro m u notes mid hb
    have hpos := dropping_pos mid
    rw [drop_marked_loop_unfold]
    simp only [fictionet_network.Network.drop_marked_loop.body]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    -- One round hands over the first pending row; the rest is the loop again.
    refine WP.spec_bind (Pₘ := fun r => ∃ m' d, r = cont (m', notes ++ [d]) ∧ Mid c m' u rest ∧
      noteOf d = pendNote x ∧ m'.edges = m.edges ∧ m'.config = m.config ∧ m'.«at» = m.«at») ?_ ?_
    swap
    · rintro r ⟨m', d, rfl, M', hd', F1, F2, F3⟩
      simp only
      apply WP.spec_mono (ih m' u (notes ++ [d]) M' hb)
      rintro y ⟨My, ⟨ds, e1, e2⟩, G1, G2, G3⟩
      exact ⟨My, ⟨d :: ds, by rw [e1, List.append_assoc]; rfl,
        by rw [List.map_cons, List.map_cons, e2, hd']⟩, G1.trans F1, G2.trans F2, G3.trans F3⟩
    step with pop_spec fictionet_network.Head.Insts.Fictionet_networkHeapBefore headLt head_order head_pure _
      m.dropping mid.heads as ⟨o1, s1, hzero, hsome⟩
    obtain ⟨hd, ho, heap1, perm1, least1, len1⟩ := hsome hpos
    subst ho
    have rows_val : m.drops_due.slice.val = m.drops_due.val := rfl
    rw [rows_val] at perm1 least1 len1
    have hmem : hd ∈ contents m.drops_due.val m.dropping.val := perm1.mem_iff.2 (by simp)
    obtain ⟨k, hk, hkp, hxf, hxt⟩ := head_first mid hd hmem least1
    obtain ⟨hord, hpr⟩ := hd
    simp only at hkp
    subst hkp
    have hp := mid.pair_lt hk
    have HM := mid.holds k hk hp
    generalize hhold : m.holds.val[k.pair.val]'hp = hold at HM
    obtain ⟨w, hnl, hrow, hw, hnil, htail⟩ := hold_front HM hxf hxt
    obtain ⟨hrl, hrow'⟩ := get_of_some hrow
    have hle := HM.le
    have hsetv : ∀ a : fictionet_network.Hold Packet, (m.holds.set k.pair a).val = m.holds.val.set k.pair.val a := by
      intro a; simp
    have hrset : (hold.rows.set hold.next none).val = hold.rows.val.set hold.next.val none := by simp
    show spec (Std.bind (m.dropping - 1#usize) _) _
    step as ⟨i, hi⟩
    step as ⟨h, hh⟩
    rw [hhold] at hh
    subst hh
    step as ⟨h1, back, e1, e2⟩
    rw [hhold] at e1
    subst e1 e2
    step as ⟨o1, back1, e3, e4⟩
    subst e4
    rw [hrow'] at e3
    subst e3
    step as ⟨i1, hi1⟩
    step as ⟨h2, hh2⟩
    have hh2' : h2 = ⟨h1.rows.set h1.next none, h1.len, h1.next⟩ := by
      rw [hh2]; simp
    subst hh2'
    -- Whether the pair has another pending row.
    refine WP.spec_bind (Pₘ := fun r => r.1 = ({ slice := s1 } : alloc.vec.Vec (Option fictionet_network.Head)) ∧
      ((pendAt rest k.from.val k.to.val = [] ∧ r.2 = none) ∨
       (∃ y ys, pendAt rest k.from.val k.to.val = y :: ys ∧
          ∃ o : U64, r.2 = some o ∧ o.val = y.packet.ordinal))) ?_ ?_
    · split
      · rename_i hlt
        have hlt' : h1.next.val + 1 < h1.len.val := by scalar_tac
        have hl2 : h1.next.val + 1 < (h1.rows.val.take h1.len.val).length := by
          rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hl2, List.getElem_take] at htail
        cases hq : pendAt rest k.from.val k.to.val with
        | nil => rw [hq] at htail; simp at htail
        | cons y ys =>
          rw [hq] at htail
          simp only [List.map_cons, List.cons.injEq] at htail
          obtain ⟨q1, _⟩ := htail
          cases hr2 : h1.rows.val[h1.next.val + 1]'(by omega) with
          | none => rw [hr2] at q1; simp at q1
          | some w2 =>
            rw [hr2] at q1
            simp only [Option.map_some, Option.some.injEq] at q1
            step as ⟨o3, ho3⟩
            have ho3' : o3 = some w2 := by
              rw [ho3]; simp [hi1, hr2]
            subst ho3'
            exact (spec_ok _).2 ⟨rfl, .inr ⟨y, ys, rfl, w2.ordinal, rfl, congrArg (fun p => p.1) q1⟩⟩
      · rename_i hge
        have hge' : h1.len.val ≤ h1.next.val + 1 := by scalar_tac
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at htail
        have hq : pendAt rest k.from.val k.to.val = [] := by
          cases hq : pendAt rest k.from.val k.to.val with
          | nil => rfl
          | cons y ys => rw [hq] at htail; simp at htail
        exact (spec_ok _).2 ⟨rfl, .inl ⟨hq, rfl⟩⟩
    · rintro ⟨v2, following⟩ ⟨hv2, hfol⟩
      simp only at hv2 hfol
      subst hv2
      show spec (Std.bind _ _) _
      -- The pair's rows and the heads after this row.
      refine WP.spec_bind (Pₘ := fun r => ∃ h' nh, r.1.val = m.holds.val.set k.pair.val h' ∧
        HoldMid u.held rest k h' ∧ Heap headLt r.2.1.val r.2.2.val ∧
        (contents r.2.1.val r.2.2.val).Perm (nh ++ contents s1.val (m.dropping.val - 1)) ∧
        (pendAt rest k.from.val k.to.val = [] → nh = []) ∧
        (∀ y ys, pendAt rest k.from.val k.to.val = y :: ys →
          ∃ o : U64, nh = [⟨o, k.pair⟩] ∧ o.val = y.packet.ordinal) ∧
        h'.rows.val.length = h1.rows.val.length ∧
        r.2.1.val.length ≤ m.drops_due.val.length) ?_ ?_
      · rcases hfol with ⟨hq, hf⟩ | ⟨y, ys, hq, o, hf, ho⟩
        · subst hf
          show spec (Std.bind _ _) _
          step as ⟨h3, back2, e5, e6⟩
          subst e6
          have e5' : h3 = ⟨h1.rows.set h1.next none, h1.len, h1.next⟩ := by rw [e5]; simp
          subst e5'
          step as ⟨h4, back3, e7, e8⟩
          subst e8
          have e7' : h4 = ⟨h1.rows.set h1.next none, 0#usize, h1.next⟩ := by rw [e7]; simp
          subst e7'
          refine ⟨⟨h1.rows.set h1.next none, 0#usize, 0#usize⟩, [], ?_, ?_, ?_, ?_, fun _ => rfl, ?_,
            ?_, ?_⟩
          · simp
          · refine ⟨Nat.zero_le _, ?_, .inl hnil, fun _ => rfl⟩
            show List.map (Option.map waitRow) (((h1.rows.set h1.next none).val.take 0).drop 0) = _
            rw [List.take_zero, hnil, hq]; rfl
          · show Heap headLt s1.val i.val
            rw [hi]; exact heap1
          · show (contents s1.val i.val).Perm _
            rw [hi]; exact List.Perm.refl _
          · intro y ys q; rw [hq] at q; cases q
          · show (h1.rows.set h1.next none).val.length = _
            rw [hrset, List.length_set]
          · show s1.val.length ≤ _
            exact Nat.le_of_eq len1
        · subst hf
          show spec (Std.bind _ _) _
          step as ⟨h3, back2, e5, e6⟩
          subst e6
          have e5' : h3 = ⟨h1.rows.set h1.next none, h1.len, h1.next⟩ := by rw [e5]; simp
          subst e5'
          have hib : i.val < Usize.max := by
            have := usize_le m.dropping
            omega
          step with push_spec fictionet_network.Head.Insts.Fictionet_networkHeapBefore headLt head_order head_pure
            ({ slice := s1 } : alloc.vec.Vec (Option fictionet_network.Head)) i ⟨o, k.pair⟩
            (by rw [hi]; exact heap1) hib as ⟨v5, p1, p2, p3⟩
          step as ⟨i3, hi3⟩
          refine ⟨⟨h1.rows.set h1.next none, h1.len, i1⟩, [⟨o, k.pair⟩], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · simp
          · refine ⟨?_, ?_, .inl hnil, fun q => ?_⟩
            · show h1.len.val ≤ (h1.rows.set h1.next none).val.length
              rw [hrset, List.length_set]; exact hle
            · show List.map (Option.map waitRow)
                (((h1.rows.set h1.next none).val.take h1.len.val).drop i1.val) = _
              rw [hrset, List.take_set, List.drop_set_of_lt (by omega), hnil, List.nil_append, hi1]
              exact htail
            · rw [hq] at q; cases q
          · show Heap headLt v5.val i3.val
            rw [hi3]; exact p1
          · show (contents v5.val i3.val).Perm _
            rw [hi3]
            refine p2.trans ?_
            rw [hi]
            exact List.perm_append_comm
          · intro q; rw [hq] at q; cases q
          · intro y' ys' q
            rw [hq] at q
            cases q
            exact ⟨o, rfl, ho⟩
          · show (h1.rows.set h1.next none).val.length = _
            rw [hrset, List.length_set]
          · have hdl := mid.heads.le
            show v5.val.length ≤ _
            rw [p3]
            show max s1.val.length (i.val + 1) ≤ _
            omega
      · rintro ⟨v3, v4, i2⟩ ⟨h', nh, B1, B2, B3, B4, B5, B6, B7, B8⟩
        simp only at B1 B3 B4 B8
        show spec (Std.bind _ _) _
        obtain ⟨hpl, hto, _, _⟩ := mid.config.windows.keys.answer k hk
        have ht : k.to.val < m.lanes.val.length := by
          rw [mid.lanes_len, hxt]; exact mid.ported x List.mem_cons_self
        have LM := mid.lanes k.to.val ht
        have hl1 : 1 ≤ (m.lanes.val[k.to.val]).held.val := by
          have := LM.held
          rw [pendFor_on hxt.symm] at this
          omega
        have hm1 : 1 ≤ m.held.val := by
          have := mid.held
          rw [List.length_cons] at this
          omega
        obtain ⟨d1, d2, d3, d4⟩ := mid.drops
        have htot : (countsOf m.drops).total < U64.max := by
          have h1' : (countsOf m.drops).total = m.drops.malformed.val + m.drops.unrouted.val +
            m.drops.full.val + m.drops.condition.val := rfl
          have h2' : u.drops.total = u.drops.malformed + u.drops.unrouted + u.drops.full +
            u.drops.condition := rfl
          rw [List.length_cons] at d4
          omega
        step with config_target_spec m.config k.pair hpl as ⟨target, htarget⟩
        rw [hto] at htarget
        subst htarget
        step as ⟨l, back4, e9, e10⟩
        subst e9 e10
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step with count_spec m.drops fictionet_network.Reason.Condition htot as ⟨cnt, hcnt⟩
        simp only [collect, bind_ok]
        refine (spec_ok _).2 ⟨_, _, rfl, ?_, ?_, rfl, rfl, rfl⟩
        · refine mid_pop mid hk hxf hxt ht _
            ⟨(m.lanes.val[k.to.val]).rows, (m.lanes.val[k.to.val]).scheduled, i3⟩ h' ?_ rfl rfl ?_ B1 B2
            (by have := mid.hold_cap k hk hp; rw [hhold] at this; rw [B7]; exact this) B8
            ⟨hord, k.pair⟩ _ nh perm1 rfl B3 B4 B5 B6 ?_ ⟨?_, ?_, ?_, ?_⟩ rfl rfl rfl rfl rfl rfl
          · simp
          · show i3.val + 1 = (m.lanes.val[k.to.val]).held.val
            omega
          · show i4.val + 1 = m.held.val
            omega
          · exact UScalar.eq_of_val_eq (congrArg (fun x => x.malformed) hcnt)
          · exact UScalar.eq_of_val_eq (congrArg (fun x => x.unrouted) hcnt)
          · exact UScalar.eq_of_val_eq (congrArg (fun x => x.full) hcnt)
          · exact congrArg (fun x => x.condition) hcnt
        · have hbytes : bytesOf w.packet = x.packet.bytes := congrArg (fun p => p.2.1) hw
          show (bytesOf w.packet, NetworkSpec.DropReason.condition) = (x.packet.bytes, _)
          rw [hbytes]

/-- `drop_marked` hands over every pending row, in the order taken. -/
theorem drop_marked_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (u : NetworkSpec.State)
    (pend : List Held) (notes : List (fictionet_network.Dropped Packet)) (mid : Mid c m u pend)
    (hb : u.drops.total ≤ U64.max) :
    fictionet_network.Network.drop_marked collect m notes ⦃ x => Handed c m u pend notes x.1 x.2 ⦄ := by
  unfold fictionet_network.Network.drop_marked
  step with drop_marked_loop_spec c pend m u notes mid hb
    as ⟨c1, v, r, v1, r1, i, i1, t, i2, i3, i4, c2, notes1, back, hx⟩
  exact hx

/-! ## `advance` -/

theorem total_bound (n : Nat) (h : n < NetworkSpec.Limit) : n ≤ U64.max := by
  unfold NetworkSpec.Limit at h
  scalar_tac

/-- `settle` then `drop_marked`, with the clock already at `t'`. -/
theorem advance_at (c : NetworkSpec.Config) (valid : c.Valid) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (t' : Time)
    (le : s.now ≤ tval t') (notes : List (fictionet_network.Dropped Packet)) :
    (do
      let self1 ← fictionet_network.Network.settle { m with now := t' }
      fictionet_network.Network.drop_marked collect self1 notes) ⦃ x =>
      Inv c x.1 (NetworkSpec.advance s (tval t')).1 ∧
      (∃ ds, x.2 = notes ++ ds ∧ ds.map noteOf = (NetworkSpec.advance s (tval t')).2.map shown) ∧
      x.1.config = m.config ∧ x.1.«at» = m.«at» ⦄ := by
  have st := settling_of_inv inv t'
  have rA := NetReach.advance r (tval t')
  have hb : (NetworkSpec.advance s (tval t')).1.drops.total ≤ U64.max := by
    have gA := (NetReach.good rA).counted
    have tA := NetReach.taken_lt rA
    unfold NetworkSpec.Accounted at gA
    exact total_bound _ (by omega)
  step with settle_spec c valid { m with now := t' } s r nonePair st le as ⟨m1, M1, E1, G1, G2, G3⟩
  have M1' : Mid c m1 (NetworkSpec.advance s (tval t')).1 (s.held.filter (dropsNow c (tval t'))) := M1
  have E1' : EdgesAt c m1 (NetworkSpec.advance s (tval t')).1 := E1
  apply WP.spec_mono (drop_marked_spec c m1 _ _ notes M1' hb)
  rintro ⟨m2, notes2⟩ ⟨M2, ⟨ds, e1, e2⟩, H1, H2, H3⟩
  simp only at M2 e1 H1 H2 H3
  refine ⟨inv_of_mid M2 ?_, ⟨ds, e1, ?_⟩, H2.trans G1, H3.trans G2⟩
  · intro k hk
    rw [H2] at hk
    rw [H1]
    exact E1' k hk
  · rw [e2, advance_closed, (NetReach.good r).config, Nat.max_eq_right le, List.map_map]
    rfl

/-- `advance` refines the spec's `advance`: the machine stands for the spec's
next state, and the notes handed over are the spec's, in order. -/
theorem advance_spec (c : NetworkSpec.Config) (valid : c.Valid) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s)
    (now : Time) (notes : List (fictionet_network.Dropped Packet)) :
    fictionet_network.Network.advance collect m now notes ⦃ x =>
      Inv c x.1 (NetworkSpec.advance s (tval now)).1 ∧
      (∃ ds, x.2 = notes ++ ds ∧ ds.map noteOf = (NetworkSpec.advance s (tval now)).2.map shown) ∧
      x.1.config = m.config ∧ x.1.«at» = m.«at» ⦄ := by
  have hnow : tval m.now = s.now := inv.now
  unfold fictionet_network.Network.advance
  show spec (Std.bind (ite (m.now < now) _ _) _) _
  split
  · rename_i hlt
    have hlt' : tval m.now < tval now := by unfold tval; scalar_tac
    simp only [bind_ok]
    exact advance_at c valid m s inv r now (by rw [← hnow]; exact Nat.le_of_lt hlt') notes
  · rename_i hge
    have hge' : tval now ≤ tval m.now := by unfold tval; scalar_tac
    simp only [bind_ok]
    rw [advance_same s (tval now) (tval m.now)
      (by rw [← hnow, Nat.max_eq_left hge', Nat.max_self])]
    exact advance_at c valid m s inv r m.now (Nat.le_of_eq hnow.symm) notes

#print axioms drop_marked_loop_spec
#print axioms drop_marked_spec
#print axioms advance_spec

end NetAdvance
