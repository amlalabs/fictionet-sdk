module

public import NetBasics

@[expose] public section

/-! # Letting a pair's rows go

`Network::release` and its loop, on the machine alone, for every input: each
row a pair holds goes into the heap of the link to `target`, due `extra`
after the later of the clock and its time by the links. The link's count of
held packets stays, its key in `firsts` stays the due time of its first row,
and the pair is left holding nothing. Nothing else changes.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeline NetHeap NetRanked NetModel NetBasics

namespace NetRelease

/-- The parts a loop of the network hands back. -/
abbrev Parts := net.setup.Config × alloc.vec.Vec (net.Lane Packet) × heap.Ranked U128 ×
  alloc.vec.Vec (net.Hold Packet) × heap.Ranked U128 × alloc.vec.Vec (Option net.Head) × Usize ×
  Usize × Time × U64 × U64 × U64 × net.Counts

/-- The network those parts make. -/
def ofParts (x : Parts) : net.Network Packet :=
  { config := x.1, lanes := x.2.1, firsts := x.2.2.1, holds := x.2.2.2.1, edges := x.2.2.2.2.1,
    drops_due := x.2.2.2.2.2.1, dropping := x.2.2.2.2.2.2.1, «at» := x.2.2.2.2.2.2.2.1,
    now := x.2.2.2.2.2.2.2.2.1, held := x.2.2.2.2.2.2.2.2.2.1, taken := x.2.2.2.2.2.2.2.2.2.2.1,
    delivered := x.2.2.2.2.2.2.2.2.2.2.2.1, drops := x.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- The rows of a pair from row `at'` on. -/
def freed (rows : List (Option (net.Waiting Packet))) (len at' : Nat) : List (net.Waiting Packet) :=
  ((rows.take len).drop at').filterMap id

/-- A row let go at `t` with `extra` more delay, as a scheduled row. -/
def dueVal (t extra : Nat) (w : net.Waiting Packet) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (w.ordinal.val, bytesOf w.packet, max w.base.val t + extra, w.source.val)

theorem freed_done (rows : List (Option (net.Waiting Packet))) (len at' : Nat) (h : len ≤ at') :
    freed rows len at' = [] := by
  unfold freed
  rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
  rfl

theorem freed_step (rows : List (Option (net.Waiting Packet))) (len at' : Nat) (h1 : at' < len)
    (h2 : len ≤ rows.length) (x : Option (net.Waiting Packet)) :
    freed rows len at' =
      (rows[at']'(by omega)).toList ++ freed (rows.set at' x) len (at' + 1) := by
  unfold freed
  have hl : at' < (rows.take len).length := by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hl, List.filterMap_cons, List.getElem_take, List.take_set,
    List.drop_set_of_lt (by omega)]
  cases rows[at'] <;> rfl

theorem tval_le (t : Time) : tval t ≤ U64.max := by unfold tval; scalar_tac

theorem u64_le (x : U64) : x.val ≤ U64.max := by scalar_tac

theorem two_u64 : U64.max + U64.max ≤ U128.max := by scalar_tac

/-- A pair with row `at'` taken out. -/
def without (h : net.Hold Packet) (at' : Usize) : net.Hold Packet :=
  { rows := h.rows.set at' none, len := h.len, next := h.next }

/-- Each row's time by the links leaves room for a clock time and a delay. -/
def Fits (ws : List (net.Waiting Packet)) : Prop := ∀ w ∈ ws, w.base.val + U64.max ≤ U128.max

/-- What letting go the rows of `hold` from row `at'` on leaves: `m'` is `m`
with those rows in the heap of `lane`. -/
def Released (m : net.Network Packet) (n pair target extra at' : Nat) (lane : net.Lane Packet)
    (hold : net.Hold Packet) (m' : net.Network Packet) : Prop :=
  ∃ (l' : net.Lane Packet) (ds : List (net.Due Packet)) (h' : net.Hold Packet),
    m'.lanes.val = m.lanes.val.set target l' ∧
    l'.held = lane.held ∧
    l'.scheduled.val = lane.scheduled.val + ds.length ∧
    l'.rows.val.length = max lane.rows.val.length (lane.scheduled.val + ds.length) ∧
    Heap dueLt l'.rows.val l'.scheduled.val ∧
    (contents l'.rows.val l'.scheduled.val).Perm (contents lane.rows.val lane.scheduled.val ++ ds) ∧
    ds.map dueRow = (freed hold.rows.val hold.len.val at').map (dueVal (tval m.now) extra) ∧
    RInv u128Lt m'.firsts n ∧
    (∀ j, j ≠ target → keyOf m'.firsts j = keyOf m.firsts j) ∧
    (keyOf m'.firsts target).map (·.val) = (get l'.rows.val 0).map (fun d => d.deadline.val) ∧
    m'.holds.val = m.holds.val.set pair h' ∧ h'.len = hold.len ∧ h'.next = hold.next ∧
    h'.rows.val.length = hold.rows.val.length ∧
    m'.config = m.config ∧ m'.edges = m.edges ∧ m'.drops_due = m.drops_due ∧
    m'.dropping = m.dropping ∧ m'.«at» = m.«at» ∧ m'.now = m.now ∧ m'.held = m.held ∧
    m'.taken = m.taken ∧ m'.delivered = m.delivered ∧ m'.drops = m.drops

theorem get_of_some {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    ∃ hi : i < l.length, l[i] = x := by
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with q | q
    · exact q
    · rw [List.getElem?_eq_none q] at h; cases h
  rw [List.getElem?_eq_getElem hi] at h
  exact ⟨hi, Option.some.inj h⟩

theorem set_same {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l = l.set i x := by
  obtain ⟨hi, e⟩ := get_of_some h
  subst e
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · rename_i e
    subst e
    simp [hi]
  · rfl

/-- `schedule`, for the link named by its row. -/
theorem schedule_at (m : net.Network Packet) (target : Usize) (row : net.Due Packet) (n : Nat)
    (lane : net.Lane Packet) (hl : m.lanes.val[target.val]? = some lane) (hn : target.val < n)
    (heap : Heap dueLt lane.rows.val lane.scheduled.val) (room : lane.scheduled.val < Usize.max)
    (firsts : RInv u128Lt m.firsts n) :
    net.Network.schedule m target row ⦃ m' =>
      ∃ l' : net.Lane Packet,
        m'.lanes.val = m.lanes.val.set target.val l' ∧
        l'.held = lane.held ∧
        l'.scheduled.val = lane.scheduled.val + 1 ∧
        l'.rows.val.length = max lane.rows.val.length (lane.scheduled.val + 1) ∧
        Heap dueLt l'.rows.val l'.scheduled.val ∧
        (contents l'.rows.val l'.scheduled.val).Perm
          (contents lane.rows.val lane.scheduled.val ++ [row]) ∧
        RInv u128Lt m'.firsts n ∧
        (∀ j, keyOf m'.firsts j =
          if j = target.val then (get l'.rows.val 0).map (fun d => d.deadline) else keyOf m.firsts j) ∧
        m'.config = m.config ∧ m'.holds = m.holds ∧ m'.edges = m.edges ∧
        m'.drops_due = m.drops_due ∧ m'.dropping = m.dropping ∧ m'.«at» = m.«at» ∧
        m'.now = m.now ∧ m'.held = m.held ∧ m'.taken = m.taken ∧
        m'.delivered = m.delivered ∧ m'.drops = m.drops ⦄ := by
  obtain ⟨ht, e⟩ := get_of_some hl
  subst e
  exact schedule_spec m target row n ht hn heap room firsts

theorem release_loop_unfold (m : net.Network Packet) (pair : Usize) (extra : U64) (target at' : Usize) :
    net.Network.release_loop m pair extra target at' =
      Std.bind (net.Network.release_loop.body pair extra target m at') (fun r =>
        match r with
        | cont x => net.Network.release_loop x.1 pair extra target x.2
        | done x => ok x) := by
  unfold net.Network.release_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

/-- The loop of `release` lets go every row of the pair from row `at'` on. -/
theorem release_loop_spec (pair : Usize) (extra : U64) (target : Usize) (n : Nat)
    (hn : target.val < n) :
    ∀ (k : Nat) (m : net.Network Packet) (at' : Usize) (lane : net.Lane Packet)
      (hold : net.Hold Packet),
      hold.len.val - at'.val = k →
      m.lanes.val[target.val]? = some lane → m.holds.val[pair.val]? = some hold →
      hold.len.val ≤ hold.rows.val.length → at'.val ≤ hold.len.val →
      Heap dueLt lane.rows.val lane.scheduled.val →
      lane.scheduled.val + (hold.len.val - at'.val) ≤ Usize.max →
      RInv u128Lt m.firsts n →
      (keyOf m.firsts target.val).map (·.val) = (get lane.rows.val 0).map (fun d => d.deadline.val) →
      Fits (freed hold.rows.val hold.len.val at'.val) →
      net.Network.release_loop m pair extra target at' ⦃ x =>
        Released m n pair.val target.val extra.val at'.val lane hold (ofParts x) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro m at' lane hold hk hl hh hlen hat heap room firsts first base
    rw [release_loop_unfold]
    simp only [net.Network.release_loop.body]
    have hp : pair.val < m.holds.val.length := by
      rcases Nat.lt_or_ge pair.val m.holds.val.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hh; cases hh
    obtain ⟨_, hhold⟩ := get_of_some hh
    step as ⟨h, hh1⟩
    rw [hhold] at hh1; subst hh1
    split
    · rename_i hlt
      have : at'.val < h.len.val := by scalar_tac
      omega
    · simp only [bind_ok, spec_ok]
      refine ⟨lane, [], h, set_same hl, rfl, by simp,
        by have := heap.le; rw [List.length_nil, Nat.add_zero]; omega, heap,
        List.Perm.of_eq (List.append_nil _).symm,
        ?_, firsts, fun _ _ => rfl, first, set_same hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
      rw [freed_done _ _ _ (by omega)]; rfl
  | succ k ih =>
    intro m at' lane hold hk hl hh hlen hat heap room firsts first base
    rw [release_loop_unfold]
    simp only [net.Network.release_loop.body]
    have hp : pair.val < m.holds.val.length := by
      rcases Nat.lt_or_ge pair.val m.holds.val.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hh; cases hh
    obtain ⟨_, hhold⟩ := get_of_some hh
    step as ⟨h, hh1⟩
    rw [hhold] at hh1; subst hh1
    split
    · rename_i hlt
      have hlt' : at'.val < h.len.val := by scalar_tac
      step as ⟨hb, e1, e2⟩
      obtain ⟨h1, back⟩ := hb
      simp only at e1 e2
      rw [hhold] at e1; subst e1 e2
      step as ⟨ob, e3, e4⟩
      obtain ⟨o, back1⟩ := ob
      simp only at e3 e4
      subst e4
      obtain ⟨ht, _⟩ := get_of_some hl
      have hr1 : (h1.rows.set at' none).val = h1.rows.val.set at'.val none := by simp
      have hv1 : ∀ x : net.Hold Packet, (m.holds.set pair x).val = m.holds.val.set pair.val x := by
        intro x; simp
      have hfs := freed_step h1.rows.val h1.len.val at'.val hlt' hlen none
      cases o with
      | none =>
        have hrow : h1.rows.val[at'.val]'(by omega) = none := e3.symm
        have q1 : (without h1 at').len = h1.len := rfl
        have q2 : (without h1 at').next = h1.next := rfl
        have q3 : (without h1 at').rows.val = h1.rows.val.set at'.val none := hr1
        have hfn : freed h1.rows.val h1.len.val at'.val =
            freed (without h1 at').rows.val (without h1 at').len.val (at'.val + 1) := by
          rw [q1, q3, hfs, hrow]; rfl
        have hget : (m.holds.set pair (without h1 at')).val[pair.val]? = some (without h1 at') := by
          rw [hv1]; simp [hp]
        have base1 : Fits (freed (without h1 at').rows.val (without h1 at').len.val (at'.val + 1)) := by
          rw [← hfn]; exact base
        clear base
        step as ⟨at1, hat1⟩
        rw [← hat1] at base1 hfn
        apply WP.spec_mono (ih { m with holds := m.holds.set pair (without h1 at') } at1 lane (without h1 at')
          (by rw [q1, hat1]; omega) hl hget
          (by rw [q1, q3, List.length_set]; exact hlen) (by rw [q1, hat1]; omega) heap
          (by rw [q1, hat1]; omega) firsts first base1)
        rintro x ⟨l', ds, h', L1, L2, L3, LR, L4, L5, L6, L7, L8, L9, H1, H2, H3, H4, F⟩
        refine ⟨l', ds, h', L1, L2, L3, LR, L4, L5, ?_, L7, L8, L9, ?_, H2.trans q1, H3.trans q2, ?_, F⟩
        · rw [hfn]
          exact L6
        · rw [H1]
          show (m.holds.set pair (without h1 at')).val.set pair.val h' = _
          rw [hv1, List.set_set]
        · rw [H4, q3, List.length_set]
      | some w =>
        have hrow : h1.rows.val[at'.val]'(by omega) = some w := e3.symm
        have q1 : (without h1 at').len = h1.len := rfl
        have q2 : (without h1 at').next = h1.next := rfl
        have q3 : (without h1 at').rows.val = h1.rows.val.set at'.val none := hr1
        have hfc : freed h1.rows.val h1.len.val at'.val =
            w :: freed (without h1 at').rows.val (without h1 at').len.val (at'.val + 1) := by
          rw [q1, q3, hfs, hrow]; rfl
        have hget : (m.holds.set pair (without h1 at')).val[pair.val]? = some (without h1 at') := by
          rw [hv1]; simp [hp]
        have hwb : w.base.val + U64.max ≤ U128.max := base w (by rw [hfc]; exact List.mem_cons_self)
        have base1 : Fits (freed (without h1 at').rows.val (without h1 at').len.val (at'.val + 1)) := by
          intro w' hw
          exact base w' (by rw [hfc]; exact List.mem_cons_of_mem _ hw)
        clear base
        have hnb := tval_le m.now
        have hxb := u64_le extra
        have h2b := two_u64
        step with later_spec as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        have h1v : i1.val = extra.val := by rw [hi1]; exact U64.cast_U128_val_eq _
        step with U128.add_spec (x := i) (y := i1) (by omega) as ⟨due, hdue⟩
        step with schedule_at
          { m with holds := m.holds.set pair ⟨h1.rows.set at' none, h1.len, h1.next⟩ }
          target _ n lane hl hn
          heap (by omega) firsts
          as ⟨m3, l1, S1, S2, S3, SR, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17, S18⟩
        step as ⟨at1, hat1⟩
        rw [← hat1] at base1 hfc
        apply WP.spec_mono (ih m3 at1 l1 (without h1 at') (by rw [q1, hat1]; omega)
          (by rw [S1]; simp [ht])
          (by rw [S9]; exact hget)
          (by rw [q1, q3, List.length_set]; exact hlen) (by rw [q1, hat1]; omega) S4
          (by rw [q1, hat1, S3]; omega) S6
          (by rw [S7 target.val, iteT rfl, Option.map_map]; rfl) base1)
        rintro x ⟨l', ds, h', L1, L2, L3, LR, L4, L5, L6, L7, L8, L9, H1, H2, H3, H4,
          F1, F2, F3, F4, F5, F6, F7, F8, F9, F10⟩
        refine ⟨l', { packet := w.packet, source := w.source, ordinal := w.ordinal, deadline := due } :: ds, h', ?_, L2.trans S2,
          ?_, ?_, L4, ?_, ?_, L7, ?_, L9, ?_, H2.trans q1, H3.trans q2, ?_, F1.trans S8, F2.trans S10,
          F3.trans S11, F4.trans S12, F5.trans S13, F6.trans S14, F7.trans S15, F8.trans S16,
          F9.trans S17, F10.trans S18⟩
        · rw [L1, S1, List.set_set]
        · rw [L3, S3, List.length_cons]; omega
        · rw [LR, SR, S3, List.length_cons]; omega
        · refine L5.trans ((S5.append_right ds).trans ?_)
          rw [List.append_assoc]; rfl
        · rw [hfc, List.map_cons, List.map_cons, L6, S14]
          simp [dueRow, dueVal, hdue, hi, h1v]
        · intro j hj
          rw [L8 j hj, S7 j, iteF hj]
        · rw [H1, S9]
          show (m.holds.set pair (without h1 at')).val.set pair.val h' = _
          rw [hv1, List.set_set]
        · rw [H4, q3, List.length_set]
    · rename_i hge
      have : ¬ at'.val < h.len.val := by scalar_tac
      omega

/-- `release` lets go every row a pair holds and leaves the pair empty. -/
theorem release_spec (m : net.Network Packet) (pair : Usize) (extra : U64) (n : Nat)
    (lane : net.Lane Packet) (hold : net.Hold Packet)
    (hpair : pair.val < m.config.windows.pairs.val.length)
    (hl : m.lanes.val[(m.config.windows.pairs.val[pair.val]).to.val]? = some lane)
    (hh : m.holds.val[pair.val]? = some hold)
    (hn : (m.config.windows.pairs.val[pair.val]).to.val < n)
    (hlen : hold.len.val ≤ hold.rows.val.length)
    (heap : Heap dueLt lane.rows.val lane.scheduled.val)
    (room : lane.scheduled.val + hold.len.val ≤ Usize.max)
    (firsts : RInv u128Lt m.firsts n)
    (first : (keyOf m.firsts (m.config.windows.pairs.val[pair.val]).to.val).map (·.val) =
      (get lane.rows.val 0).map (fun d => d.deadline.val))
    (base : Fits (freed hold.rows.val hold.len.val 0)) :
    net.Network.release m pair extra ⦃ m' =>
      ∃ (l' : net.Lane Packet) (ds : List (net.Due Packet)) (h' : net.Hold Packet),
        m'.lanes.val = m.lanes.val.set (m.config.windows.pairs.val[pair.val]).to.val l' ∧
        l'.held = lane.held ∧
        l'.scheduled.val = lane.scheduled.val + ds.length ∧
        l'.rows.val.length = max lane.rows.val.length (lane.scheduled.val + ds.length) ∧
        Heap dueLt l'.rows.val l'.scheduled.val ∧
        (contents l'.rows.val l'.scheduled.val).Perm (contents lane.rows.val lane.scheduled.val ++ ds) ∧
        ds.map dueRow = (freed hold.rows.val hold.len.val 0).map (dueVal (tval m.now) extra.val) ∧
        RInv u128Lt m'.firsts n ∧
        (∀ j, j ≠ (m.config.windows.pairs.val[pair.val]).to.val → keyOf m'.firsts j = keyOf m.firsts j) ∧
        (keyOf m'.firsts (m.config.windows.pairs.val[pair.val]).to.val).map (·.val) =
          (get l'.rows.val 0).map (fun d => d.deadline.val) ∧
        m'.holds.val = m.holds.val.set pair.val h' ∧ h'.len.val = 0 ∧ h'.next = hold.next ∧
        h'.rows.val.length = hold.rows.val.length ∧
        m'.config = m.config ∧ m'.edges = m.edges ∧ m'.drops_due = m.drops_due ∧
        m'.dropping = m.dropping ∧ m'.«at» = m.«at» ∧ m'.now = m.now ∧ m'.held = m.held ∧
        m'.taken = m.taken ∧ m'.delivered = m.delivered ∧ m'.drops = m.drops ⦄ := by
  unfold net.Network.release
  step with config_target_spec m.config pair hpair as ⟨target, htarget⟩
  subst htarget
  have h0 : hold.len.val - (0#usize).val = hold.len.val := by simp
  step with release_loop_spec pair extra _ n hn _ m 0#usize lane hold rfl hl hh hlen (by simp) heap

    (by rw [h0]; exact room) firsts first (by simpa using base)
    as ⟨c, v, r, v1, r1, v2, i, i1, t, i2, i3, i4, c1, hx⟩
  obtain ⟨l', ds, h', L1, L2, L3, LR, L4, L5, L6, L7, L8, L9, H1, H2, H3, H4, F1, F2, F3, F4, F5, F6, F7,
    F8, F9, F10⟩ := hx
  simp only [ofParts] at L1 L7 L8 L9 H1 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10
  obtain ⟨hp, _⟩ := get_of_some hh
  have hv : v1.val[pair.val]'(by rw [H1, List.length_set]; exact hp) = h' := by simp [H1]
  have hs : ∀ x : net.Hold Packet, (v1.set pair x).val = v1.val.set pair.val x := by intro x; simp
  step as ⟨h, back, e1, e2⟩
  rw [hv] at e1
  subst e1 e2
  refine ⟨l', ds, ⟨h.rows, 0#usize, h.next⟩, L1, L2, L3, LR, L4, L5, L6, L7, L8, L9, ?_, rfl, H3, H4, F1, F2,
    F3, F4, F5, F6, F7, F8, F9, F10⟩
  rw [hs, H1, List.set_set]

#print axioms release_loop_spec
#print axioms release_spec

end NetRelease
