module

public import NetMid

@[expose] public section

/-! # Looking again at the pairs whose windows start or stop

`Network::reconsider` looks at one pair of ports at the clock: its windows
hold its rows on, let them go, or drop them. `Network::settle` does so for
every pair whose key in `edges` is at or before the clock. Stated with `Mid`:
after `settle` on a machine that stood for a reachable model state before
the clock moved, the machine stands for the spec's state after `advance`,
except that it still stores the rows `advance` dropped.

A pair is looked at once: holding sets its key after the clock, and letting
go or dropping leaves it without a key. A pair whose key is after the clock,
or that has none, is not looked at, and by `NetReach.steady` its windows
still hold its rows and its key is still its next start or stop.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild NetHeap NetRanked
open NetModel NetBasics NetAdvanceModel NetRelease NetMid

namespace NetSettle

/-! ## One pair, on the relation -/

/-- A scheduled row from a waiting one, let go at `t` with `e` more delay. -/
def bump (t e : Nat) (p : Nat × NetworkSpec.Bytes × Nat × Nat) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (p.1, p.2.1, max p.2.2.1 t + e, p.2.2.2)

/-- A pair's rows let go: the machine after `release` stands for the model
with the pair's rows given their due time. -/
theorem mid_open {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) {k : Key} (hk : k ∈ m.config.windows.keys.val)
    (t e : Nat) (hpe : pendAt pend k.from.val k.to.val = [])
    (ht : k.to.val < m.lanes.val.length)
    (m' : fictionet_network.Network Packet) (l' : fictionet_network.Lane Packet) (ds : List (fictionet_network.Due Packet))
    (h' : fictionet_network.Hold Packet)
    (L1 : m'.lanes.val = m.lanes.val.set k.to.val l')
    (L2 : l'.held = (m.lanes.val[k.to.val]).held)
    (L4 : Heap dueLt l'.rows.val l'.scheduled.val)
    (L5 : (contents l'.rows.val l'.scheduled.val).Perm
      (contents (m.lanes.val[k.to.val]).rows.val (m.lanes.val[k.to.val]).scheduled.val ++ ds))
    (L6 : ds.map dueRow =
      (freed (m.holds.val[k.pair.val]'(mid.pair_lt hk)).rows.val
        (m.holds.val[k.pair.val]'(mid.pair_lt hk)).len.val 0).map (dueVal t e))
    (L7 : RInv u128Lt m'.firsts c.links.length)
    (L8 : ∀ j, j ≠ k.to.val → keyOf m'.firsts j = keyOf m.firsts j)
    (L9 : (keyOf m'.firsts k.to.val).map (·.val) = (get l'.rows.val 0).map (fun d => d.deadline.val))
    (H1 : m'.holds.val = m.holds.val.set k.pair.val h') (H2 : h'.len.val = 0)
    (H3 : h'.next = (m.holds.val[k.pair.val]'(mid.pair_lt hk)).next)
    (H4 : h'.rows.val.length = (m.holds.val[k.pair.val]'(mid.pair_lt hk)).rows.val.length)
    (LR : l'.rows.val.length ≤ roomOf c k.to.val)
    (F1 : m'.config = m.config) (F2 : m'.edges = m.edges) (F3 : m'.drops_due = m.drops_due)
    (F4 : m'.dropping = m.dropping) (F6 : m'.now = m.now) (F7 : m'.held = m.held)
    (F8 : m'.taken = m.taken) (F9 : m'.delivered = m.delivered) (F10 : m'.drops = m.drops)
    (u' : NetworkSpec.State)
    (hu : u' = { u with held := u.held.map (letGo t e k.from.val k.to.val) }) :
    Mid c m' u' pend := by
  subst hu
  have hp := mid.pair_lt hk
  have HM := mid.holds k hk hp
  have LM := mid.lanes k.to.val ht
  have hn0 := HM.next hpe
  have hrows := HM.rows
  rw [hn0, List.drop_zero, hpe, List.append_nil] at hrows
  obtain ⟨rm1, rm2, rm3⟩ := rows_model _ _ hrows
  have keyeq : (freed (m.holds.val[k.pair.val]).rows.val (m.holds.val[k.pair.val]).len.val 0).map
      (dueVal t e) = ((heldAt u.held k.from.val k.to.val).map (letGo t e k.from.val k.to.val)).map
        dueModel := by
    unfold freed
    rw [List.drop_zero]
    have h1 : ∀ l : List (fictionet_network.Waiting Packet), l.map (dueVal t e) = (l.map waitRow).map (bump t e) := by
      intro l; rw [List.map_map]; rfl
    rw [h1, rm1, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    obtain ⟨_, e0, e1, e2⟩ := mem_heldAt.1 hx
    show bump t e (waitModel x) = dueModel (letGo t e k.from.val k.to.val x)
    rw [letGo_on (onPair_iff.2 ⟨e0, e1, e2⟩)]
    rfl
  obtain ⟨cfg, lanes', firsts', holds', edges', dd, dr, at'', now', held', taken', del', drops'⟩ := m'
  simp only at L1 L7 L8 L9 H1 F1 F2 F3 F4 F6 F7 F8 F9 F10
  subst F1 F2 F3 F4 F6 F7 F8 F9 F10
  refine ⟨mid.config, mid.room, ?_, ?_, L7, mid.edges, mid.now, mid.taken, mid.delivered, mid.drops,
    ?_, ?_, ?_, mid.sorted, mid.keyed, mid.ported, mid.heads, mid.heads_one, mid.heads_sound,
    mid.heads_all, ?_, ?_, mid.marked_cap⟩
  · show lanes'.val.length = _
    rw [L1, List.length_set]; exact mid.lanes_len
  · show holds'.val.length = _
    rw [H1, List.length_set]; exact mid.holds_len
  · show m.held.val = (u.held.map _).length + pend.length
    rw [List.length_map]; exact mid.held
  · intro tg htg
    by_cases e1 : tg = k.to.val
    · subst e1
      have hg : lanes'.val[k.to.val]'htg = l' := get_set_eq L1 htg
      show LaneMid _ pend k.to.val (lanes'.val[k.to.val]) (keyOf firsts' k.to.val)
      rw [hg]
      refine ⟨L4, ?_, ?_, L9⟩
      · refine (L5.map dueRow).trans ?_
        rw [List.map_append, L6, keyeq]
        refine (LM.rows.append_right _).trans ?_
        rw [← List.map_append]
        exact ((dueAt_letGo t e k.from.val k.to.val u.held).map dueModel).symm
      · rw [L2, LM.held, occ_letGo]
    · obtain ⟨h'', eq⟩ := get_set_ne L1 (Ne.symm e1) htg
      have LMt := mid.lanes tg h''
      show LaneMid _ pend tg (lanes'.val[tg]) (keyOf firsts' tg)
      rw [eq, L8 tg e1]
      exact ⟨LMt.heap, by rw [dueAt_letGo_other _ _ _ _ _ _ e1]; exact LMt.rows,
        by rw [occ_letGo]; exact LMt.held, LMt.first⟩
  · intro k' hk' hp'
    by_cases e1 : k' = k
    · subst e1
      have hg : holds'.val[k'.pair.val]'hp' = h' := get_set_eq H1 hp'
      show HoldMid _ pend k' (holds'.val[k'.pair.val])
      rw [hg]
      have hnil : heldAt (u.held.map (letGo t e k'.from.val k'.to.val)) k'.from.val k'.to.val = [] := by
        rw [heldAt_letGo, iteT ⟨rfl, rfl⟩]
      refine ⟨by omega, ?_, .inl hnil, fun _ => by rw [H3]; exact hn0⟩
      rw [H2, List.take_zero, List.drop_nil, hnil, hpe]; rfl
    · have hpn : k.pair.val ≠ k'.pair.val := fun q =>
        e1 (key_of_pair mid.config.windows.keys hk' hk (UScalar.eq_of_val_eq q.symm))
      have hne : ¬ (k'.from.val = k.from.val ∧ k'.to.val = k.to.val) := fun q =>
        e1 (key_of_ports mid.config.windows.keys hk' hk q.1 q.2)
      obtain ⟨h'', eq⟩ := get_set_ne H1 hpn hp'
      have HM' := mid.holds k' hk' h''
      show HoldMid _ pend k' (holds'.val[k'.pair.val])
      rw [eq]
      have hsame : heldAt (u.held.map (letGo t e k.from.val k.to.val)) k'.from.val k'.to.val =
          heldAt u.held k'.from.val k'.to.val := by rw [heldAt_letGo, iteF hne]
      exact ⟨HM'.le, by rw [hsame]; exact HM'.rows, by rw [hsame]; exact HM'.apart, HM'.next⟩
  · intro tg htg
    by_cases e1 : tg = k.to.val
    · subst e1
      have hg : lanes'.val[k.to.val]'htg = l' := get_set_eq L1 htg
      show (lanes'.val[k.to.val]).rows.val.length ≤ _
      rw [hg]; exact LR
    · obtain ⟨h'', eq⟩ := get_set_ne L1 (Ne.symm e1) htg
      show (lanes'.val[tg]).rows.val.length ≤ _
      rw [eq]; exact mid.lane_cap tg h''
  · intro k' hk' hp'
    by_cases e1 : k' = k
    · subst e1
      have hg : holds'.val[k'.pair.val]'hp' = h' := get_set_eq H1 hp'
      show (holds'.val[k'.pair.val]).rows.val.length ≤ _
      rw [hg, H4]; exact mid.hold_cap k' hk hp
    · have hpn : k.pair.val ≠ k'.pair.val := fun q =>
        e1 (key_of_pair mid.config.windows.keys hk' hk (UScalar.eq_of_val_eq q.symm))
      obtain ⟨h'', eq⟩ := get_set_ne H1 hpn hp'
      show (holds'.val[k'.pair.val]).rows.val.length ≤ _
      rw [eq]; exact mid.hold_cap k' hk' h''

/-- A pair's rows marked to drop: the machine with the pair's head pushed
stands for the model without the pair's rows, which are now pending. -/
theorem mid_drop {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {u : NetworkSpec.State}
    {pend : List Held} (mid : Mid c m u pend) {k : Key} (hk : k ∈ m.config.windows.keys.val)
    (hpe : pendAt pend k.from.val k.to.val = [])
    (x0 : Held) (xs0 : List Held) (hx0 : heldAt u.held k.from.val k.to.val = x0 :: xs0)
    (first : fictionet_network.Waiting Packet) (hfirst : first.ordinal.val = x0.packet.ordinal)
    (v : alloc.vec.Vec (Option fictionet_network.Head)) (i : Usize)
    (hv1 : Heap headLt v.val (m.dropping.val + 1))
    (hv2 : (contents v.val (m.dropping.val + 1)).Perm
      (contents m.drops_due.val m.dropping.val ++ [⟨first.ordinal, k.pair⟩]))
    (hi : i.val = m.dropping.val + 1)
    (hv3 : v.val.length = max m.drops_due.val.length (m.dropping.val + 1))
    (u' : NetworkSpec.State) (pend' : List Held)
    (U1 : u'.held = u.held.filter (fun h => !onPair k.from.val k.to.val h))
    (U2 : u'.now = u.now) (U3 : u'.taken = u.taken) (U4 : u'.delivered = u.delivered)
    (U5 : u'.drops.malformed = u.drops.malformed ∧ u'.drops.unrouted = u.drops.unrouted ∧
      u'.drops.full = u.drops.full ∧
      u'.drops.condition = u.drops.condition + (heldAt u.held k.from.val k.to.val).length)
    (P1 : pend'.length = pend.length + (heldAt u.held k.from.val k.to.val).length)
    (P2 : ∀ tg, pendFor pend' tg = pendFor pend tg + pendFor (heldAt u.held k.from.val k.to.val) tg)
    (P3 : ∀ a b, pendAt pend' a b =
      if a = k.from.val ∧ b = k.to.val then heldAt u.held k.from.val k.to.val else pendAt pend a b)
    (P4 : pend'.Pairwise (fun a b => a.packet.ordinal < b.packet.ordinal))
    (P5 : ∀ h ∈ pend', ∃ k ∈ m.config.windows.keys.val,
      k.from.val = h.packet.source ∧ k.to.val = h.target)
    (P6 : ∀ h ∈ pend', h.target < c.links.length) :
    Mid c { m with drops_due := v, dropping := i } u' pend' := by
  obtain ⟨d1, d2, d3, d4⟩ := mid.drops
  obtain ⟨u1, u2, u3, u4⟩ := U5
  have hperm : (contents v.val i.val).Perm
      (⟨first.ordinal, k.pair⟩ :: contents m.drops_due.val m.dropping.val) := by
    rw [hi]; exact hv2.trans (List.perm_append_singleton _ _)
  have other : ∀ k' ∈ m.config.windows.keys.val, k' ≠ k →
      ¬ (k'.from.val = k.from.val ∧ k'.to.val = k.to.val) := fun k' hk' e1 q =>
    e1 (key_of_ports mid.config.windows.keys hk' hk q.1 q.2)
  refine ⟨mid.config, mid.room, mid.lanes_len, mid.holds_len, mid.firsts, mid.edges,
    mid.now.trans U2.symm, mid.taken.trans U3.symm, mid.delivered.trans U4.symm,
    ⟨d1.trans u1.symm, d2.trans u2.symm, d3.trans u3.symm,
      by show m.drops.condition.val + pend'.length = u'.drops.condition; omega⟩,
    ?_, ?_, ?_, P4, P5, P6, ?_, ?_, ?_, ?_, mid.lane_cap, mid.hold_cap, ?_⟩
  · have := length_off k.from.val k.to.val u.held
    have := mid.held
    show m.held.val = _
    rw [U1]; omega
  · intro tg htg
    have LMt := mid.lanes tg htg
    refine ⟨LMt.heap, by rw [U1, dueAt_off]; exact LMt.rows, ?_, LMt.first⟩
    have := occ_off k.from.val k.to.val u.held tg
    rw [U1, LMt.held, P2]; omega
  · intro k' hk' hp'
    have HM' := mid.holds k' hk' hp'
    by_cases e1 : k' = k
    · subst e1
      have hnil : heldAt u'.held k'.from.val k'.to.val = [] := by
        rw [U1, heldAt_off, iteT ⟨rfl, rfl⟩]
      have hall : pendAt pend' k'.from.val k'.to.val = heldAt u.held k'.from.val k'.to.val := by
        rw [P3, iteT ⟨rfl, rfl⟩]
      refine ⟨HM'.le, ?_, .inl hnil, fun q => ?_⟩
      · have := HM'.rows
        rw [hpe, List.append_nil] at this
        rw [hnil, hall, List.nil_append]; exact this
      · rw [hall, hx0] at q; cases q
    · have hne := other k' hk' e1
      have h1 : heldAt u'.held k'.from.val k'.to.val = heldAt u.held k'.from.val k'.to.val := by
        rw [U1, heldAt_off, iteF hne]
      have h2 : pendAt pend' k'.from.val k'.to.val = pendAt pend k'.from.val k'.to.val := by
        rw [P3, iteF hne]
      exact ⟨HM'.le, by rw [h1, h2]; exact HM'.rows, by rw [h1, h2]; exact HM'.apart,
        by rw [h2]; exact HM'.next⟩
  · show Heap headLt v.val i.val
    rw [hi]; exact hv1
  · show ((contents v.val i.val).map (fun hd => hd.pair.val)).Nodup
    rw [(hperm.map _).nodup_iff]
    exact List.nodup_cons.2 ⟨mid.no_head hk hpe, mid.heads_one⟩
  · intro hd hhd
    rcases List.mem_cons.1 (hperm.subset hhd) with q | q
    · subst q
      exact ⟨k, hk, rfl, x0, xs0, by rw [P3, iteT ⟨rfl, rfl⟩]; exact hx0, hfirst⟩
    · obtain ⟨k', hk', e', x, rest, hx, ho⟩ := mid.heads_sound hd q
      have e1 : k' ≠ k := by
        intro q'; subst q'; rw [hpe] at hx; cases hx
      exact ⟨k', hk', e', x, rest, by rw [P3, iteF (other k' hk' e1)]; exact hx, ho⟩
  · intro k' hk' hne'
    by_cases e1 : k' = k
    · subst e1
      exact ⟨⟨first.ordinal, k'.pair⟩, hperm.symm.subset (by simp), rfl⟩
    · rw [P3, iteF (other k' hk' e1)] at hne'
      obtain ⟨hd, hhd, e'⟩ := mid.heads_all k' hk' hne'
      exact ⟨hd, hperm.symm.subset (List.mem_cons_of_mem _ hhd), e'⟩
  · show v.val.length ≤ m.config.windows.pairs.val.length
    rw [hv3]
    have := mid.marked_cap
    have := mid.head_slot hk hpe
    omega

/-! ## `reconsider` -/

/-- Stored rows that stand for model rows start with the first model row. -/
theorem rows_head {l : List (Option (fictionet_network.Waiting Packet))} {x : Held} {xs : List Held}
    (e : l.map (Option.map waitRow) = (x :: xs).map (fun x => some (waitModel x))) :
    ∃ w rest, l = some w :: rest ∧ waitRow w = waitModel x := by
  cases l with
  | nil => simp at e
  | cons o l =>
    simp only [List.map_cons, List.cons.injEq] at e
    cases o with
    | none => simp at e
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨w, l, rfl, e.1⟩

/-- `reconsider` looks at one pair that holds rows and has not been looked
at since the clock moved: the model moves by that pair, and the pair's key
is its next window start or stop after the clock while it still holds rows. -/
theorem reconsider_spec (c : NetworkSpec.Config) (valid : c.Valid) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (r : NetReach.Reach c s) (t : Nat) (D : Nat → Nat → Bool) (k : Key)
    (hk : k ∈ m.config.windows.keys.val) (hD : D k.from.val k.to.val = false)
    (mid : Mid c m (stateU c t D s) (pendU c t D s.held)) (le : s.now ≤ t)
    (rows : heldAt s.held k.from.val k.to.val ≠ [])
    (cleared : keyOf m.edges k.pair.val = none) :
    fictionet_network.Network.reconsider m k.pair ⦃ m' =>
      Mid c m' (stateU c t (addPair D k.from.val k.to.val) s)
        (pendU c t (addPair D k.from.val k.to.val) s.held) ∧
      (keyOf m'.edges k.pair.val).map (·.val) =
        (if heldAt (heldU c t (addPair D k.from.val k.to.val) s.held) k.from.val k.to.val = [] then none
         else nextBoundary (pairOf c.windows k.from.val k.to.val) t) ∧
      (∀ j, j ≠ k.pair.val → keyOf m'.edges j = keyOf m.edges j) ∧
      m'.config = m.config ∧ m'.«at» = m.«at» ∧ m'.now = m.now ⦄ := by
  have hnow : tval m.now = t := mid.now
  obtain ⟨hpl, hto, _, _⟩ := mid.config.windows.keys.answer k hk
  have hp := mid.pair_lt hk
  have HM := mid.holds k hk hp
  have hU : heldAt (heldU c t D s.held) k.from.val k.to.val = heldAt s.held k.from.val k.to.val :=
    heldAt_heldU c t D _ _ hD s.held
  have hpe : pendAt (pendU c t D s.held) k.from.val k.to.val = [] := by
    rcases HM.apart with h | h
    · have h' : heldAt (heldU c t D s.held) k.from.val k.to.val = [] := h
      rw [hU] at h'
      exact absurd h' rows
    · exact h
  obtain ⟨x0, xs0, hx0⟩ : ∃ x xs, heldAt s.held k.from.val k.to.val = x :: xs := by
    cases h : heldAt s.held k.from.val k.to.val with
    | nil => exact absurd h rows
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hx0m := mem_heldAt.1 (show x0 ∈ heldAt s.held k.from.val k.to.val by
    rw [hx0]; exact List.mem_cons_self)
  have good := NetReach.good r
  have bnd := NetReach.bounded r
  have tim := NetReach.timely valid r
  have hto_lt : k.to.val < c.links.length := by
    have := bnd.1 x0 hx0m.1
    rw [good.config, hx0m.2.2.2] at this
    exact this
  have ht : k.to.val < m.lanes.val.length := by rw [mid.lanes_len]; exact hto_lt
  have hrows : ((m.holds.val[k.pair.val]).rows.val.take (m.holds.val[k.pair.val]).len.val).map
      (Option.map waitRow) = (heldAt s.held k.from.val k.to.val).map (fun x => some (waitModel x)) := by
    have := HM.rows
    rw [HM.next hpe, List.drop_zero, hpe, List.append_nil] at this
    rw [← hU]
    exact this
  obtain ⟨rm1, rm2, rm3⟩ := rows_model _ _ hrows
  rw [List.length_take, Nat.min_eq_left HM.le] at rm2
  unfold fictionet_network.Network.reconsider
  step with config_phase m.config c mid.config k hk m.now as ⟨phase, heff, huntil⟩
  rw [hnow] at heff huntil
  cases hph : phase.effect with
  | «Open» extra =>
    rw [hph] at heff
    have hc : NetworkSpec.condition c t k.from.val k.to.val = .open extra.val := heff.symm
    simp only
    have LM := mid.lanes k.to.val ht
    have hlink : c.links[k.to.val]? = some c.links[k.to.val] := List.getElem?_eq_getElem hto_lt
    have hroomOf : roomOf c k.to.val = (c.links[k.to.val]).holds := by
      unfold roomOf; rw [hlink]; rfl
    have hcap : (m.lanes.val[k.to.val]).scheduled.val + (m.holds.val[k.pair.val]).len.val ≤
        roomOf c k.to.val := by
      have a1 := contents_length LM.heap
      have a2 := LM.rows.length_eq
      rw [List.length_map, List.length_map, a1] at a2
      have a2' : (m.lanes.val[k.to.val]).scheduled.val = (dueAt (heldU c t D s.held) k.to.val).length := a2
      have a4 := due_held_le (heldU c t D s.held) k.from.val k.to.val
      have a5 := occ_heldU_le c t D k.to.val s.held
      have a6 : occ s.held k.to.val ≤ (c.links[k.to.val]).holds :=
        bnd.2 k.to.val _ (by rw [good.config]; exact hlink)
      rw [hU] at a4
      omega
    have hroom : (m.lanes.val[k.to.val]).scheduled.val + (m.holds.val[k.pair.val]).len.val ≤
        Usize.max := by
      have a7 := mid.room _ (List.mem_of_getElem? hlink)
      omega
    have base : Fits (freed (m.holds.val[k.pair.val]).rows.val (m.holds.val[k.pair.val]).len.val 0) := by
      intro w hw
      unfold freed at hw
      rw [List.drop_zero] at hw
      have hm : waitRow w ∈ (((m.holds.val[k.pair.val]).rows.val.take
          (m.holds.val[k.pair.val]).len.val).filterMap id).map waitRow := List.mem_map_of_mem hw
      rw [rm1] at hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      have hb : x.baseDue = w.base.val := congrArg (fun p => p.2.2.1) e
      obtain ⟨_, ha, hbd⟩ := tim x (mem_heldAt.1 hx).1
      have hlt : x.baseDue < t + 2 * NetworkSpec.Limit :=
        Nat.lt_of_lt_of_le hbd (Nat.add_le_add_right (Nat.le_trans ha le) _)
      rw [← hb]
      exact fits_bound _ t (by rw [← hnow]; exact tval_le m.now) hlt
    apply WP.spec_mono (release_spec m k.pair extra c.links.length (m.lanes.val[k.to.val])
      (m.holds.val[k.pair.val]) hpl (by rw [hto]; exact List.getElem?_eq_getElem ht)
      (List.getElem?_eq_getElem hp) (by rw [hto]; exact hto_lt) HM.le LM.heap hroom mid.firsts
      (by rw [hto]; exact LM.first) base)
    rintro m' ⟨l', ds, h', L1, L2, L3, LR, L4, L5, L6, L7, L8, L9, H1, H2, H3, H4, F1, F2, F3, F4, F5, F6,
      F7, F8, F9, F10⟩
    rw [hto] at L1 L8 L9
    rw [hnow] at L6
    obtain ⟨so1, so2⟩ := step_open c t D k.from.val k.to.val extra.val hD hc s.held
    have hnil : heldAt (heldU c t (addPair D k.from.val k.to.val) s.held) k.from.val k.to.val = [] := by
      rw [so1, heldAt_letGo, iteT ⟨rfl, rfl⟩]
    have hds : ds.length = (m.holds.val[k.pair.val]).len.val := by
      have e1 := congrArg List.length L6
      have e2 := congrArg List.length rm1
      unfold freed at e1
      rw [List.drop_zero] at e1
      rw [List.length_map, List.length_map] at e1 e2
      rw [e1, e2, rm2]
    have hlr : l'.rows.val.length ≤ roomOf c k.to.val := by
      have := mid.lane_cap k.to.val ht
      rw [LR, hds]; omega
    refine ⟨?_, ?_, fun j _ => by rw [F2], F1, F5, F6⟩
    · rw [so2]
      exact mid_open mid hk t extra.val hpe ht m' l' ds h' L1 L2 L4 L5 L6 L7 L8 L9 H1 H2 H3 H4 hlr F1 F2 F3
        F4 F6 F7 F8 F9 F10 _ (by unfold stateU; rw [so1, so2])
    · rw [F2, cleared, iteT hnil]; rfl
  | Drop =>
    rw [hph] at heff
    have hc : NetworkSpec.condition c t k.from.val k.to.val = .drop := heff.symm
    simp only
    obtain ⟨first, rest, hl, hw⟩ := rows_head (hx0 ▸ hrows)
    have hlen1 : 0 < (m.holds.val[k.pair.val]).len.val := by rw [rm2, hx0]; simp
    have hr0 : (m.holds.val[k.pair.val]).rows.val[0]? = some (some first) := by
      have : ((m.holds.val[k.pair.val]).rows.val.take (m.holds.val[k.pair.val]).len.val)[0]? =
          some (some first) := by rw [hl]; rfl
      rw [List.getElem?_take] at this
      simpa [hlen1] using this
    obtain ⟨hr0l, hr0e⟩ := get_of_some hr0
    step as ⟨hold, hhold⟩
    subst hhold
    step as ⟨o, ho⟩
    rw [hr0e] at ho
    subst ho
    simp only
    have hroomd := mid.head_room hk hpe
    step with push_spec fictionet_network.Head.Insts.Fictionet_networkHeapBefore headLt head_order head_pure
      m.drops_due m.dropping _ mid.heads hroomd as ⟨v, hv1, hv2, hv3⟩
    step as ⟨i, hi⟩
    obtain ⟨sd1, sd2⟩ := step_drop c t D k.from.val k.to.val hD hc s.held
    have hnil : heldAt (heldU c t (addPair D k.from.val k.to.val) s.held) k.from.val k.to.val = [] := by
      rw [sd1, heldAt_off, iteT ⟨rfl, rfl⟩]
    have apart : ∀ h ∈ s.held, (D h.packet.source h.target && dropsNow c t h) = true →
        ¬ (h.packet.source = k.from.val ∧ h.target = k.to.val) := by
      intro h _ hq
      simp only [Bool.and_eq_true] at hq
      exact off_of_done hD hq.1
    have apart' : ∀ h ∈ s.held, (D h.packet.source h.target && dropsNow c t h) = true →
        onPair k.from.val k.to.val h = false := fun h hm hq => onPair_other (apart h hm hq)
    have P1 : (pendU c t (addPair D k.from.val k.to.val) s.held).length =
        (pendU c t D s.held).length + (heldAt (heldU c t D s.held) k.from.val k.to.val).length := by
      rw [sd2, hU]
      exact withPair_count k.from.val k.to.val _ s.held apart'
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    · refine mid_drop mid hk hpe x0 xs0 (hU.trans hx0) first (congrArg (fun p => p.1) hw) v i hv1 hv2 hi hv3
        _ _ sd1 rfl rfl rfl ⟨rfl, rfl, rfl, ?_⟩ P1 ?_ ?_ ?_ ?_ ?_
      · show s.drops.condition + (pendU c t (addPair D k.from.val k.to.val) s.held).length =
          s.drops.condition + (pendU c t D s.held).length +
            (heldAt (heldU c t D s.held) k.from.val k.to.val).length
        omega
      · intro tg
        rw [sd2]
        show _ = _ + pendFor (heldAt (heldU c t D s.held) k.from.val k.to.val) tg
        rw [hU]
        exact withPair_for k.from.val k.to.val _ s.held tg apart'
      · intro a b
        rw [sd2]
        show _ = if a = k.from.val ∧ b = k.to.val then heldAt (heldU c t D s.held) k.from.val k.to.val
          else _
        rw [hU]
        exact withPair_at k.from.val k.to.val _ s.held a b apart
      · exact (NetReach.sorted r).sublist (pendU_sub c t _ s.held)
      · intro h hh
        rw [sd2] at hh
        obtain ⟨hm, hq⟩ := List.mem_filter.1 hh
        rcases Bool.or_eq_true_iff.1 hq with q | q
        · exact mid.keyed h (List.mem_filter.2 ⟨hm, q⟩)
        · obtain ⟨_, e1, e2⟩ := onPair_iff.1 q
          exact ⟨k, hk, e1.symm, e2.symm⟩
      · intro h hh
        have := bnd.1 h ((pendU_sub c t _ s.held).subset hh)
        rw [good.config] at this
        exact this
    · show Option.map _ (keyOf m.edges k.pair.val) = _
      rw [cleared, iteT hnil]; rfl
  | Hold =>
    rw [hph] at heff
    have hc : NetworkSpec.condition c t k.from.val k.to.val = .hold := heff.symm
    simp only
    obtain ⟨sh1, sh2⟩ := step_hold c t D k.from.val k.to.val hc s.held
    have hst : stateU c t (addPair D k.from.val k.to.val) s = stateU c t D s := by
      unfold stateU; rw [sh1, sh2]
    rw [hst, sh1, sh2]
    have hne : heldAt (heldU c t D s.held) k.from.val k.to.val ≠ [] := by rw [hU]; exact rows
    cases hu : phase.until with
    | none =>
      rw [hu] at huntil
      rw [spec_ok]
      refine ⟨mid, ?_, fun _ _ => rfl, rfl, rfl, rfl⟩
      rw [cleared, iteF hne]; exact huntil
    | some until' =>
      rw [hu] at huntil
      simp only
      step as ⟨i, hi⟩
      have hiv : i.val = tval until' := by rw [hi]; exact U64.cast_U128_val_eq _
      step with set_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt u128_order
        u128_pure m.edges _ mid.edges k.pair i hpl as ⟨r', hr', hkeys⟩
      refine ⟨mid.with_edges r' hr', ?_, fun j hj => ?_⟩
      · show Option.map _ (keyOf r' k.pair.val) = _
        rw [hkeys, iteT rfl, iteF hne, ← huntil]
        show some i.val = some (tval until')
        rw [hiv]
      · show keyOf r' j = _
        rw [hkeys, iteF hj]

/-! ## `settle` -/

/-- The machine part way through `settle` at clock `t`: the pairs in `D` have
been looked at. A pair looked at has its key for the clock `t`; a pair not
looked at has the key it had before the clock moved. -/
structure Settling (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (t : Nat) (D : Nat → Nat → Bool) : Prop where
  mid : Mid c m (stateU c t D s) (pendU c t D s.held)
  fresh : ∀ k ∈ m.config.windows.keys.val, D k.from.val k.to.val = true →
    (keyOf m.edges k.pair.val).map (·.val) =
      if heldAt (heldU c t D s.held) k.from.val k.to.val = [] then none
      else nextBoundary (pairOf c.windows k.from.val k.to.val) t
  stale : ∀ k ∈ m.config.windows.keys.val, D k.from.val k.to.val = false →
    (keyOf m.edges k.pair.val).map (·.val) =
      if heldAt s.held k.from.val k.to.val = [] then none
      else nextBoundary (pairOf c.windows k.from.val k.to.val) s.now

/-- Before any pair is looked at, with the clock moved to `t'`. -/
theorem settling_of_inv {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {s : NetworkSpec.State}
    (inv : Inv c m s) (t' : Time) :
    Settling c { m with now := t' } s (tval t') nonePair := by
  obtain ⟨M, E⟩ := mid_of_inv inv
  have e1 : pendU c (tval t') nonePair s.held = [] := pendU_none _ _ _
  have e2 : (stateU c (tval t') nonePair s).held = s.held := heldU_none _ _ _
  obtain ⟨d1, d2, d3, d4⟩ := M.drops
  refine ⟨?_, (fun k _ h => by simp [nonePair] at h), fun k hk _ => E k hk⟩
  rw [e1]
  refine ⟨M.config, M.room, M.lanes_len, M.holds_len, M.firsts, M.edges, rfl, M.taken, M.delivered,
    ⟨d1, d2, d3, ?_⟩, ?_, ?_, ?_, M.sorted, M.keyed, M.ported, M.heads, M.heads_one, M.heads_sound,
    M.heads_all, M.lane_cap, M.hold_cap, M.marked_cap⟩
  · show m.drops.condition.val + 0 = s.drops.condition + (pendU c (tval t') nonePair s.held).length
    rw [e1]; exact d4
  · rw [e2]; exact M.held
  · intro tg htg; rw [e2]; exact M.lanes tg htg
  · intro k hk hp; rw [e2]; exact M.holds k hk hp

/-- Whether a pair's key is at or before the clock. -/
def lateKey (m : fictionet_network.Network Packet) (t : Nat) (j : Nat) : Bool :=
  match keyOf m.edges j with
  | some e => decide (e.val ≤ t)
  | none => false

/-- The pairs still to look at. -/
def late (m : fictionet_network.Network Packet) (t : Nat) : Nat :=
  ((List.range m.config.windows.pairs.val.length).filter (lateKey m t)).length

theorem lateKey_iff {m : fictionet_network.Network Packet} {t j : Nat} :
    lateKey m t j = true ↔ ∃ e, keyOf m.edges j = some e ∧ e.val ≤ t := by
  unfold lateKey
  cases h : keyOf m.edges j with
  | none => simp
  | some e => simp

theorem filter_length_le {α : Type} (p q : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, q x = true → p x = true) → (l.filter q).length ≤ (l.filter p).length
  | [], _ => Nat.le_refl _
  | a :: l, sub => by
    have ih := filter_length_le p q l (fun x hx => sub x (by simp [hx]))
    have ha := sub a (by simp)
    simp only [List.filter_cons]
    cases hq : q a with
    | false =>
      cases hp : p a with
      | false => rw [ite_ft, ite_ft]; exact ih
      | true => rw [ite_ft, ite_tt, List.length_cons]; omega
    | true =>
      rw [ha hq, ite_tt, ite_tt, List.length_cons, List.length_cons]; omega

theorem filter_length_lt {α : Type} (p q : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, q x = true → p x = true) → ∀ x0 ∈ l, p x0 = true → q x0 = false →
    (l.filter q).length < (l.filter p).length
  | [], _, x0, h0, _, _ => by cases h0
  | a :: l, sub, x0, h0, hp0, hq0 => by
    have sub' : ∀ x ∈ l, q x = true → p x = true := fun x hx => sub x (by simp [hx])
    have ha := sub a (by simp)
    simp only [List.filter_cons]
    rcases List.mem_cons.1 h0 with e | e
    · subst e
      have := filter_length_le p q l sub'
      rw [hp0, hq0, ite_ft, ite_tt, List.length_cons]; omega
    · have ih := filter_length_lt p q l sub' x0 e hp0 hq0
      cases hq : q a with
      | false =>
        cases hp : p a with
        | false => rw [ite_ft, ite_ft]; exact ih
        | true => rw [ite_ft, ite_tt, List.length_cons]; omega
      | true =>
        rw [ha hq, ite_tt, ite_tt, List.length_cons, List.length_cons]; omega

theorem settle_loop_unfold (m : fictionet_network.Network Packet) (now : U128) :
    fictionet_network.Network.settle_loop m now = Std.bind (fictionet_network.Network.settle_loop.body now m) (fun r =>
      match r with
      | cont x => fictionet_network.Network.settle_loop x now
      | done x => ok x) := by
  unfold fictionet_network.Network.settle_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with x | x <;> rfl

/-- What `settle`'s loop leaves: every pair with a key at or before the clock
has been looked at, and no key is at or before the clock. -/
def Settled (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State) (t : Nat)
    (m' : fictionet_network.Network Packet) : Prop :=
  (∃ D, Settling c m' s t D) ∧ (∀ j e, keyOf m'.edges j = some e → t < e.val) ∧
    m'.config = m.config ∧ m'.«at» = m.«at» ∧ m'.now = m.now

/-- The loop of `settle` looks at each pair whose key is at or before the
clock, once. -/
theorem settle_loop_spec (c : NetworkSpec.Config) (valid : c.Valid) (s : NetworkSpec.State)
    (r : NetReach.Reach c s) (now : U128) (le : s.now ≤ now.val) :
    ∀ (n : Nat) (m : fictionet_network.Network Packet) (D : Nat → Nat → Bool), late m now.val = n →
      Settling c m s now.val D →
      fictionet_network.Network.settle_loop m now ⦃ x => Settled c m s now.val (ofParts x) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m D hn st
    have mid := st.mid
    have keys := mid.config.windows.keys
    rw [settle_loop_unfold]
    simp only [fictionet_network.Network.settle_loop.body]
    step with least_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt u128_order
      m.edges _ mid.edges as ⟨o, hnone, hsome⟩
    cases o with
    | none =>
      simp only [bind_ok]
      rw [spec_ok]
      refine ⟨⟨D, st⟩, ?_, rfl, rfl, rfl⟩
      intro j e h
      have h' : keyOf m.edges j = some e := h
      rw [(hnone.1 rfl) j] at h'
      cases h'
    | some p =>
      obtain ⟨pair, edge⟩ := p
      obtain ⟨hkey, hleast⟩ := hsome pair edge rfl
      show spec (Std.bind (ite (now < edge) _ _) _) _
      split
      · rename_i hlt
        have hlt' : now.val < edge.val := by scalar_tac
        simp only [bind_ok]
        rw [spec_ok]
        refine ⟨⟨D, st⟩, ?_, rfl, rfl, rfl⟩
        intro j e h
        have h' : keyOf m.edges j = some e := h
        have := hleast j e h'
        simp only [u128Lt, decide_eq_false_iff_not] at this
        omega
      · rename_i hge
        have hge' : edge.val ≤ now.val := by scalar_tac
        have hpl : pair.val < m.config.windows.pairs.val.length := by
          rcases Nat.lt_or_ge pair.val m.config.windows.pairs.val.length with q | q
          · exact q
          · rw [mid.edges.links.key_out q] at hkey; cases hkey
        obtain ⟨k, hk, hkp⟩ := keys.surj pair.val hpl
        have hkp' : k.pair = pair := UScalar.eq_of_val_eq hkp
        subst hkp'
        have hD : D k.from.val k.to.val = false := by
          cases hD : D k.from.val k.to.val with
          | false => rfl
          | true =>
            have := st.fresh k hk hD
            rw [hkey] at this
            split at this
            · cases this
            · have := nextBoundary_after (b := edge.val) this.symm
              omega
        have hstale := st.stale k hk hD
        rw [hkey] at hstale
        have rows : heldAt s.held k.from.val k.to.val ≠ [] := by
          intro q; rw [iteT q] at hstale; cases hstale
        step with clear_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt
          u128_order u128_pure m.edges _ mid.edges k.pair hpl as ⟨r', hr', hkeys'⟩
        step with reconsider_spec c valid { m with edges := r' } s r now.val D k hk hD
          (mid.with_edges r' hr') le rows (by show keyOf r' k.pair.val = none; rw [hkeys', iteT rfl])
          as ⟨m2, M, E, O, F1, F2, F3⟩
        have F1' : m2.config = m.config := F1
        have other : ∀ k' ∈ m.config.windows.keys.val, k' ≠ k →
            ¬ (k'.from.val = k.from.val ∧ k'.to.val = k.to.val) ∧ k'.pair.val ≠ k.pair.val :=
          fun k' hk' e1 => ⟨fun q => e1 (key_of_ports keys hk' hk q.1 q.2),
            fun q => e1 (key_of_pair keys hk' hk (UScalar.eq_of_val_eq q))⟩
        have same : ∀ j, j ≠ k.pair.val → keyOf m2.edges j = keyOf m.edges j := by
          intro j hj
          rw [O j hj]
          show keyOf r' j = _
          rw [hkeys', iteF hj]
        have st' : Settling c m2 s now.val (addPair D k.from.val k.to.val) := by
          refine ⟨M, ?_, ?_⟩
          · intro k' hk' hD'
            rw [F1'] at hk'
            by_cases e1 : k' = k
            · subst e1; exact E
            · obtain ⟨o1, o2⟩ := other k' hk' e1
              rw [addPair_off o1] at hD'
              rw [same _ o2, heldAt_addPair_other c now.val D _ _ _ _ o1]
              exact st.fresh k' hk' hD'
          · intro k' hk' hD'
            rw [F1'] at hk'
            have e1 : k' ≠ k := by
              intro q; subst q; rw [addPair_on ⟨rfl, rfl⟩] at hD'; cases hD'
            obtain ⟨o1, o2⟩ := other k' hk' e1
            rw [addPair_off o1] at hD'
            rw [same _ o2]
            exact st.stale k' hk' hD'
        have hnot : lateKey m2 now.val k.pair.val = false := by
          cases hq : lateKey m2 now.val k.pair.val with
          | false => rfl
          | true =>
            obtain ⟨e, he, hle⟩ := lateKey_iff.1 hq
            rw [he] at E
            split at E
            · cases E
            · have := nextBoundary_after (b := e.val) E.symm
              omega
        have hless : late m2 now.val < late m now.val := by
          unfold late
          rw [F1']
          refine filter_length_lt _ _ _ ?_ k.pair.val (List.mem_range.2 hpl)
            (lateKey_iff.2 ⟨edge, hkey, hge'⟩) hnot
          intro j _ hq
          by_cases e1 : j = k.pair.val
          · rw [e1, hnot] at hq; cases hq
          · obtain ⟨e, he, hle⟩ := lateKey_iff.1 hq
            rw [same j e1] at he
            exact lateKey_iff.2 ⟨e, he, hle⟩
        apply WP.spec_mono (ih (late m2 now.val) (by rw [← hn]; exact hless) m2 _ rfl st')
        rintro x ⟨hs, hq, G1, G2, G3⟩
        exact ⟨hs, hq, G1.trans F1, G2.trans F2, G3.trans F3⟩

/-- When no key is at or before the clock, the pairs not looked at are those
whose windows still hold: the machine stands for the spec's state after
`advance`, with the dropped rows still stored. -/
theorem settled_final {c : NetworkSpec.Config} {s : NetworkSpec.State} (r : NetReach.Reach c s)
    {m : fictionet_network.Network Packet} {t : Nat} {D : Nat → Nat → Bool} (st : Settling c m s t D)
    (quiet : ∀ j e, keyOf m.edges j = some e → t < e.val) (le : s.now ≤ t) :
    Mid c m (NetworkSpec.advance s t).1 (s.held.filter (dropsNow c t)) ∧
      EdgesAt c m (NetworkSpec.advance s t).1 := by
  have hcfg := (NetReach.good r).config
  subst hcfg
  have keys := st.mid.config.windows.keys
  -- A pair not looked at that holds rows: no window of it starts or stops up to `t`.
  have clear : ∀ k ∈ m.config.windows.keys.val, D k.from.val k.to.val = false →
      heldAt s.held k.from.val k.to.val ≠ [] →
      ∀ b, nextBoundary (pairOf s.config.windows k.from.val k.to.val) s.now = some b → t < b := by
    intro k hk hD hne b hb
    have := st.stale k hk hD
    rw [iteF hne, hb] at this
    cases hkey : keyOf m.edges k.pair.val with
    | none => rw [hkey] at this; cases this
    | some e =>
      rw [hkey] at this
      have hq := quiet _ e hkey
      simp only [Option.map_some, Option.some.injEq] at this
      omega
  have rest : ∀ h ∈ s.held, D h.packet.source h.target = false →
      NetworkSpec.release s.config t h = .keep h := by
    intro h hm hD
    cases hdue : h.due with
    | some d => exact release_due (by rw [hdue]; rfl)
    | none =>
      have hold := NetReach.settled r h hm hdue
      obtain ⟨w, hw, e1, e2⟩ := hold_window hold
      obtain ⟨k, hk, kf, kt⟩ := keys.complete w hw
      rw [e1] at kf; rw [e2] at kt
      rw [← kf, ← kt] at hD hold
      have hne : heldAt s.held k.from.val k.to.val ≠ [] := by
        intro q
        have : h ∈ heldAt s.held k.from.val k.to.val := mem_heldAt.2 ⟨hm, hdue, kf.symm, kt.symm⟩
        rw [q] at this; cases this
      exact release_hold hdue (by
        rw [← kf, ← kt]
        exact (still_held s.config _ _ s.now t le hold (clear k hk hD hne)).1)
  obtain ⟨da1, da2⟩ := done_all s.config t D s.held rest
  have hA : (NetworkSpec.advance s t).1 = stateU s.config t D s := by
    rw [advance_closed, Nat.max_eq_right le]
    unfold stateU
    rw [da1, da2]
  refine ⟨by rw [hA, ← da2]; exact st.mid, ?_⟩
  intro k hk
  rw [hA]
  show _ = if heldAt (heldU s.config t D s.held) k.from.val k.to.val = [] then none
    else nextBoundary (pairOf s.config.windows k.from.val k.to.val) t
  cases hD : D k.from.val k.to.val with
  | true => exact st.fresh k hk hD
  | false =>
    rw [heldAt_heldU s.config t D _ _ hD, st.stale k hk hD]
    by_cases hnil : heldAt s.held k.from.val k.to.val = []
    · rw [iteT hnil, iteT hnil]
    · rw [iteF hnil, iteF hnil]
      obtain ⟨x, xs, hx⟩ : ∃ x xs, heldAt s.held k.from.val k.to.val = x :: xs := by
        cases h : heldAt s.held k.from.val k.to.val with
        | nil => exact absurd h hnil
        | cons x xs => exact ⟨x, xs, rfl⟩
      obtain ⟨hm, hdue, e1, e2⟩ := mem_heldAt.1 (show x ∈ heldAt s.held k.from.val k.to.val by
        rw [hx]; exact List.mem_cons_self)
      have hold := NetReach.settled r x hm hdue
      rw [e1, e2] at hold
      exact (still_held s.config _ _ s.now t le hold (clear k hk hD hnil)).2.symm

/-- `settle` looks at every pair whose windows start or stop by the clock:
the machine then stands for the spec's state after `advance`, with the rows
`advance` drops still stored, and every key in `edges` is right for the new
clock. -/
theorem settle_spec (c : NetworkSpec.Config) (valid : c.Valid) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (r : NetReach.Reach c s) (D : Nat → Nat → Bool)
    (st : Settling c m s (tval m.now) D) (le : s.now ≤ tval m.now) :
    fictionet_network.Network.settle m ⦃ m' =>
      Mid c m' (NetworkSpec.advance s (tval m.now)).1 (s.held.filter (dropsNow c (tval m.now))) ∧
      EdgesAt c m' (NetworkSpec.advance s (tval m.now)).1 ∧
      m'.config = m.config ∧ m'.«at» = m.«at» ∧ m'.now = m.now ⦄ := by
  unfold fictionet_network.Network.settle
  step as ⟨now, hnow⟩
  have hv : now.val = tval m.now := by rw [hnow]; exact U64.cast_U128_val_eq _
  rw [← hv] at st le ⊢
  step with settle_loop_spec c valid s r now le _ m D rfl st
    as ⟨c1, v, r1, v1, r2, v2, i, i1, t1, i2, i3, i4, c2, hx⟩
  obtain ⟨⟨D', st'⟩, quiet, G1, G2, G3⟩ := hx
  obtain ⟨Mf, Ef⟩ := settled_final r st' quiet le
  exact ⟨Mf, Ef, G1, G2, G3⟩

#print axioms reconsider_spec
#print axioms settle_loop_spec
#print axioms settle_spec

end NetSettle
