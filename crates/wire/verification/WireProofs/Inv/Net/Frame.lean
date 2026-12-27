module

public import WireProofs.Record.Net

@[expose] public section

/-! # Field-indexed frame lemmas for `NetModel.Inv`

Preservation of `NetModel.Inv` when only a listed subset of `NetPart` fields
changes. Each network step proves `Inv` through a frame lemma without
reconstructing unchanged fields.
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel NetReach NetTake WireRecord

namespace WireInvNet

/-- A link's rows stand for the same model rows in any state with the same
held rows. -/
theorem laneInv_same {s s' : NetworkSpec.State} (hh : s'.held = s.held) {t : Nat}
    {l : Lane} {first : Option U128} (h : LaneInv s t l first) : LaneInv s' t l first := by
  have h1 : dueOf s' t = dueOf s t := by unfold dueOf; rw [hh]
  have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
    unfold NetworkSpec.occupancy; rw [hh]
  exact
    { heap := h.heap
      rows := by rw [h1]; exact h.rows
      count := by rw [h2]; exact h.count
      first := h.first }

/-- Frame for `Inv` when only `at_` changes and the model state is unchanged. -/
theorem frame_at {c : NetworkSpec.Config} {m m' : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.at_] m m') : Inv c m' s := by
  have hc := hsame.config (by decide)
  have hl := hsame.lanes (by decide)
  have hf := hsame.firsts (by decide)
  have hn := hsame.now (by decide)
  have hh := hsame.held (by decide)
  have ht := hsame.taken (by decide)
  have hd := hsame.delivered (by decide)
  have hdr := hsame.drops (by decide)
  exact
    { config := hc ▸ inv.config
      lanes_len := hl ▸ inv.lanes_len
      lane_len := hl ▸ inv.lane_len
      firsts := hf ▸ inv.firsts
      now := hn ▸ inv.now
      taken := ht ▸ inv.taken
      delivered := hd ▸ inv.delivered
      drops := hdr ▸ inv.drops
      held := hh ▸ inv.held
      lanes := fun t hlen => by
        have hlen' : t < m.lanes.val.length := by rw [hl]; exact hlen
        have := inv.lanes t hlen'
        simp only [← hl, ← hf]
        exact this }

/-- The machine set to another port stands for the same model state. -/
theorem inv_at {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (port : Usize) : Inv c { m with «at» := port } s :=
  frame_at inv (by intro p hp; cases p <;> simp_all [NetPart.Same])

/-- Frame for `Inv` when only `now` changes and the model advances its clock. -/
theorem frame_advance {c : NetworkSpec.Config} {m m' : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.now] m m')
    (now : Time) (hnow : tval m'.now = max s.now (tval now)) :
    Inv c m' (NetworkSpec.advance s (tval now)) := by
  have hc := hsame.config (by decide)
  have hl := hsame.lanes (by decide)
  have hf := hsame.firsts (by decide)
  have hh := hsame.held (by decide)
  have ht := hsame.taken (by decide)
  have hd := hsame.delivered (by decide)
  have hdr := hsame.drops (by decide)
  exact
    { config := hc ▸ inv.config
      lanes_len := hl ▸ inv.lanes_len
      lane_len := hl ▸ inv.lane_len
      firsts := hf ▸ inv.firsts
      now := hnow
      taken := ht ▸ inv.taken
      delivered := hd ▸ inv.delivered
      drops := hdr ▸ inv.drops
      held := hh ▸ inv.held
      lanes := fun t hlen => by
        have hlen' : t < m.lanes.val.length := by rw [hl]; exact hlen
        have := laneInv_same (s := s) (s' := NetworkSpec.advance s (tval now)) rfl (inv.lanes t hlen')
        simp only [← hl, ← hf]
        exact this }

/-- Moving the clock keeps the machine standing for the model. -/
theorem inv_advance {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State} (inv : Inv c m s)
    (now t : Time) (ht : tval t = max s.now (tval now)) :
    Inv c { m with now := t } (NetworkSpec.advance s (tval now)) :=
  frame_advance inv (by intro p hp; cases p <;> simp_all [NetPart.Same]) now ht

/-- Frame for `Inv` when only `taken` and `drops` change (a dropped packet). -/
theorem frame_drop {c : NetworkSpec.Config} {m m' : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.taken, .drops] m m')
    (reason : NetworkSpec.DropReason)
    (htaken : m'.taken.val = s.taken + 1)
    (hdrops : countsOf m'.drops = s.drops.add reason) :
    Inv c m' { s with taken := s.taken + 1, drops := s.drops.add reason } := by
  have hc := hsame.config (by decide)
  have hl := hsame.lanes (by decide)
  have hf := hsame.firsts (by decide)
  have hn := hsame.now (by decide)
  have hh := hsame.held (by decide)
  have hd := hsame.delivered (by decide)
  exact
    { config := hc ▸ inv.config
      lanes_len := hl ▸ inv.lanes_len
      lane_len := hl ▸ inv.lane_len
      firsts := hf ▸ inv.firsts
      now := hn ▸ inv.now
      taken := htaken
      delivered := hd ▸ inv.delivered
      drops := hdrops
      held := hh ▸ inv.held
      lanes := fun t hlen => by
        have hlen' : t < m.lanes.val.length := by rw [hl]; exact hlen
        have := laneInv_same (s := s)
          (s' := { s with taken := s.taken + 1, drops := s.drops.add reason }) rfl (inv.lanes t hlen')
        simp only [← hl, ← hf]
        exact this }

/-- A dropped packet: the counts move and nothing else. -/
theorem inv_drop {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (taken : U64) (drops : fictionet_network.Counts)
    (reason : NetworkSpec.DropReason) (ht : taken.val = s.taken + 1)
    (hd : countsOf drops = s.drops.add reason) :
    Inv c { m with taken := taken, drops := drops }
      { s with taken := s.taken + 1, drops := s.drops.add reason } :=
  frame_drop inv (by intro p hp; cases p <;> simp_all [NetPart.Same]) reason ht hd

/-- Frame for `Inv` when only `lanes`, `firsts`, `held`, and `taken` change
(a packet kept and scheduled onto `target`). -/
theorem frame_due {c : NetworkSpec.Config} {m m' : Net} {s s' : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.lanes, .firsts, .held, .taken] m m')
    (h : NetworkSpec.Held) (target : Nat) (l' : Lane) (ht : target < m.lanes.val.length)
    (hlanes : m'.lanes.val = m.lanes.val.set target l')
    (hsched : l'.scheduled.val = (m.lanes.val[target]).scheduled.val + 1)
    (hrows : l'.rows.val.length = (m.lanes.val[target]).rows.val.length)
    (hheap : Heap dueLt l'.rows.val l'.scheduled.val)
    (hperm : ((contents l'.rows.val l'.scheduled.val).map dueRow).Perm
      ((contents (m.lanes.val[target]).rows.val (m.lanes.val[target]).scheduled.val).map dueRow ++
        [dueModel h]))
    (hfirsts : RInv u128Lt m'.firsts c.links.length)
    (hkeys : ∀ j, keyOf m'.firsts j =
      if j = target then (get l'.rows.val 0).map (fun d => d.deadline) else keyOf m.firsts j)
    (hmheld : m'.held.val = m.held.val + 1) (hmtaken : m'.taken.val = m.taken.val + 1)
    (htar : h.target = target)
    (sheld : s'.held = s.held ++ [h]) (snow : s'.now = s.now) (staken : s'.taken = s.taken + 1)
    (sdel : s'.delivered = s.delivered) (sdrops : s'.drops = s.drops) : Inv c m' s' := by
  have hcfg := hsame.config (by decide)
  have hnow := hsame.now (by decide)
  have hdel := hsame.delivered (by decide)
  have hdrops := hsame.drops (by decide)
  have hlen' : m'.lanes.val.length = m.lanes.val.length := by rw [hlanes, List.length_set]
  have hget : ∀ t (ht' : t < m'.lanes.val.length),
      m'.lanes.val[t] = if t = target then l' else m.lanes.val[t]'(by omega) := by
    intro t ht'
    rw [List.getElem_of_eq hlanes, List.getElem_set]
    by_cases e : t = target
    · subst e; simp
    · simp [e, Ne.symm e]
  refine
    { config := hcfg ▸ inv.config
      lanes_len := by rw [hlen']; exact inv.lanes_len
      lane_len := fun t ht' => ?_
      firsts := hfirsts
      now := by rw [← hnow, snow]; exact inv.now
      taken := by rw [hmtaken, staken, inv.taken]
      delivered := by rw [← hdel, sdel]; exact inv.delivered
      drops := by rw [← hdrops, sdrops]; exact inv.drops
      held := by rw [hmheld, sheld, List.length_append, inv.held]; rfl
      lanes := fun t ht' => ?_ }
  · rw [hget t ht']
    split
    · rename_i e; subst e; rw [hrows]; exact inv.lane_len t ht
    · exact inv.lane_len t (by omega)
  · have old := inv.lanes t (by omega)
    rw [hget t ht', hkeys]
    by_cases e : t = target
    · subst e
      rw [iteT rfl, iteT rfl]
      exact
        { heap := hheap
          rows := by
            rw [dueOf_snoc sheld, iteT htar]
            simp only [List.map_append, List.map_cons, List.map_nil]
            exact hperm.trans (List.Perm.append_right _ old.rows)
          count := by rw [hsched, occupancy_snoc sheld, iteT htar, old.count]
          first := by rw [Option.map_map]; rfl }
    · have hne : ¬ h.target = t := fun hc => e (hc.symm.trans htar)
      rw [iteF e, iteF e]
      have h1 : dueOf s' t = dueOf s t := by
        rw [dueOf_snoc sheld, iteF hne, List.append_nil]
      have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
        rw [occupancy_snoc sheld, iteF hne, Nat.add_zero]
      exact
        { heap := old.heap
          rows := by rw [h1]; exact old.rows
          count := by rw [h2]; exact old.count
          first := old.first }

/-- Frame for `Inv` when only `lanes`, `firsts`, `held`, and `delivered` change
(a packet delivered from `port`). -/
theorem frame_deliver {c : NetworkSpec.Config} {m m' : Net} {s s' : NetworkSpec.State}
    (inv : Inv c m s) (hsame : NetSameExcept [.lanes, .firsts, .held, .delivered] m m')
    (port : Nat) (l' : Lane) (hp : port < m.lanes.val.length)
    (hlanes : m'.lanes.val = m.lanes.val.set port l')
    (hrows : l'.rows.val.length = (m.lanes.val[port]).rows.val.length)
    (hfirsts : RInv u128Lt m'.firsts c.links.length)
    (hkeys : ∀ j, keyOf m'.firsts j =
      if j = port then (get l'.rows.val 0).map (fun d => d.deadline) else keyOf m.firsts j)
    (hmheld : m'.held.val = s'.held.length)
    (hmdel : m'.delivered.val = s'.delivered)
    (snow : s'.now = s.now) (staken : s'.taken = s.taken) (sdrops : s'.drops = s.drops)
    (hlane_port : LaneInv s' port l' ((get l'.rows.val 0).map (fun d => d.deadline)))
    (hlane_other : ∀ t (ht : t < m.lanes.val.length), t ≠ port →
      LaneInv s' t (m.lanes.val[t]) (keyOf m.firsts t)) : Inv c m' s' := by
  have hcfg := hsame.config (by decide)
  have hnow := hsame.now (by decide)
  have htaken := hsame.taken (by decide)
  have hdrops := hsame.drops (by decide)
  have hlen' : m'.lanes.val.length = m.lanes.val.length := by rw [hlanes, List.length_set]
  have hget : ∀ t (ht' : t < m'.lanes.val.length),
      m'.lanes.val[t] = if t = port then l' else m.lanes.val[t]'(by omega) := by
    intro t ht'
    rw [List.getElem_of_eq hlanes, List.getElem_set]
    by_cases e : t = port
    · subst e; simp
    · simp [e, Ne.symm e]
  refine
    { config := hcfg ▸ inv.config
      lanes_len := by rw [hlen']; exact inv.lanes_len
      lane_len := fun t ht' => ?_
      firsts := hfirsts
      now := by rw [← hnow, snow]; exact inv.now
      taken := by rw [← htaken, staken]; exact inv.taken
      delivered := hmdel
      drops := by rw [← hdrops, sdrops]; exact inv.drops
      held := hmheld
      lanes := fun t ht' => ?_ }
  · rw [hget t ht']
    split
    · rename_i e; subst e; rw [hrows]; exact inv.lane_len t hp
    · exact inv.lane_len t (by omega)
  · rw [hget t ht', hkeys]
    by_cases et : t = port
    · subst et
      rw [iteT rfl, iteT rfl]
      exact hlane_port
    · rw [iteF et, iteF et]
      exact hlane_other t (by omega) et

end WireInvNet
