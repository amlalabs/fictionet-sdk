module

public import NetFate

@[expose] public section

/-! # Taking packets

Theorems about the Aeneas translation of `Network::arrive` and
`Network::take` (with its loop) in `network/src/lib.rs`, one per translated
function. Taking a packet on a machine that stands for a model state leaves
a machine that stands for the model's next state, and hands on the model's
drop note, if any. Taking a batch does that packet by packet while `taken`
can count them, and leaves the rest with the host, as the spec's `take`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild NetHeap NetRanked
open NetModel

namespace NetTake

/-! ## Rows of a store -/

theorem length_filterMap_id {T : Type} :
    ∀ l : List (Option T), (∀ x ∈ l, x.isSome = true) → (l.filterMap id).length = l.length
  | [], _ => rfl
  | none :: l, h => by have := h none (by simp); simp at this
  | some x :: l, h => by
    rw [List.filterMap_cons_some (f := id) (b := x) rfl, List.length_cons, List.length_cons,
      length_filterMap_id l (fun y hy => h y (by simp [hy]))]

/-- A heap holds as many items as its length. -/
theorem contents_length {T : Type} {lt : T → T → Bool} {rows : List (Option T)} {len : Nat}
    (h : Heap lt rows len) : (contents rows len).length = len := by
  have hle := h.le
  unfold contents
  rw [length_filterMap_id, List.length_take, Nat.min_eq_left hle]
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take] at hi
  have hf := h.full i (by omega)
  rw [get_eq _ _ (by omega)] at hf
  rw [← he, List.getElem_take]
  exact hf

/-- After `place` at the end of the first `len` rows, the first `len + 1`
rows are those rows and the item. -/
theorem take_placed {T : Type} (rows rows' : List (Option T)) (len : Nat) (item : T)
    (hle : len ≤ rows.length) (hlen : rows'.length = max rows.length (len + 1))
    (hget : ∀ i, get rows' i = if i = len then some item else get rows i) :
    rows'.take (len + 1) = rows.take len ++ [some item] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_append, List.length_singleton]
    omega
  · intro i h1 h2
    rw [List.length_take] at h1
    have hg := hget i
    rw [get_eq _ _ (by omega)] at hg
    rw [List.getElem_take, hg]
    by_cases hil : i = len
    · subst hil
      rw [iteT rfl, List.getElem_append_right (by rw [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left hle]
    · rw [iteF hil, List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
        get_eq _ _ (by omega)]

/-! ## The relation, kept -/

/-- A link's rows stand for the same model rows in any state with the same
held rows. -/
theorem laneInv_same {s s' : NetworkSpec.State} (hh : s'.held = s.held) {t : Nat}
    {l : fictionet_network.Lane Packet} {first : Option U128} (h : LaneInv s t l first) : LaneInv s' t l first := by
  have h1 : dueOf s' t = dueOf s t := by unfold dueOf; rw [hh]
  have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
    unfold NetworkSpec.occupancy; rw [hh]
  exact ⟨h.heap, by rw [h1]; exact h.rows, by rw [h2]; exact h.held, h.first⟩

/-- A pair's rows stand for the same model rows in any state with the same
held rows and clock. -/
theorem holdInv_same {c : NetworkSpec.Config} {s s' : NetworkSpec.State} (hh : s'.held = s.held)
    (hn : s'.now = s.now) {k : Key} {h : fictionet_network.Hold Packet} {edge : Option U128}
    (hi : HoldInv c s k h edge) : HoldInv c s' k h edge := by
  have h1 : heldOf s' k.from.val k.to.val = heldOf s k.from.val k.to.val := by
    unfold heldOf; rw [hh]
  exact ⟨hi.le, hi.next, by rw [h1]; exact hi.rows, by rw [h1, hn]; exact hi.edge⟩

/-- A dropped packet: the counts move and nothing else. -/
theorem inv_drop {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {s : NetworkSpec.State}
    (inv : Inv c m s) (taken : U64) (drops : fictionet_network.Counts) (reason : NetworkSpec.DropReason)
    (ht : taken.val = s.taken + 1) (hd : countsOf drops = s.drops.add reason) :
    Inv c { m with taken := taken, drops := drops }
      { s with taken := s.taken + 1, drops := s.drops.add reason } :=
  { config := inv.config, room := inv.room, lanes_len := inv.lanes_len, holds_len := inv.holds_len,
    firsts := inv.firsts, edges := inv.edges, now := inv.now, taken := ht,
    delivered := inv.delivered, drops := hd, held := inv.held,
    lanes := fun t ht => by apply laneInv_same (s := s) _ (inv.lanes t ht); rfl,
    holds := fun k hk hp => by apply holdInv_same (s := s) _ _ (inv.holds k hk hp) <;> rfl,
    marked := inv.marked, lane_cap := inv.lane_cap, hold_cap := inv.hold_cap,
    marked_cap := inv.marked_cap }

/-- A row with a due time: the link to its port gains it, in the heap and
in the count; no other link and no pair changes. -/
theorem inv_due {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {s : NetworkSpec.State}
    (inv : Inv c m s) (m' : fictionet_network.Network Packet) (s' : NetworkSpec.State) (h : NetworkSpec.Held)
    (target : Nat) (l' : fictionet_network.Lane Packet) (ht : target < m.lanes.val.length)
    (hlanes : m'.lanes.val = m.lanes.val.set target l')
    (hlheld : l'.held.val = (m.lanes.val[target]).held.val + 1)
    (hheap : Heap dueLt l'.rows.val l'.scheduled.val)
    (hperm : ((contents l'.rows.val l'.scheduled.val).map dueRow).Perm
      ((contents (m.lanes.val[target]).rows.val (m.lanes.val[target]).scheduled.val).map dueRow ++
        [dueModel h]))
    (hfirsts : RInv u128Lt m'.firsts c.links.length)
    (hkeys : ∀ j, keyOf m'.firsts j =
      if j = target then (get l'.rows.val 0).map (fun d => d.deadline) else keyOf m.firsts j)
    (hcfg : m'.config = m.config) (hholds : m'.holds = m.holds) (hedges : m'.edges = m.edges)
    (hdd : m'.drops_due = m.drops_due) (hdr : m'.dropping = m.dropping) (hnow : m'.now = m.now)
    (hmheld : m'.held.val = m.held.val + 1) (hmtaken : m'.taken.val = m.taken.val + 1)
    (hdel : m'.delivered = m.delivered) (hdrops : m'.drops = m.drops)
    (hcap : l'.rows.val.length ≤ roomOf c target)
    (htar : h.target = target) (hdue : h.due.isSome = true)
    (sheld : s'.held = s.held ++ [h]) (snow : s'.now = s.now) (staken : s'.taken = s.taken + 1)
    (sdel : s'.delivered = s.delivered) (sdrops : s'.drops = s.drops) : Inv c m' s' := by
  have hdn : h.due ≠ none := by intro e; rw [e] at hdue; cases hdue
  refine { config := by rw [hcfg]; exact inv.config, room := inv.room,
           lanes_len := by rw [hlanes, List.length_set]; exact inv.lanes_len,
           holds_len := by rw [hholds, hcfg]; exact inv.holds_len,
           firsts := hfirsts, edges := by rw [hedges, hcfg]; exact inv.edges,
           now := by rw [hnow, snow]; exact inv.now,
           taken := by rw [hmtaken, staken, inv.taken],
           delivered := by rw [hdel, sdel]; exact inv.delivered,
           drops := by rw [hdrops, sdrops]; exact inv.drops,
           held := by rw [hmheld, sheld, List.length_append, inv.held]; rfl,
           lanes := ?_, holds := ?_, marked := by rw [hdd, hdr]; exact inv.marked,
           lane_cap := ?_, hold_cap := ?_,
           marked_cap := by rw [hdd, hcfg]; exact inv.marked_cap }
  · intro t ht'
    have htl : t < m.lanes.val.length := by rw [hlanes, List.length_set] at ht'; exact ht'
    have old := inv.lanes t htl
    by_cases e : t = target
    · subst e
      have hl : m'.lanes.val[t] = l' := by simp [hlanes]
      rw [hl, hkeys, iteT rfl]
      refine ⟨hheap, ?_, ?_, ?_⟩
      · rw [dueOf_snoc sheld, iteT ⟨htar, hdue⟩]
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact hperm.trans (List.Perm.append_right _ old.rows)
      · rw [hlheld, occupancy_snoc sheld, iteT htar, old.held]
      · rw [Option.map_map]; rfl
    · have hne : ¬ h.target = t := fun hc => e (hc.symm.trans htar)
      have hl : m'.lanes.val[t] = m.lanes.val[t] := by
        simp [hlanes, Ne.symm e]
      rw [hl, hkeys, iteF e]
      have h1 : dueOf s' t = dueOf s t := by
        rw [dueOf_snoc sheld, iteF (fun hc => hne hc.1), List.append_nil]
      have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
        rw [occupancy_snoc sheld, iteF hne, Nat.add_zero]
      exact ⟨old.heap, by rw [h1]; exact old.rows, by rw [h2]; exact old.held, old.first⟩
  · intro k hk hp
    have hk' : k ∈ m.config.windows.keys.val := by rw [← hcfg]; exact hk
    have hp' : k.pair.val < m.holds.val.length := by rw [← hholds]; exact hp
    have old := inv.holds k hk' hp'
    have h1 : heldOf s' k.from.val k.to.val = heldOf s k.from.val k.to.val := by
      rw [heldOf_snoc sheld, iteF (fun hc => hdn hc.1), List.append_nil]
    have hl : m'.holds.val[k.pair.val] = m.holds.val[k.pair.val] := by simp [hholds]
    rw [hl, hedges]
    exact ⟨old.le, old.next, by rw [h1]; exact old.rows, by rw [h1, snow]; exact old.edge⟩
  · intro t ht'
    have htl : t < m.lanes.val.length := by rw [hlanes, List.length_set] at ht'; exact ht'
    by_cases e : t = target
    · subst e
      have hl : m'.lanes.val[t] = l' := by simp [hlanes]
      rw [hl]
      exact hcap
    · have hl : m'.lanes.val[t] = m.lanes.val[t] := by
        simp [hlanes, Ne.symm e]
      rw [hl]
      exact inv.lane_cap t htl
  · intro k hk hp
    have hk' : k ∈ m.config.windows.keys.val := by rw [← hcfg]; exact hk
    have hp' : k.pair.val < m.holds.val.length := by rw [← hholds]; exact hp
    have hl : m'.holds.val[k.pair.val] = m.holds.val[k.pair.val] := by simp [hholds]
    rw [hl]
    exact inv.hold_cap k hk' hp'

/-- A row a window holds: its pair gains it at the end, the link to its port
counts it, and the pair's key in `edges` is the next start or stop of its
windows; no other link or pair changes. -/
theorem inv_held {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {s : NetworkSpec.State}
    (inv : Inv c m s) (m' : fictionet_network.Network Packet) (s' : NetworkSpec.State) (h : NetworkSpec.Held)
    (k : Key) (hk : k ∈ m.config.windows.keys.val) (lane' : fictionet_network.Lane Packet)
    (hold' : fictionet_network.Hold Packet) (w : fictionet_network.Waiting Packet)
    (ht : k.to.val < m.lanes.val.length) (hp : k.pair.val < m.holds.val.length)
    (hlanes : m'.lanes.val = m.lanes.val.set k.to.val lane')
    (hlrows : lane'.rows = (m.lanes.val[k.to.val]).rows)
    (hlsched : lane'.scheduled = (m.lanes.val[k.to.val]).scheduled)
    (hlheld : lane'.held.val = (m.lanes.val[k.to.val]).held.val + 1)
    (hholds : m'.holds.val = m.holds.val.set k.pair.val hold')
    (hlen : hold'.len.val = (m.holds.val[k.pair.val]).len.val + 1)
    (hnext : hold'.next = (m.holds.val[k.pair.val]).next)
    (hrl : hold'.rows.val.length =
      max (m.holds.val[k.pair.val]).rows.val.length ((m.holds.val[k.pair.val]).len.val + 1))
    (hrows : ∀ i, get hold'.rows.val i =
      if i = (m.holds.val[k.pair.val]).len.val then some w
      else get (m.holds.val[k.pair.val]).rows.val i)
    (hw : waitRow w = waitModel h)
    (hedges : RInv u128Lt m'.edges m.config.windows.pairs.val.length)
    (hkeys : ∀ j, j ≠ k.pair.val → keyOf m'.edges j = keyOf m.edges j)
    (hkey : (keyOf m'.edges k.pair.val).map (·.val) =
      nextBoundary (pairOf c.windows k.from.val k.to.val) s.now)
    (hcfg : m'.config = m.config) (hfirsts : m'.firsts = m.firsts)
    (hdd : m'.drops_due = m.drops_due) (hdr : m'.dropping = m.dropping) (hnow : m'.now = m.now)
    (hmheld : m'.held.val = m.held.val + 1) (hmtaken : m'.taken.val = m.taken.val + 1)
    (hdel : m'.delivered = m.delivered) (hdrops : m'.drops = m.drops)
    (hcap : hold'.rows.val.length ≤ roomOf c k.to.val)
    (hsrc : h.packet.source = k.from.val) (htar : h.target = k.to.val) (hdue : h.due = none)
    (sheld : s'.held = s.held ++ [h]) (snow : s'.now = s.now) (staken : s'.taken = s.taken + 1)
    (sdel : s'.delivered = s.delivered) (sdrops : s'.drops = s.drops) : Inv c m' s' := by
  have hK := inv.config.windows.keys
  have hnd : ¬ (h.due.isSome = true) := by rw [hdue]; simp
  -- Another key is another pair.
  have hother : ∀ k' ∈ m.config.windows.keys.val, k' ≠ k → k'.pair.val ≠ k.pair.val := by
    intro k' hk'' e e2
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hk''
    obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hk
    have hij := hK.inj i j hi hj (by rw [hei, hej]; scalar_tac)
    subst hij
    exact e (hei.symm.trans hej)
  refine { config := by rw [hcfg]; exact inv.config, room := inv.room,
           lanes_len := by rw [hlanes, List.length_set]; exact inv.lanes_len,
           holds_len := by rw [hholds, List.length_set, hcfg]; exact inv.holds_len,
           firsts := by rw [hfirsts]; exact inv.firsts,
           edges := by rw [hcfg]; exact hedges,
           now := by rw [hnow, snow]; exact inv.now,
           taken := by rw [hmtaken, staken, inv.taken],
           delivered := by rw [hdel, sdel]; exact inv.delivered,
           drops := by rw [hdrops, sdrops]; exact inv.drops,
           held := by rw [hmheld, sheld, List.length_append, inv.held]; rfl,
           lanes := ?_, holds := ?_, marked := by rw [hdd, hdr]; exact inv.marked,
           lane_cap := ?_, hold_cap := ?_,
           marked_cap := by rw [hdd, hcfg]; exact inv.marked_cap }
  · intro t ht'
    have htl : t < m.lanes.val.length := by rw [hlanes, List.length_set] at ht'; exact ht'
    have old := inv.lanes t htl
    have h1 : dueOf s' t = dueOf s t := by
      rw [dueOf_snoc sheld, iteF (fun hc => hnd hc.2), List.append_nil]
    by_cases e : t = k.to.val
    · subst e
      have hl : m'.lanes.val[k.to.val] = lane' := by simp [hlanes]
      rw [hl, hfirsts]
      refine ⟨by rw [hlrows, hlsched]; exact old.heap, by rw [h1, hlrows, hlsched]; exact old.rows,
        by rw [hlheld, occupancy_snoc sheld, iteT htar, old.held], by rw [hlrows]; exact old.first⟩
    · have hne : ¬ h.target = t := fun hc => e (hc.symm.trans htar)
      have hl : m'.lanes.val[t] = m.lanes.val[t] := by
        simp [hlanes, Ne.symm e]
      rw [hl, hfirsts]
      have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
        rw [occupancy_snoc sheld, iteF hne, Nat.add_zero]
      exact ⟨old.heap, by rw [h1]; exact old.rows, by rw [h2]; exact old.held, old.first⟩
  · intro k' hk' hp'
    have hk'' : k' ∈ m.config.windows.keys.val := by rw [← hcfg]; exact hk'
    have hp'' : k'.pair.val < m.holds.val.length := by
      rw [hholds, List.length_set] at hp'; exact hp'
    have old := inv.holds k' hk'' hp''
    by_cases e : k' = k
    · subst e
      have hl : m'.holds.val[k'.pair.val] = hold' := by simp [hholds]
      rw [hl]
      have hsnoc : heldOf s' k'.from.val k'.to.val = heldOf s k'.from.val k'.to.val ++ [h] := by
        rw [heldOf_snoc sheld, iteT ⟨hdue, hsrc, htar⟩]
      refine ⟨by rw [hlen, hrl]; omega, by rw [hnext]; exact old.next, ?_, ?_⟩
      · rw [hlen, take_placed _ _ _ w old.le hrl hrows, hsnoc]
        simp only [List.map_append, List.map_cons, List.map_nil, Option.map_some, hw]
        rw [old.rows]
      · rw [hkey, hsnoc, snow]
        simp
    · obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hk''
      obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hk
      have hpair := hother k' hk'' e
      have hports : ¬ (h.due = none ∧ h.packet.source = k'.from.val ∧ h.target = k'.to.val) := by
        rintro ⟨_, h2, h3⟩
        have hij := keys_unique hK i j hi hj (by rw [hei, hej, ← h2, hsrc])
          (by rw [hei, hej, ← h3, htar])
        subst hij
        exact e (hei.symm.trans hej)
      have hl : m'.holds.val[k'.pair.val] = m.holds.val[k'.pair.val] := by
        simp [hholds, Ne.symm hpair]
      have h1 : heldOf s' k'.from.val k'.to.val = heldOf s k'.from.val k'.to.val := by
        rw [heldOf_snoc sheld, iteF hports, List.append_nil]
      rw [hl, hkeys _ hpair]
      exact ⟨old.le, old.next, by rw [h1]; exact old.rows, by rw [h1, snow]; exact old.edge⟩
  · intro t ht'
    have htl : t < m.lanes.val.length := by rw [hlanes, List.length_set] at ht'; exact ht'
    by_cases e : t = k.to.val
    · subst e
      have hl : m'.lanes.val[k.to.val] = lane' := by simp [hlanes]
      rw [hl, hlrows]
      exact inv.lane_cap k.to.val htl
    · have hl : m'.lanes.val[t] = m.lanes.val[t] := by
        simp [hlanes, Ne.symm e]
      rw [hl]
      exact inv.lane_cap t htl
  · intro k' hk' hp'
    have hk'' : k' ∈ m.config.windows.keys.val := by rw [← hcfg]; exact hk'
    have hp'' : k'.pair.val < m.holds.val.length := by
      rw [hholds, List.length_set] at hp'; exact hp'
    by_cases e : k' = k
    · subst e
      have hl : m'.holds.val[k'.pair.val] = hold' := by simp [hholds]
      rw [hl]
      exact hcap
    · have hl : m'.holds.val[k'.pair.val] = m.holds.val[k'.pair.val] := by
        simp [hholds, Ne.symm (hother k' hk'' e)]
      rw [hl]
      exact inv.hold_cap k' hk'' hp''

/-! ## `arrive` -/

/-- `arrive` takes one packet from the current port: the machine stands for
the model's state after `arrive`, and the model's drop note, if any, is
added to the notes. -/
theorem arrive_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (packet : Packet)
    (notes : List (fictionet_network.Dropped Packet)) (room : s.taken + 1 < NetworkSpec.Limit) :
    fictionet_network.Network.arrive asRef collect m packet notes ⦃ x =>
      Inv c x.1 (NetworkSpec.arrive s m.«at».val (bytesOf packet)).1 ∧
      (∃ ds, x.2 = notes ++ ds ∧
        ds.map noteOf = (NetworkSpec.arrive s m.«at».val (bytesOf packet)).2.toList.map shown) ∧
      x.1.config = m.config ∧ x.1.«at» = m.«at» ⦄ := by
  unfold fictionet_network.Network.arrive
  have hgood := NetReach.good r
  have hacc : s.taken = s.delivered + s.drops.total + s.held.length := hgood.counted
  have hlim : s.taken + 1 < 2 ^ 64 := room
  have htaken := inv.taken
  have hheld := inv.held
  have hum : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h]; scalar_tac
    · rw [h]
  have hbytes : NetHeader.specBytes (Slice.from packet.val packet.property).val = bytesOf packet := by
    rw [Slice.from_val]; rfl
  simp only [asRef, bind_ok]
  step with fate_spec c m s inv r m.«at» (Slice.from packet.val packet.property) as ⟨fate, hfate⟩
  rw [hbytes] at hfate
  step as ⟨i, hi⟩
  cases fate with
  | Drop reason =>
    simp only
    have hf : NetworkSpec.fate s (arriving s m.«at».val (bytesOf packet)) = .drop (reasonOf reason) :=
      hfate
    have htot : (countsOf m.drops).total < U64.max := by
      rw [inv.drops]; scalar_tac
    step with NetBasics.count_spec m.drops reason htot as ⟨cnt, hcnt⟩
    simp only [collect, bind_ok]
    refine (spec_ok _).2 ?_
    rw [arrive_drop s _ _ _ hf]
    refine ⟨inv_drop inv i cnt _ (by rw [hi, htaken]) (by rw [hcnt, inv.drops]), ⟨[_], rfl, ?_⟩,
      rfl, rfl⟩
    rfl
  | Due target due =>
    simp only
    obtain ⟨⟨base, hf⟩, link, hlink, hocc⟩ := hfate
    have htc : target.val < c.links.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hlink
      cases hlink
    have htl : target.val < m.lanes.val.length := by rw [inv.lanes_len]; exact htc
    have hmem : link ∈ c.links := List.mem_of_getElem? hlink
    have hroom := inv.room link hmem
    have old := inv.lanes target.val htl
    have hlh := old.held
    have hroomOf : roomOf c target.val = link.holds := by simp [roomOf, hlink]
    have hsc : (m.lanes.val[target.val]).scheduled.val ≤ NetworkSpec.occupancy s target.val := by
      have h1 := contents_length old.heap
      have h2 := old.rows.length_eq
      rw [List.length_map, List.length_map, h1] at h2
      have h3 := dueOf_le s target.val
      omega
    have hsched : (m.lanes.val[target.val]).scheduled.val < Usize.max := by omega
    step as ⟨l, back, hl, hback⟩
    subst hl hback
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hs := NetBasics.schedule_spec
      { m with
        lanes := m.lanes.set target { m.lanes.val[target.val] with held := i1 },
        held := i2, taken := i }
      target { packet := packet, source := m.«at», ordinal := m.taken, deadline := due } c.links.length
      (by simp only [alloc.vec.Vec.set_val_eq, List.length_set]; exact htl) htc
      (by simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]; exact old.heap)
      (by simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]; exact hsched) inv.firsts
    step with hs as ⟨m', l', hl1, hl2, hl3, hlen', hl4, hl5, hf', hk', hcfg', hholds', hedges', hdd',
      hdr', hat', hnow', hheld', htaken', hdel', hdrops'⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self, List.set_set] at hl1 hl2 hlen' hl5
    have hcap : l'.rows.val.length ≤ roomOf c target.val := by
      have h0 := inv.lane_cap target.val htl
      rw [hlen', hroomOf]
      omega
    rw [arrive_keep s _ _ _ hf]
    have hrow : dueRow ({ packet := packet, source := m.«at», ordinal := m.taken, deadline := due } : fictionet_network.Due Packet) =
        dueModel ⟨arriving s m.«at».val (bytesOf packet), target.val, base, some due.val⟩ := by
      simp only [dueRow, dueModel, arriving, htaken]
      rfl
    have hperm := hl5.map dueRow
    simp only [List.map_append, List.map_cons, List.map_nil] at hperm
    rw [hrow] at hperm
    exact ⟨inv_due inv m' _ _ target.val l' htl hl1 (by rw [hl2]; exact hi1) hl4 hperm hf' hk' hcfg'
        hholds' hedges' hdd' hdr' hnow' (by rw [hheld']; exact hi2) (by rw [htaken']; exact hi) hdel'
        hdrops' hcap rfl rfl rfl rfl rfl rfl rfl,
      ⟨[], by simp, rfl⟩, hcfg', hat'⟩
  | Held target base pair «until» =>
    simp only
    obtain ⟨hf, ⟨link, hlink, hocc⟩, k, hk, hkf, hkt, hkp, huntil⟩ := hfate
    subst hkt hkp
    rw [← hkf] at huntil
    have htc : k.to.val < c.links.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hlink
      cases hlink
    have htl : k.to.val < m.lanes.val.length := by rw [inv.lanes_len]; exact htc
    have hmem : link ∈ c.links := List.mem_of_getElem? hlink
    have hroom := inv.room link hmem
    have old := inv.lanes k.to.val htl
    have hlh := old.held
    obtain ⟨hpl, -, -, -⟩ := inv.config.windows.keys.answer k hk
    have hph : k.pair.val < m.holds.val.length := by rw [inv.holds_len]; exact hpl
    have oldh := inv.holds k hk hph
    have hle := oldh.le
    have hlen : (m.holds.val[k.pair.val]).len.val = (heldOf s k.from.val k.to.val).length := by
      have h1 := congrArg List.length oldh.rows
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle] at h1
      exact h1
    have hlen_lt : (m.holds.val[k.pair.val]).len.val < Usize.max := by
      have h3 := heldOf_le s k.from.val k.to.val
      omega
    step as ⟨l, back, hl, hback⟩
    subst hl hback
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨hold, back1, hh, hback1⟩
    subst hh hback1
    step with place_spec _ _ _ hle hlen_lt as ⟨v, hvl, hvg⟩
    step as ⟨i3, hi3⟩
    have hcap : v.val.length ≤ roomOf c k.to.val := by
      have h0 := inv.hold_cap k hk hph
      have h3 := heldOf_le s k.from.val k.to.val
      have hroomOf : roomOf c k.to.val = link.holds := by simp [roomOf, hlink]
      rw [hvl, hroomOf]
      omega
    rw [arrive_keep s _ _ _ hf]
    -- The machine left, whatever the pair's key in `edges` became.
    have fin : ∀ edges' : fictionet_network.heap.Ranked U128,
        RInv u128Lt edges' m.config.windows.pairs.val.length →
        (∀ j, j ≠ k.pair.val → keyOf edges' j = keyOf m.edges j) →
        (keyOf edges' k.pair.val).map (·.val) =
          nextBoundary (pairOf c.windows k.from.val k.to.val) s.now →
        Inv c
          { m with
            lanes := m.lanes.set k.to
              { rows := (m.lanes.val[k.to.val]).rows, scheduled := (m.lanes.val[k.to.val]).scheduled,
                held := i1 },
            holds := m.holds.set k.pair
              { rows := v, len := i3, next := (m.holds.val[k.pair.val]).next },
            edges := edges', held := i2, taken := i }
          { s with
            taken := s.taken + 1,
            held := s.held ++
              [⟨arriving s m.«at».val (bytesOf packet), k.to.val, base.val, none⟩] } := by
      intro edges' hr hks hkey
      have hw : waitRow ({ packet := packet, source := m.«at», ordinal := m.taken, base := base } : fictionet_network.Waiting Packet) =
          waitModel ⟨arriving s m.«at».val (bytesOf packet), k.to.val, base.val, none⟩ := by
        simp only [waitRow, waitModel, arriving, htaken]
      exact inv_held inv _ _ _ k hk
        { rows := (m.lanes.val[k.to.val]).rows, scheduled := (m.lanes.val[k.to.val]).scheduled,
          held := i1 }
        { rows := v, len := i3, next := (m.holds.val[k.pair.val]).next }
        { packet := packet, source := m.«at», ordinal := m.taken, base := base } htl hph
        (by simp only [alloc.vec.Vec.set_val_eq]) rfl rfl hi1
        (by simp only [alloc.vec.Vec.set_val_eq]) hi3 rfl hvl hvg hw hr hks hkey
        rfl rfl rfl rfl rfl hi2 hi rfl rfl hcap hkf.symm rfl rfl rfl rfl rfl rfl rfl
    split
    · rename_i h1
      have hz : (m.holds.val[k.pair.val]).len.val = 0 := by scalar_tac
      have hempty : heldOf s k.from.val k.to.val = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      have hedge := oldh.edge
      rw [iteT hempty] at hedge
      cases «until» with
      | none =>
        simp only
        refine (spec_ok _).2 ⟨fin m.edges inv.edges (fun _ _ => rfl) ?_, ⟨[], by simp, rfl⟩, rfl, rfl⟩
        rw [hedge, ← huntil]
        rfl
      | some u =>
        simp only
        step as ⟨i4, hi4⟩
        step with set_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt u128_order
          u128_pure m.edges _ inv.edges k.pair i4 hpl as ⟨r', hr', hkeys'⟩
        refine ⟨fin r' hr' (fun j hj => by rw [hkeys', iteF hj]) ?_, [], by simp, rfl⟩
        rw [hkeys', iteT rfl, ← huntil, hi4]
        exact congrArg some (U64.cast_U128_val_eq u)
    · rename_i h1
      have hnz : ¬ heldOf s k.from.val k.to.val = [] := by
        intro e
        rw [e] at hlen
        apply h1
        scalar_tac
      have hedge := oldh.edge
      rw [iteF hnz] at hedge
      exact (spec_ok _).2 ⟨fin m.edges inv.edges (fun _ _ => rfl) hedge, ⟨[], by simp, rfl⟩, rfl, rfl⟩

/-! ## `take` -/

/-- What `take` leaves, for a machine `m` that stood for `s`: the machine
stands for the model's state after `take`, which a run reaches; the packets
left with the host are the ones the model refuses; the notes gained are the
model's; the configuration and the current port are unchanged. -/
abbrev Taken (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (inputs : List Packet) (notes : List (fictionet_network.Dropped Packet))
    (x : fictionet_network.Network Packet × List Packet × List (fictionet_network.Dropped Packet)) : Prop :=
  Inv c x.1 (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
  NetReach.Reach c (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
  x.2.1.map bytesOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.2 ∧
  (∃ ds, x.2.2 = notes ++ ds ∧
    ds.map noteOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.1.map shown) ∧
  x.1.config = m.config ∧ x.1.«at» = m.«at»

/-- The machine, the packets left and the notes the loop of `take` answers
with, field by field. -/
def built (x : fictionet_network.setup.Config × alloc.vec.Vec (fictionet_network.Lane Packet) × fictionet_network.heap.Ranked U128 ×
    alloc.vec.Vec (fictionet_network.Hold Packet) × fictionet_network.heap.Ranked U128 × alloc.vec.Vec (Option fictionet_network.Head) ×
    Usize × Usize × Time × U64 × U64 × U64 × fictionet_network.Counts × List Packet ×
    List (fictionet_network.Dropped Packet)) : fictionet_network.Network Packet × List Packet × List (fictionet_network.Dropped Packet) :=
  ({ config := x.1, lanes := x.2.1, firsts := x.2.2.1, holds := x.2.2.2.1, edges := x.2.2.2.2.1,
     drops_due := x.2.2.2.2.2.1, dropping := x.2.2.2.2.2.2.1, «at» := x.2.2.2.2.2.2.2.1,
     now := x.2.2.2.2.2.2.2.2.1, held := x.2.2.2.2.2.2.2.2.2.1, taken := x.2.2.2.2.2.2.2.2.2.2.1,
     delivered := x.2.2.2.2.2.2.2.2.2.2.2.1, drops := x.2.2.2.2.2.2.2.2.2.2.2.2.1 },
    x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem take_loop_unfold {P I F : Type} (asref : core.convert.AsRef P (Slice U8))
    (source : Source I P) (fn : core.ops.function.FnMut F (fictionet_network.Dropped P) Unit)
    (m : fictionet_network.Network P) (inputs : I) (notes : F) :
    fictionet_network.Network.take_loop asref source fn m inputs notes =
      Std.bind (fictionet_network.Network.take_loop.body asref source fn m inputs notes) (fun r =>
        match r with
        | cont x => fictionet_network.Network.take_loop asref source fn x.1 x.2.1 x.2.2
        | done x => ok x) := by
  unfold fictionet_network.Network.take_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b, c⟩ | x <;> rfl

/-- The loop of `take`, by induction on the packets left to take (the
measure is their number): each is taken by `arrive` while `taken` can count
it, and the rest stay with the host. -/
theorem take_loop_spec (c : NetworkSpec.Config) :
    ∀ (inputs : List Packet) (m : fictionet_network.Network Packet) (s : NetworkSpec.State), Inv c m s →
      NetReach.Reach c s → ∀ (notes : List (fictionet_network.Dropped Packet)), m.«at».val < c.links.length →
      fictionet_network.Network.take_loop asRef listSource collect m inputs notes ⦃ x =>
        Taken c m s inputs notes (built x) ⦄ := by
  intro inputs
  induction inputs with
  | nil =>
    intro m s inv r notes attached
    rw [take_loop_unfold]
    simp only [fictionet_network.Network.take_loop.body, listSource]
    split
    · simp only [bind_ok, uncurry_apply_pair, spec_ok]
      exact ⟨inv, r, rfl, ⟨[], (List.append_nil _).symm, rfl⟩, rfl, rfl⟩
    · simp only [bind_ok, spec_ok]
      exact ⟨inv, r, rfl, ⟨[], (List.append_nil _).symm, rfl⟩, rfl, rfl⟩
  | cons p ps ih =>
    intro m s inv r notes attached
    have htaken := inv.taken
    have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
      simp [core.num.U64.MAX, U64.rMax]
    rw [take_loop_unfold]
    simp only [fictionet_network.Network.take_loop.body, listSource]
    split
    · rename_i hlt
      have room : s.taken + 1 < NetworkSpec.Limit := by
        show s.taken + 1 < 2 ^ 64
        scalar_tac
      simp only [bind_ok, uncurry_apply_pair]
      step with arrive_spec c m s inv r p notes room as ⟨x1, hinv1, ds, hds, hdm, hcfg1, hat1⟩
      obtain ⟨m1, notes1⟩ := x1
      simp only [uncurry_apply_pair, bind_ok]
      have hinv1' : Inv c m1 (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 := hinv1
      have hds' : notes1 = notes ++ ds := hds
      have hcfg1' : m1.config = m.config := hcfg1
      have hat1' : m1.«at» = m.«at» := hat1
      have r1 := NetReach.arrive r m.«at».val (bytesOf p) attached room
      -- The spec's `take`, with the first packet taken.
      have hunf : NetworkSpec.take s m.«at».val ((p :: ps).map bytesOf) [] =
          ((NetworkSpec.take (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 m.«at».val
              (ps.map bytesOf) []).1,
            (NetworkSpec.arrive s m.«at».val (bytesOf p)).2.toList ++
              (NetworkSpec.take (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 m.«at».val
                (ps.map bytesOf) []).2.1,
            (NetworkSpec.take (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 m.«at».val
              (ps.map bytesOf) []).2.2) := by
        rw [List.map_cons, NetReach.take_cons, iteT room]
      apply WP.spec_mono (ih m1 _ hinv1' r1 notes1 (by rw [hat1']; exact attached))
      intro x ⟨h1, h2, h3, ⟨ds2, hds2, hdm2⟩, h5, h6⟩
      rw [hat1'] at h1 h2 h3 hdm2
      refine ⟨by rw [hunf]; exact h1, by rw [hunf]; exact h2, by rw [hunf]; exact h3,
        ⟨ds ++ ds2, by rw [hds2, hds', List.append_assoc], ?_⟩, h5.trans hcfg1', h6.trans hat1'⟩
      rw [hunf]
      simp only [List.map_append]
      rw [hdm, hdm2]
    · rename_i hge
      have full : ¬ s.taken + 1 < NetworkSpec.Limit := by
        show ¬ s.taken + 1 < 2 ^ 64
        scalar_tac
      have ht : NetworkSpec.take s m.«at».val ((p :: ps).map bytesOf) [] =
          (s, [], (p :: ps).map bytesOf) := by
        rw [List.map_cons, NetReach.take_cons, iteF full]
      simp only [bind_ok, spec_ok]
      exact ⟨by rw [ht]; exact inv, by rw [ht]; exact r, by rw [ht]; rfl,
        ⟨[], (List.append_nil _).symm, by rw [ht]; rfl⟩, rfl, rfl⟩

/-- Taking a batch from the current port refines the spec's `take`: the
machine stands for the model's next state, the packets left with the host
are the ones the model refuses, and the notes added are the model's. -/
theorem take_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s)
    (inputs : List Packet) (notes : List (fictionet_network.Dropped Packet))
    (attached : m.«at».val < c.links.length) :
    fictionet_network.Network.take asRef listSource collect m inputs notes ⦃ x =>
      Inv c x.1 (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
      NetReach.Reach c (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
      x.2.1.map bytesOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.2 ∧
      (∃ ds, x.2.2 = notes ++ ds ∧
        ds.map noteOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.1.map shown) ∧
      x.1.config = m.config ∧ x.1.«at» = m.«at» ⦄ := by
  unfold fictionet_network.Network.take
  apply WP.spec_bind (take_loop_spec c inputs m s inv r notes attached)
  intro x hx
  obtain ⟨c0, v, r0, v1, r1, v2, i, i1, t, i2, i3, i4, c1, inputs1, notes1⟩ := x
  exact (spec_ok _).2 hx

#print axioms arrive_spec
#print axioms take_loop_spec
#print axioms take_spec

end NetTake
