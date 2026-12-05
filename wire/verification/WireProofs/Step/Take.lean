module

public import WireProofs.Lemmas.Fate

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
open fictionet_core NetBasic NetSetup NetHeap NetRanked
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

/-! ## The relation, kept -/

/-- A link's rows stand for the same model rows in any state with the same
held rows. -/
theorem laneInv_same {s s' : NetworkSpec.State} (hh : s'.held = s.held) {t : Nat}
    {l : Lane} {first : Option U128} (h : LaneInv s t l first) : LaneInv s' t l first := by
  have h1 : dueOf s' t = dueOf s t := by unfold dueOf; rw [hh]
  have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
    unfold NetworkSpec.occupancy; rw [hh]
  exact ⟨h.heap, by rw [h1]; exact h.rows, by rw [h2]; exact h.count, h.first⟩

/-- A dropped packet: the counts move and nothing else. -/
theorem inv_drop {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (taken : U64) (drops : fictionet_network.Counts)
    (reason : NetworkSpec.DropReason) (ht : taken.val = s.taken + 1)
    (hd : countsOf drops = s.drops.add reason) :
    Inv c { m with taken := taken, drops := drops }
      { s with taken := s.taken + 1, drops := s.drops.add reason } :=
  { config := inv.config, lanes_len := inv.lanes_len, lane_len := inv.lane_len,
    firsts := inv.firsts, now := inv.now, taken := ht, delivered := inv.delivered, drops := hd,
    held := inv.held,
    lanes := fun t ht => laneInv_same (s := s)
      (s' := { s with taken := s.taken + 1, drops := s.drops.add reason }) rfl (inv.lanes t ht) }

/-- A row taken: the link to its port gains it, in the heap and in the
count; no other link changes. -/
theorem inv_due {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (m' : Net) (s' : NetworkSpec.State) (h : NetworkSpec.Held)
    (target : Nat) (l' : Lane) (ht : target < m.lanes.val.length)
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
    (hcfg : m'.config = m.config) (hnow : m'.now = m.now)
    (hmheld : m'.held.val = m.held.val + 1) (hmtaken : m'.taken.val = m.taken.val + 1)
    (hdel : m'.delivered = m.delivered) (hdrops : m'.drops = m.drops)
    (htar : h.target = target)
    (sheld : s'.held = s.held ++ [h]) (snow : s'.now = s.now) (staken : s'.taken = s.taken + 1)
    (sdel : s'.delivered = s.delivered) (sdrops : s'.drops = s.drops) : Inv c m' s' := by
  have hlen' : m'.lanes.val.length = m.lanes.val.length := by rw [hlanes, List.length_set]
  have hget : ∀ t (ht' : t < m'.lanes.val.length),
      m'.lanes.val[t] = if t = target then l' else m.lanes.val[t]'(by omega) := by
    intro t ht'
    rw [List.getElem_of_eq hlanes, List.getElem_set]
    by_cases e : t = target
    · subst e; simp
    · simp [e, Ne.symm e]
  refine { config := by rw [hcfg]; exact inv.config,
           lanes_len := by rw [hlen']; exact inv.lanes_len,
           lane_len := fun t ht' => ?_, firsts := hfirsts,
           now := by rw [hnow, snow]; exact inv.now,
           taken := by rw [hmtaken, staken, inv.taken],
           delivered := by rw [hdel, sdel]; exact inv.delivered,
           drops := by rw [hdrops, sdrops]; exact inv.drops,
           held := by rw [hmheld, sheld, List.length_append, inv.held]; rfl,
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
      refine ⟨hheap, ?_, ?_, ?_⟩
      · rw [dueOf_snoc sheld, iteT htar]
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact hperm.trans (List.Perm.append_right _ old.rows)
      · rw [hsched, occupancy_snoc sheld, iteT htar, old.count]
      · rw [Option.map_map]; rfl
    · have hne : ¬ h.target = t := fun hc => e (hc.symm.trans htar)
      rw [iteF e, iteF e]
      have h1 : dueOf s' t = dueOf s t := by
        rw [dueOf_snoc sheld, iteF hne, List.append_nil]
      have h2 : NetworkSpec.occupancy s' t = NetworkSpec.occupancy s t := by
        rw [occupancy_snoc sheld, iteF hne, Nat.add_zero]
      exact ⟨old.heap, by rw [h1]; exact old.rows, by rw [h2]; exact old.count, old.first⟩

/-! ## `arrive` -/

/-- `arrive` takes one packet from the current port: the machine stands for
the model's state after `arrive`, and the note added, if any, is the
model's. -/
theorem arrive_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (packet : Packet)
    (notes : List (fictionet_network.Dropped Packet)) (room : s.taken + 1 < NetworkSpec.Limit) :
    fictionet_network.Network.arrive mem collect m packet notes ⦃ x =>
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
  simp only [mem_packet_ref, asRef_ok, bind_ok]
  step with fate_spec c m s inv r m.«at» packet as ⟨fate, hfate⟩
  step as ⟨i, hi⟩
  cases fate with
  | Drop reason =>
    simp only
    have hf : NetworkSpec.fate s (arriving s m.«at».val (bytesOf packet)) =
        .drop (reasonOf reason) := hfate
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
    obtain ⟨hf, link, hlink, hocc⟩ := hfate
    have hf : NetworkSpec.fate s (arriving s m.«at».val (bytesOf packet)) =
        .keep ⟨arriving s m.«at».val (bytesOf packet), target.val, due.val⟩ := hf
    have htc : target.val < c.links.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hlink
      cases hlink
    have htl : target.val < m.lanes.val.length := by rw [inv.lanes_len]; exact htc
    have old := inv.lanes target.val htl
    have hroomOf : roomOf c target.val = link.holds := by simp [roomOf, hlink]
    have hsched : (m.lanes.val[target.val]).scheduled.val <
        (m.lanes.val[target.val]).rows.val.length := by
      rw [old.count, inv.lane_len target.val htl, hroomOf]; exact hocc
    step as ⟨i1, hi1⟩
    step with NetBasics.schedule_spec { m with held := i1, taken := i } target
      { packet := packet, source := m.«at», ordinal := m.taken, deadline := due } c.links.length
      htl htc old.heap hsched inv.firsts as ⟨m', l', hl1, hl2, hlen', hl4, hl5, hf', hk', hcfg',
        hat', hnow', hheld', htaken', hdel', hdrops'⟩
    rw [arrive_keep s _ _ _ hf]
    have hrow : dueRow ({ packet := packet, source := m.«at», ordinal := m.taken, deadline := due } :
        fictionet_network.Due Packet) =
        dueModel ⟨arriving s m.«at».val (bytesOf packet), target.val, due.val⟩ := by
      simp only [dueRow, dueModel, arriving, htaken]
    have hperm := hl5.map dueRow
    simp only [List.map_append, List.map_cons, List.map_nil] at hperm
    rw [hrow] at hperm
    exact ⟨inv_due inv m' _ _ target.val l' htl hl1 hl2 hlen' hl4 hperm hf' hk' hcfg' hnow'
        (by rw [hheld']; exact hi1) (by rw [htaken']; exact hi) hdel' hdrops' rfl rfl rfl rfl rfl
        rfl,
      ⟨[], by simp, rfl⟩, hcfg', hat'⟩

/-! ## `take` -/

/-- What `take` leaves, for a machine `m` that stood for `s`: the machine
stands for the model's state after `take`, which a run reaches; the packets
left with the host are the ones the model refuses; the notes gained are the
model's; the configuration and the current port are unchanged. -/
abbrev Taken (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inputs : List Packet) (notes : List (fictionet_network.Dropped Packet))
    (x : Net × List Packet × List (fictionet_network.Dropped Packet)) : Prop :=
  Inv c x.1 (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
  NetReach.Reach c (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
  x.2.1.map bytesOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.2 ∧
  (∃ ds, x.2.2 = notes ++ ds ∧
    ds.map noteOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.1.map shown) ∧
  x.1.config = m.config ∧ x.1.«at» = m.«at»

/-- The machine, the packets left and the notes the loop of `take` answers
with, field by field. -/
def built (x : NetSetup.Config × Slice Lane × NetRanked.Rk × Usize × Time × U64 × U64 × U64 ×
    fictionet_network.Counts × List Packet × List (fictionet_network.Dropped Packet)) :
    Net × List Packet × List (fictionet_network.Dropped Packet) :=
  ({ config := x.1, lanes := x.2.1, firsts := x.2.2.1, «at» := x.2.2.2.1, now := x.2.2.2.2.1,
     held := x.2.2.2.2.2.1, taken := x.2.2.2.2.2.2.1, delivered := x.2.2.2.2.2.2.2.1,
     drops := x.2.2.2.2.2.2.2.2.1 },
    x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2)

theorem take_loop_unfold (m : Net) (inputs : List Packet)
    (notes : List (fictionet_network.Dropped Packet)) :
    fictionet_network.Network.take_loop mem listSource collect m inputs notes =
      Std.bind (fictionet_network.Network.take_loop.body mem listSource collect m inputs notes)
        (fun r => match r with
          | cont x => fictionet_network.Network.take_loop mem listSource collect x.1 x.2.1 x.2.2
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
    ∀ (inputs : List Packet) (m : Net) (s : NetworkSpec.State), Inv c m s →
      NetReach.Reach c s → ∀ (notes : List (fictionet_network.Dropped Packet)), m.«at».val < c.links.length →
      fictionet_network.Network.take_loop mem listSource collect m inputs notes ⦃ x =>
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
theorem take_spec (c : NetworkSpec.Config) (m : Net)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s)
    (inputs : List Packet) (notes : List (fictionet_network.Dropped Packet))
    (attached : m.«at».val < c.links.length) :
    fictionet_network.Network.take mem listSource collect m inputs notes ⦃ x =>
      Inv c x.1 (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
      NetReach.Reach c (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1 ∧
      x.2.1.map bytesOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.2 ∧
      (∃ ds, x.2.2 = notes ++ ds ∧
        ds.map noteOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.1.map shown) ∧
      x.1.config = m.config ∧ x.1.«at» = m.«at» ⦄ := by
  unfold fictionet_network.Network.take
  apply WP.spec_bind (take_loop_spec c inputs m s inv r notes attached)
  intro x hx
  obtain ⟨c0, v, r0, i, t, i2, i3, i4, c1, inputs1, notes1⟩ := x
  exact (spec_ok _).2 hx

#print axioms arrive_spec
#print axioms take_loop_spec
#print axioms take_spec

end NetTake
