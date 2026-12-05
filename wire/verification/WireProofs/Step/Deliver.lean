module

public import WireProofs.Lemmas.Basics

@[expose] public section

/-! # The pull

`Network::deliver` and the network's `Source::next` refine the spec's `next`:
on a machine that stands for a reachable model state, a pull at a port hands
over the bytes of the row the spec chooses and leaves a machine that stands
for the spec's next state.

The spec chooses the least ready row at the port, by due time and then by
the order taken. The link's heap keeps the port's rows with the least of
them all at its root. If the root is not due, no row at the port is ready;
if it is due, it is the least ready row. Ordinals of held rows are distinct,
so the row popped is the row chosen.

The first part is about the spec alone.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel
open fictionet_codec.machine

namespace NetDeliver

/-! ## The spec's choice (spec only) -/

section Spec

open NetworkSpec

theorem lex_trans (x y z p q r : Nat) (h1 : x < y ∨ x = y ∧ p < q) (h2 : y < z ∨ y = z ∧ q < r) :
    x < z ∨ x = z ∧ p < r := by omega

theorem lex_ntrans (x y z p q r : Nat) (h1 : ¬(x < y ∨ x = y ∧ p < q))
    (h2 : ¬(y < z ∨ y = z ∧ q < r)) : ¬(x < z ∨ x = z ∧ p < r) := by omega

theorem lex_tie (x y p q : Nat) (h1 : ¬(x < y ∨ x = y ∧ p < q)) (h2 : ¬(y < x ∨ y = x ∧ q < p)) :
    p = q := by omega

theorem earlier_trans {a b c : Held} (h1 : earlier a b = true) (h2 : earlier b c = true) :
    earlier a c = true := by
  simp only [earlier, decide_eq_true_eq] at h1 h2 ⊢
  exact lex_trans _ _ _ _ _ _ h1 h2

theorem earlier_ntrans {a b c : Held} (h1 : earlier a b = false) (h2 : earlier b c = false) :
    earlier a c = false := by
  simp only [earlier, decide_eq_false_iff_not] at h1 h2 ⊢
  exact lex_ntrans _ _ _ _ _ _ h1 h2

theorem earlier_irrefl (a : Held) : earlier a a = false := by
  simp [earlier]

/-- Two rows, neither earlier than the other, are due at the same time and
were taken at the same place in the order. -/
theorem earlier_tie {a b : Held} (h1 : earlier a b = false) (h2 : earlier b a = false) :
    a.packet.ordinal = b.packet.ordinal := by
  simp only [earlier, decide_eq_false_iff_not] at h1 h2
  exact lex_tie _ _ _ _ h1 h2

/-- The fold `chosen` runs. -/
def pick (best : Option Held) (h : Held) : Option Held :=
  match best with
  | none => some h
  | some old => if earlier h old then some h else best

/-- The fold answers nothing only from nothing, and otherwise a row no row
it saw is earlier than. -/
theorem pick_least : ∀ (l : List Held) (init : Option Held),
    (l.foldl pick init = none ∧ init = none ∧ l = []) ∨
    ∃ r, l.foldl pick init = some r ∧ (init = some r ∨ r ∈ l) ∧
      (∀ o, init = some o → earlier o r = false) ∧ ∀ g ∈ l, earlier g r = false := by
  intro l
  induction l with
  | nil =>
    intro init
    cases init with
    | none => exact .inl ⟨rfl, rfl, rfl⟩
    | some o =>
      refine .inr ⟨o, rfl, .inl rfl, ?_, by simp⟩
      intro o' e; cases e; exact earlier_irrefl o
  | cons h t ih =>
    intro init
    rw [List.foldl_cons]
    cases init with
    | none =>
      rcases ih (some h) with ⟨_, e, _⟩ | ⟨r, e, m, lo, lt⟩
      · cases e
      · refine .inr ⟨r, e, .inr ?_, by simp, ?_⟩
        · rcases m with m | m
          · cases m; simp
          · simp [m]
        · intro g mg
          rcases List.mem_cons.1 mg with q | q
          · subst q; exact lo g rfl
          · exact lt g q
    | some old =>
      by_cases c : earlier h old = true
      · have e0 : pick (some old) h = some h := by simp [pick, c]
        rw [e0]
        rcases ih (some h) with ⟨_, e, _⟩ | ⟨r, e, m, lo, lt⟩
        · cases e
        · have hhr := lo h rfl
          refine .inr ⟨r, e, .inr ?_, ?_, ?_⟩
          · rcases m with m | m
            · cases m; simp
            · simp [m]
          · intro o eo; cases eo
            cases q : earlier old r with
            | false => rfl
            | true => rw [earlier_trans c q] at hhr; cases hhr
          · intro g mg
            rcases List.mem_cons.1 mg with q | q
            · subst q; exact hhr
            · exact lt g q
      · have c' : earlier h old = false := by simpa using c
        have e0 : pick (some old) h = some old := by simp [pick, c']
        rw [e0]
        rcases ih (some old) with ⟨_, e, _⟩ | ⟨r, e, m, lo, lt⟩
        · cases e
        · have hor := lo old rfl
          refine .inr ⟨r, e, ?_, ?_, ?_⟩
          · rcases m with m | m
            · exact .inl m
            · exact .inr (by simp [m])
          · intro o eo; cases eo; exact hor
          · intro g mg
            rcases List.mem_cons.1 mg with q | q
            · subst q; exact earlier_ntrans c' hor
            · exact lt g q

theorem chosen_eq (s : State) (port : Port) :
    chosen s port = (s.held.filter (ready s port)).foldl pick none := rfl

/-- A ready row is for the port and due by now. -/
theorem ready_iff (s : State) (port : Port) (h : Held) :
    ready s port h = true ↔ h.target = port ∧ h.due ≤ s.now := by
  simp [ready]

/-- With no ready row at the port, nothing is chosen. -/
theorem chosen_none {s : State} {port : Port} (no : ∀ h ∈ s.held, ready s port h = false) :
    chosen s port = none := by
  have : s.held.filter (ready s port) = [] := by
    rw [List.filter_eq_nil_iff]
    intro h m; simp [no h m]
  rw [chosen_eq, this]; rfl

/-- Two held rows with one ordinal are one row. -/
theorem same_row {l : List Held} (d : (l.map (fun h => h.packet.ordinal)).Nodup) {a b : Held}
    (ma : a ∈ l) (mb : b ∈ l) (e : a.packet.ordinal = b.packet.ordinal) : a = b :=
  List.inj_on_of_nodup_map d ma mb e

/-- A ready row no ready row is earlier than is the row chosen. -/
theorem chosen_least {s : State} {port : Port} {h : Held}
    (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) (m : h ∈ s.held) (rd : ready s port h = true)
    (least : ∀ g ∈ s.held, ready s port g = true → earlier g h = false) :
    chosen s port = some h := by
  have mh : h ∈ s.held.filter (ready s port) := List.mem_filter.2 ⟨m, rd⟩
  rw [chosen_eq]
  rcases pick_least (s.held.filter (ready s port)) none with ⟨_, _, e⟩ | ⟨r, e, mr, _, lt⟩
  · rw [e] at mh; simp at mh
  · rcases mr with mr | mr
    · cases mr
    · obtain ⟨mr', rr⟩ := List.mem_filter.1 mr
      have tie := earlier_tie (lt h mh) (least r mr' rr)
      rw [e, same_row d m mr' tie]

/-- The model after `h` is pulled. -/
def pulled (s : State) (h : Held) : State :=
  { s with
    held := s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)
    delivered := s.delivered + 1 }

theorem next_some {s : State} {port : Port} {h : Held} (hp : port < s.config.links.length)
    (hc : chosen s port = some h) : next s port = (pulled s h, some ⟨port, h.packet⟩) := by
  simp [next, hp, hc, pulled]

theorem next_none {s : State} {port : Port}
    (hc : port < s.config.links.length → chosen s port = none) : next s port = (s, none) := by
  unfold next
  split
  · rename_i hp; rw [hc hp]
  · rfl

/-- Taking a row out of rows with distinct ordinals leaves the others. -/
theorem without_perm (l : List Held) (h : Held) (m : h ∈ l)
    (d : (l.map (fun h => h.packet.ordinal)).Nodup) :
    l.Perm (h :: l.filter (fun x => x.packet.ordinal != h.packet.ordinal)) := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at d
    by_cases e : x.packet.ordinal = h.packet.ordinal
    · have xh : x = h := by
        rcases List.mem_cons.1 m with q | q
        · exact q.symm
        · exact absurd (List.mem_map.2 ⟨h, q, by simp [e]⟩) d.1
      subst xh
      have keep : l.filter (fun y => y.packet.ordinal != x.packet.ordinal) = l := by
        rw [List.filter_eq_self]
        intro y my
        have : y.packet.ordinal ≠ x.packet.ordinal := by
          intro q
          exact d.1 (List.mem_map.2 ⟨y, my, by simp [q]⟩)
        simp [this]
      simp [keep]
    · have m' : h ∈ l := by
        rcases List.mem_cons.1 m with q | q
        · subst q; exact absurd rfl e
        · exact q
      have : (x :: l).filter (fun y => y.packet.ordinal != h.packet.ordinal) =
          x :: l.filter (fun y => y.packet.ordinal != h.packet.ordinal) := by
        simp [e]
      rw [this]
      exact ((ih m' d.2).cons x).trans (List.Perm.swap h x _)

/-- Rows that do not have the ordinal all stay. -/
theorem without_keep (l : List Held) (h : Held)
    (no : ∀ x ∈ l, x.packet.ordinal ≠ h.packet.ordinal) :
    l.filter (fun x => x.packet.ordinal != h.packet.ordinal) = l := by
  rw [List.filter_eq_self]
  intro x mx
  simp [no x mx]

/-- A part of the held rows after `h` is pulled: the part, without `h`. -/
theorem part_pulled (s : State) (h : Held) (p : Held → Bool) :
    (pulled s h).held.filter p =
      (s.held.filter p).filter (fun x => x.packet.ordinal != h.packet.ordinal) := by
  simp only [pulled, List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm _ _

theorem part_distinct {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup)
    (p : Held → Bool) : ((s.held.filter p).map (fun h => h.packet.ordinal)).Nodup :=
  d.sublist (List.Sublist.map _ List.filter_sublist)

/-- A part `h` is in loses `h`. -/
theorem part_with {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (p : Held → Bool) (m : h ∈ s.held.filter p) :
    (s.held.filter p).Perm (h :: (pulled s h).held.filter p) := by
  rw [part_pulled]
  exact without_perm _ h m (part_distinct d p)

/-- A part `h` is not in stays. -/
theorem part_without {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) (p : Held → Bool) (no : p h = false) :
    (pulled s h).held.filter p = s.held.filter p := by
  rw [part_pulled]
  apply without_keep
  intro x mx e
  obtain ⟨mx', px⟩ := List.mem_filter.1 mx
  rw [same_row d mx' mh e, no] at px
  cases px

theorem dueOf_with {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held} {t : Nat}
    (m : h ∈ dueOf s t) :
    ((dueOf s t).map dueModel).Perm (dueModel h :: (dueOf (pulled s h) t).map dueModel) :=
  (part_with d _ m).map dueModel

theorem dueOf_without {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    {t : Nat} (mh : h ∈ s.held) (ne : h.target ≠ t) : dueOf (pulled s h) t = dueOf s t :=
  part_without d mh _ (by simp [ne])

theorem occupancy_with {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) : occupancy (pulled s h) h.target + 1 = occupancy s h.target := by
  have := (part_with d (fun x => x.target == h.target) (List.mem_filter.2 ⟨mh, by simp⟩)).length_eq
  unfold occupancy
  rw [this, List.length_cons]

theorem occupancy_without {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    {t : Nat} (mh : h ∈ s.held) (ne : h.target ≠ t) : occupancy (pulled s h) t = occupancy s t := by
  unfold occupancy
  rw [part_without d mh _ (by simp [ne])]

theorem length_pulled {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) : (pulled s h).held.length + 1 = s.held.length :=
  NetReach.filter_one s.held h mh d

end Spec

/-! ## A link's heap and the model's rows -/

theorem mem_dueOf {s : NetworkSpec.State} {t : Nat} {h : NetworkSpec.Held} :
    h ∈ dueOf s t ↔ h ∈ s.held ∧ h.target = t := by
  simp [dueOf]

/-- Each item of the link's heap is a row of the model at the port. -/
theorem lane_row {s : NetworkSpec.State} {t : Nat} {l : Lane} {first : Option U128}
    (li : LaneInv s t l first) {y : fictionet_network.Due Packet}
    (my : y ∈ contents l.rows.val l.scheduled.val) : ∃ h ∈ dueOf s t, dueModel h = dueRow y := by
  have : dueRow y ∈ (dueOf s t).map dueModel := li.rows.mem_iff.1 (List.mem_map_of_mem my)
  obtain ⟨h, mh, e⟩ := List.mem_map.1 this
  exact ⟨h, mh, e⟩

/-- Each row of the model at the port is an item of the link's heap. -/
theorem row_lane {s : NetworkSpec.State} {t : Nat} {l : Lane} {first : Option U128}
    (li : LaneInv s t l first) {h : NetworkSpec.Held} (mh : h ∈ dueOf s t) :
    ∃ y ∈ contents l.rows.val l.scheduled.val, dueRow y = dueModel h := by
  have : dueModel h ∈ (contents l.rows.val l.scheduled.val).map dueRow :=
    li.rows.mem_iff.2 (List.mem_map_of_mem mh)
  obtain ⟨y, my, e⟩ := List.mem_map.1 this
  exact ⟨y, my, e⟩

/-- When every item of the link's heap is due later than now, the spec
chooses nothing at the port. -/
theorem none_ready {s : NetworkSpec.State} {t : Nat} {l : Lane} {first : Option U128}
    (li : LaneInv s t l first)
    (late : ∀ y ∈ contents l.rows.val l.scheduled.val, ¬ y.deadline.val ≤ s.now) :
    NetworkSpec.chosen s t = none := by
  apply chosen_none
  intro h mh
  cases rd : NetworkSpec.ready s t h with
  | false => rfl
  | true =>
    obtain ⟨tg, le⟩ := (ready_iff s t h).1 rd
    obtain ⟨y, my, ey⟩ := row_lane li (mem_dueOf.2 ⟨mh, tg⟩)
    simp only [dueModel, dueRow, Prod.mk.injEq] at ey
    exact absurd (show y.deadline.val ≤ s.now by rw [ey.2.2.1]; exact le) (late y my)

/-- An item of the link's heap that is due and that no item comes before is
the row the spec chooses at the port. -/
theorem root_chosen {s : NetworkSpec.State} {t : Nat} {l : Lane} {first : Option U128}
    (li : LaneInv s t l first) (d : (s.held.map (fun h => h.packet.ordinal)).Nodup)
    {x : fictionet_network.Due Packet} (mx : x ∈ contents l.rows.val l.scheduled.val)
    (least : ∀ y ∈ contents l.rows.val l.scheduled.val, dueLt y x = false)
    (due : x.deadline.val ≤ s.now) :
    ∃ h, NetworkSpec.chosen s t = some h ∧ h ∈ dueOf s t ∧ dueModel h = dueRow x := by
  obtain ⟨h, mh, e⟩ := lane_row li mx
  obtain ⟨mh', tg⟩ := mem_dueOf.1 mh
  have e' := e
  simp only [dueModel, dueRow, Prod.mk.injEq] at e'
  obtain ⟨e1, _, e3, _⟩ := e'
  refine ⟨h, chosen_least d mh' ((ready_iff s t h).2 ⟨tg, by rw [e3]; exact due⟩) ?_, mh, e⟩
  intro g mg rg
  obtain ⟨tgg, _⟩ := (ready_iff s t g).1 rg
  obtain ⟨y, my, ey⟩ := row_lane li (mem_dueOf.2 ⟨mg, tgg⟩)
  have ly := least y my
  simp only [dueModel, dueRow, Prod.mk.injEq] at ey
  obtain ⟨y1, _, y3, _⟩ := ey
  simp only [dueLt, decide_eq_false_iff_not] at ly
  simp only [NetworkSpec.earlier, decide_eq_false_iff_not]
  rw [e1, e3, ← y1, ← y3]
  exact ly

/-- A link the pulled row is not for stands as before. -/
theorem lane_off {s : NetworkSpec.State} {h : NetworkSpec.Held} {t : Nat} {l : Lane}
    {first : Option U128} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) (mh : h ∈ s.held)
    (ne : h.target ≠ t) (li : LaneInv s t l first) : LaneInv (pulled s h) t l first :=
  ⟨li.heap, by rw [dueOf_without d mh ne]; exact li.rows,
    by rw [occupancy_without d mh ne]; exact li.count, li.first⟩

/-- Setting a row of a slice to what it holds changes nothing. -/
theorem set_same {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    v.set i (v.val[i.val]) = v := by
  simp only [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]

/-! ## The pull -/

/-- The machine is handed back unchanged and the model does not move: a pull
that finds nothing ready. -/
theorem idle {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State} (inv : Inv c m s)
    {port : Nat} (hc : port < s.config.links.length → NetworkSpec.chosen s port = none) :
    Inv c m (NetworkSpec.next s port).1 ∧
      (none : Option (fictionet_network.Delivery Packet)).map deliveryOf =
        (NetworkSpec.next s port).2.map NetworkSpec.Delivery.erase ∧
      m.config = m.config ∧ m.«at» = m.«at» := by
  rw [next_none hc]
  exact ⟨inv, rfl, rfl, rfl⟩

theorem deliver_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (port : Usize) :
    fictionet_network.Network.deliver mem m port ⦃ x =>
      Inv c x.2 (NetworkSpec.next s port.val).1 ∧
      x.1.map deliveryOf = (NetworkSpec.next s port.val).2.map NetworkSpec.Delivery.erase ∧
      x.2.config = m.config ∧ x.2.«at» = m.«at» ⦄ := by
  have g := NetReach.good r
  have d := NetReach.distinct r
  have hcfg := g.config
  have hll := inv.lanes_len
  unfold fictionet_network.Network.deliver
  step with ports_spec m.config c inv.config as ⟨ports, hports⟩
  split
  · rename_i hge
    rw [spec_ok]
    exact idle inv (fun hp => absurd hp (by rw [hcfg]; scalar_tac))
  · rename_i hlt
    have hpc : port.val < c.links.length := by scalar_tac
    have hp : port.val < m.lanes.val.length := by omega
    step as ⟨now, hnow⟩
    have hnowv : now.val = s.now := by
      rw [hnow, ← inv.now, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := m.now.hBounds
      simp_all
      omega
    simp only [mem_lanes_mut, asMut_ok, bind_ok, uncurry_apply_pair]
    rw [index_mut_eq m.lanes port hp]
    simp only [bind_ok, uncurry_apply_pair]
    have li := inv.lanes port.val hp
    have hsame := set_same m.lanes port hp
    have hle := li.heap.le
    split
    · rename_i hz
      rw [spec_ok, hsame]
      refine idle inv (fun _ => none_ready li ?_)
      intro y my
      rw [show (m.lanes.val[port.val]).scheduled.val = 0 by scalar_tac] at my
      simp [contents] at my
    · rename_i hnz
      have hpos : 0 < (m.lanes.val[port.val]).scheduled.val := by
        have : (m.lanes.val[port.val]).scheduled.val ≠ 0 := fun h => hnz (by scalar_tac)
        omega
      simp only [mem_rows_mut, asMut_ok, bind_ok, uncurry_apply_pair]
      step with NetBasics.first_due_spec (m.lanes.val[port.val]).rows (by omega) as ⟨o, ho⟩
      obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.mp (li.heap.full 0 hpos)
      rw [hfirst] at ho
      subst ho
      simp only [Option.map_some]
      have root := heap_root NetBasics.due_order li.heap
      have hlane : ({ m.lanes.val[port.val] with rows := (m.lanes.val[port.val]).rows } : Lane) =
          m.lanes.val[port.val] := rfl
      split
      · rename_i hlate
        rw [spec_ok, hlane, hsame]
        refine idle inv (fun _ => none_ready li ?_)
        intro y my
        obtain ⟨i, hi, hg⟩ := (mem_contents _ _ y).1 my
        have := root i hi y first hg hfirst
        simp only [dueLt, decide_eq_false_iff_not] at this
        have : now.val < first.deadline.val := by scalar_tac
        omega
      · rename_i hdue
        have hdue' : first.deadline.val ≤ s.now := by scalar_tac
        step with pop_spec (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt
          NetBasics.due_order NetBasics.due_pure _ (m.lanes.val[port.val]).scheduled li.heap
          as ⟨o1, rows1, hzero, hsome⟩
        obtain ⟨x, hx, heap1, perm1, least1, len1⟩ := hsome hpos
        subst hx
        simp only
        have mx : x ∈ contents (m.lanes.val[port.val]).rows.val (m.lanes.val[port.val]).scheduled.val :=
          perm1.mem_iff.2 (by simp)
        have hxdue : x.deadline.val ≤ s.now := by
          have := least1 first ((mem_contents _ _ first).2 ⟨0, hpos, hfirst⟩)
          simp only [dueLt, decide_eq_false_iff_not] at this
          omega
        obtain ⟨h, hc, mh, eh⟩ := root_chosen li d mx least1 hxdue
        obtain ⟨mh', tg⟩ := mem_dueOf.1 mh
        have enext := next_some (by rw [hcfg]; exact hpc) hc
        have hocc := occupancy_with d mh'
        rw [tg] at hocc
        have hlen := length_pulled d mh'
        have hcount := li.count
        have hmheld := inv.held
        have hdel := inv.delivered
        have htaken := NetReach.taken_lt r
        have hacc : s.taken = s.delivered + s.drops.total + s.held.length := g.counted
        have hlimit : NetworkSpec.Limit = 2 ^ 64 := rfl
        refine WP.spec_bind (Pₘ := fun first1 =>
          first1 = (get rows1.val 0).map (fun d => d.deadline)) ?_ ?_
        · split
          · rename_i h1
            rw [spec_ok, heap1.vacant 0 (by scalar_tac)]; rfl
          · rename_i h1
            have hs1 : 0 < rows1.val.length := by
              have := heap1.le
              have : (m.lanes.val[port.val]).scheduled.val ≠ 1 := fun e => h1 (by scalar_tac)
              omega
            exact NetBasics.first_due_spec rows1 hs1
        · intro first1 hf1
          step as ⟨i2, hi2⟩
          refine WP.spec_bind (Pₘ := fun r' => RInv u128Lt r' c.links.length ∧
            ∀ j, keyOf r' j = if j = port.val then first1 else keyOf m.firsts j) ?_ ?_
          · simp only [mem_order_ref, mem_order_mut, mem_places_ref, mem_places_mut,
              mem_times_ref, mem_times_mut]
            cases first1 with
            | none => exact clear_spec m.firsts _ inv.firsts port hpc
            | some due => exact set_spec m.firsts _ inv.firsts port due hpc
          · intro r' ⟨hr, hk⟩
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            rw [enext]
            dsimp only
            have e' := eh
            simp only [dueModel, dueRow, Prod.mk.injEq] at e'
            have hget : ∀ t (ht : t < m.lanes.val.length),
                (m.lanes.set port ⟨rows1, i2⟩).val[t]'(by simp [Slice.set_val_eq]; exact ht) =
                  if t = port.val then ⟨rows1, i2⟩ else m.lanes.val[t] := by
              intro t ht
              simp only [Slice.set_val_eq, List.getElem_set]
              by_cases et : t = port.val
              · subst et; simp
              · simp [et, Ne.symm et]
            refine ⟨⟨inv.config, by simp [Slice.set_val_eq]; exact hll, fun t ht => ?_, hr, inv.now,
              inv.taken, by rw [hi4, hdel]; rfl, inv.drops, by rw [hi3]; omega, fun t ht => ?_⟩, ?_⟩
            · have ht' : t < m.lanes.val.length := by simpa [Slice.set_val_eq] using ht
              rw [hget t ht']
              split
              · rename_i et; subst et; rw [len1]; exact inv.lane_len port.val hp
              · exact inv.lane_len t ht'
            · have ht' : t < m.lanes.val.length := by simpa [Slice.set_val_eq] using ht
              rw [hget t ht', hk]
              by_cases et : t = port.val
              · subst et
                rw [iteT rfl, iteT rfl]
                have p3 := dueOf_with d mh
                rw [eh] at p3
                refine ⟨?_, ?_, ?_, by rw [hf1, Option.map_map]; rfl⟩
                · rw [hi2]; exact heap1
                · rw [hi2]
                  exact ((perm1.map dueRow).symm.trans (li.rows.trans p3)).cons_inv
                · rw [hi2]; omega
              · rw [iteF et, iteF et]
                exact lane_off d mh' (by rw [tg]; exact Ne.symm et) (inv.lanes t ht')
            · show some ⟨x.source.val, x.ordinal.val, bytesOf x.packet⟩ =
                some (NetworkSpec.Delivery.erase ⟨port.val, h.packet⟩)
              simp [NetworkSpec.Delivery.erase, e'.1, e'.2.1, e'.2.2.2]

/-- The network's `Source::next` pulls at the port the machine is set to. -/
theorem next_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) :
    (fictionet_network.Network.Insts.Fictionet_codecMachineSourceDelivery mem).next m ⦃ x =>
      Inv c x.2 (NetworkSpec.next s m.«at».val).1 ∧
      x.1.map deliveryOf = (NetworkSpec.next s m.«at».val).2.map NetworkSpec.Delivery.erase ∧
      x.2.config = m.config ∧ x.2.«at» = m.«at» ⦄ :=
  deliver_spec c m s inv r m.«at»

#print axioms deliver_spec
#print axioms next_spec

end NetDeliver
