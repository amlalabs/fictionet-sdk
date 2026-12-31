import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Group
import LinkLayer.Lemmas.Arp.Table

/-! # The rows in date hold pairs the link was told

`ToldRows told s`: each row in date at the time of the link is of an address that is no group and no
broadcast, and `told` has its pair. Each step of the ARP table keeps it; the ones that take a new
pair, `Link::merge` and `Link::arp`, keep it when `told` has that pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLearn

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `ToldRows` says of one row. -/
def ToldRow (told : List (Nat × List U8)) (s : lm.State) (n : Neighbour) : Prop :=
  Live n s.now → ¬ Group s n.address ∧ (n.address.val, n.link.val) ∈ told

def ToldRows (told : List (Nat × List U8)) (s : lm.State) : Prop :=
  ∀ n ∈ s.neighbours.val, ToldRow told s n

variable {told : List (Nat × List U8)} {a b : lm.State}

theorem ToldRows.more {others : List (Nat × List U8)} (h : ToldRows told a) (sub : told ⊆ others) :
    ToldRows others a := fun n member live => ⟨(h n member live).1, sub (h n member live).2⟩

private theorem group_same (lists : broadcastParts b = broadcastParts a) (address : U32) :
    Group b address ↔ Group a address := by
  obtain ⟨list, count⟩ := Prod.mk.inj lists
  rw [LinkLearn.Group, LinkLearn.Group, list, count]

/-- The clock does not go back, the broadcasts stay, and each row is an old one or a told one. -/
theorem ToldRows.step (h : ToldRows told a) (time : a.now.val ≤ b.now.val)
    (lists : broadcastParts b = broadcastParts a)
    (rows : ∀ n ∈ b.neighbours.val, n ∈ a.neighbours.val ∨ ToldRow told a n) : ToldRows told b := by
  intro n member live
  have before : Live n a.now := ⟨live.1, Nat.lt_of_le_of_lt time live.2⟩
  rw [group_same lists]
  exact (rows n member).elim (h n · before) (· before)

theorem ToldRows.same (h : ToldRows told a) (parts : clockParts b = clockParts a)
    (rows : b.neighbours = a.neighbours) : ToldRows told b :=
  h.step (by rw [clock_of_clockParts parts]) (broadcasts_of_clockParts parts) fun n member => .inl (rows ▸ member)

/-- One row written. -/
theorem ToldRows.written {i : Nat} {row : Neighbour} (h : ToldRows told a) (parts : clockParts b = clockParts a)
    (wrote : b.neighbours.val = a.neighbours.val.set i row) (good : ToldRow told a row) : ToldRows told b :=
  h.step (by rw [clock_of_clockParts parts]) (broadcasts_of_clockParts parts) fun n member => by
    rw [wrote] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact .inl old
    · exact .inr good

private theorem remember_rows {i : Usize} (ran : Link.remember_neighbour lm.mem a i = ok b) :
    b.neighbours = a.neighbours := by
  cases (remember_neighbour_effect lm.mem a b i).mp ran
  rfl

/-- A place that forgets a failure keeps its pair. -/
theorem ToldRows.forgotten {address : U32} (h : ToldRows told a) (forgotten : FailureForgotten a address b) :
    ToldRows told b := by
  intro m member live
  rw [forgotten.rows] at member
  obtain ⟨n, there, rfl⟩ := List.mem_map.mp member
  rw [show b.now = a.now by rw [forgotten.rest]] at live
  rw [group_same (by rw [forgotten.rest])]
  exact h n there live

theorem ToldRows.learn {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool} (h : ToldRows told a) (ready : LinkCoherent a ∧ Distinct a)
    (named : (address.val, mac.val) ∈ told)
    (ran : Link.merge lm.mem a address mac now insert announced = ok (merged, b)) : ToldRows told b := by
  have parts := merge_clockParts ran
  cases (merge_effect lm.mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact h
  | full _ _ _ _ _ forget _ _ => exact h.forgotten (.of_run forget)
  | @merged _ i _ _ _ _ n put _ ordinary _ place held _ _ _ asMut write remember =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, here, wrote⟩ := nb_index_mut_bounds a.neighbours i n put write
    obtain ⟨found, post⟩ := neighbour_place ready address
    obtain rfl := Library.ok_inj (post.run.symm.trans place)
    obtain ⟨m, there, _, is⟩ := post.found inside
    obtain rfl := Option.some.inj (there.symm.trans here)
    refine h.written (row := { m with link := mac, «until» := mergeUntil now a.keep_ms, updated := now }) parts
      (by rw [remember_rows remember]; exact wrote _) fun _ => ?_
    exact ⟨is ▸ not_group ordinary, is ▸ named⟩
  | @added count i at1 used1 before rows back n put s₁ _ ordinary _ _ _ _ forget _ _ _ _ asMut write remember =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := nb_index_mut_bounds s₁.neighbours at1 n put write
    have forgotten := FailureForgotten.of_run forget
    have lists : broadcastParts s₁ = broadcastParts a := by rw [forgotten.rest]; rfl
    have base : clockParts b = clockParts s₁ := parts.trans (by rw [forgotten.rest]; rfl)
    exact (h.forgotten forgotten).written (row := mergedRow n address mac (mergeUntil now a.keep_ms) now before.1 before.2)
      base (by rw [remember_rows remember]; exact wrote _) fun _ => ⟨mt (group_same lists _).mp (not_group ordinary), named⟩

theorem ToldRows.failDueArp {now : U64} (h : ToldRows told a) (ran : Link.fail_due_arp lm.mem a now = ok b) :
    ToldRows told b :=
  fail_due_arp_preserves (P := ToldRows told)
    (fun old queue =>
      have keep := queue_up_keeps_parts lm.mem queue
      old.step (by rw [keep.now]) (by simp only [broadcastParts, keep.ipv4_broadcasts, keep.broadcasts_len])
        fun n member => .inl (by rwa [keep.neighbours] at member))
    (fun {a at_ n put _ _} old _ _ write =>
      old.written rfl ((nb_index_mut_bounds a.neighbours at_ n put write).2.2 _)
        fun live => by cases live.1)
    h ran

theorem ToldRows.resolve4 {now : U64} {address : U32} (h : ToldRows told a)
    (ran : Link.resolve4 lm.mem a now address = ok b) : ToldRows told b := by
  have hdue : ∀ {s1}, Resolve4Due lm.mem a now s1 → ToldRows told s1 ∧ clockParts s1 = clockParts a := fun due => by
    cases due with
    | skip => exact ⟨h, rfl⟩
    | fail _ r =>
      have hfr := fail_due_arp_frame lm.mem r
      exact ⟨h.failDueArp r, by unfold clockParts; rw [hfr]; rfl⟩
  have parts := resolve4_clockParts ran
  cases (resolve4_effect lm.mem a now address b).mp ran with
  | group _ => exact h
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact (hdue due).1
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have ⟨h1, p1⟩ := hdue due
    exact h1.same (parts.trans p1.symm) (ask_at_step_kept ask).unchanged.1
  | @taken s1 _ count at_ p _ _ _ len place spot tail due =>
    have ⟨h1, p1⟩ := hdue due
    cases tail with
    | noCredit _ _ _ _ => exact h1
    | @write rows rowsMut before n back put used1 due' s2 _ asRef read _ _ forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      rw [mem_nb_ref, ok.injEq] at asRef
      subst asRef
      obtain ⟨_, here, wrote⟩ := nb_index_mut_bounds s1.neighbours p n put write
      obtain rfl := Option.some.inj ((nb_index_bounds s1.neighbours p before read).2.symm.trans here)
      exact h1.written (row := lookupRow at_ count (pendingAt at_ count before) address before) (parts.trans p1.symm)
        (by rw [(ask_at_step_kept ask).unchanged.1]; exact wrote _) fun live => absurd live.1
          (isPending_ne_resolved (lookupRow_pending _ _ _ _))

theorem ToldRows.requestHeader {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : ToldRows told a) (ran : Link.request_header lm.mem a = ok (o, b)) : ToldRows told b := by
  cases (request_header_effect lm.mem a o b).mp ran with
  | early _ => exact h
  | scanned _ failed scan =>
    exact (h.failDueArp failed).same ((congrArg clockParts scan.frame).trans rfl)
      ((congrArg (·.neighbours) scan.frame).trans rfl)

theorem ToldRows.writeRequest {out out_ : Slice U8} (h : ToldRows told a)
    (ran : Link.write_request lm.mem a out = ok (b, out_)) : ToldRows told b := by
  have parts := write_request_clockParts ran
  obtain ⟨at_, count, _, _, same, other⟩ := write_request_effect lm.mem ran
  by_cases last : at_ = count
  · rw [same last]; exact h
  · obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := nb_index_mut_bounds a.neighbours at_ n put index
    exact h.written parts (by rw [rows]; exact wrote _) fun live => by cases live.1

theorem ToldRows.destination {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (h : ToldRows told a) (ran : Link.destination_for_send lm.mem a hop = ok (o, b)) : ToldRows told b := by
  have parts := destination_for_send_clockParts ran
  cases (destination_for_send_effect lm.mem _ _ _).mp ran with
  | kept => exact h
  | remembered _ _ remember => exact h.same parts (remember_rows remember)

/-- A new list strikes the rows of its addresses, so no row in date is of a broadcast. -/
theorem ToldRows.set_ipv4_broadcasts {broadcasts : Slice U32} (h : ToldRows told a) (coherent : LinkCoherent a)
    (ran : Link.set_ipv4_broadcasts lm.mem a broadcasts = ok b) : ToldRows told b := by
  intro n member live
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  have low : i < a.neighbours.val.length := inside.trans_eq (LinkLayerTop.set_ipv4_broadcasts_places ran)
  obtain ⟨row, old⟩ : ∃ row, a.neighbours.val[i]? = some row := ⟨_, List.getElem?_eq_getElem low⟩
  obtain ⟨struck, others⟩ := LinkLayerTop.set_ipv4_broadcasts_row ran i _ _ old (List.getElem?_eq_getElem inside)
  rw [(set_ipv4_broadcasts_settings ran).1] at live
  have used : i < a.neighbours_used.val := by
    by_contra past
    rw [others past] at live
    have empty := (coherent.tail_empty i (Nat.le_of_not_lt past)
      (by rw [table_len]; exact low) _ (by rw [slice_getElem_eq_array]; exact old)).1
    cases empty.symm.trans live.1
  rcases (struck used).2 with ⟨plain, stays⟩ | ⟨_, _, gone⟩ | ⟨_, _, stays⟩
  · rw [stays] at live ⊢
    obtain ⟨ordinary, pair⟩ := h row (List.mem_of_getElem? old) live
    refine ⟨fun group => ?_, pair⟩
    rcases group with multicast | broadcast
    · exact ordinary (.inl multicast)
    · obtain ⟨answer, run, iff⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast4_spec lm.mem b b.ipv4_broadcasts.to_slice rfl row.address)
      have yes : answer = true := iff.mpr (by
        rw [Array.val_to_slice]
        exact broadcast_iff.mpr broadcast)
      exact plain (LinkStationSend.broadcast_hop4_of_broadcast4 lm.mem b _ (by rw [run, yes]))
  · rw [gone] at live
    cases live.1
  · rw [stays] at live
    exact absurd live.2 (Nat.lt_irrefl _)

end LinkLayerArp
