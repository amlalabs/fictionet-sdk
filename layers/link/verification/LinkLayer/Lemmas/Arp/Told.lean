import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Group
import LinkLayer.Lemmas.Arp.Table

/-! # The rows in date hold pairs the link was told

`ToldRows told s`: each row in date at the time of the link is of an address that is no group and no
broadcast, and `told` has its pair. Each step of the ARP table keeps it; the ones that take a new
pair, `Link::learn` and `Link::arp`, keep it when `told` has that pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLearn

set_option autoImplicit false

namespace LinkLayerArp

/-- What `ToldRows` says of one row. -/
def ToldRow (told : List (Nat × List U8)) (s : ArrayLink) (n : Neighbour) : Prop :=
  Live n s.now → ¬ Group s n.address ∧ (n.address.val, n.link.val) ∈ told

def ToldRows (told : List (Nat × List U8)) (s : ArrayLink) : Prop :=
  ∀ n ∈ s.neighbours.val, ToldRow told s n

variable {told : List (Nat × List U8)} {a b : ArrayLink}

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

private theorem remember_rows {i : Usize} (ran : Link.remember_neighbour Mem a i = ok b) :
    b.neighbours = a.neighbours := by
  cases (remember_neighbour_effect Mem a b i).mp ran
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
    (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : ToldRows told b := by
  have parts := learn_clockParts ran
  cases (learn_effect Mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ => exact h
  | full _ _ _ _ _ forget _ _ => exact h.forgotten (.of_run forget)
  | @locked count i rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours i n put write
    exact h.written parts (wrote n) (h n (List.mem_of_getElem? here))
  | @merged count i rows back n put _ ordinary _ place held asMut write _ remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours i n put write
    obtain ⟨found, post⟩ := neighbour_place ready address
    obtain rfl := Library.ok_inj (post.run.symm.trans place)
    rw [nb_len_8] at inside
    obtain ⟨m, there, _, is⟩ := post.found inside
    obtain rfl := Option.some.inj (there.symm.trans here)
    refine h.written (row := { m with link := mac, «until» := learnUntil now a.keep_ms, updated := now }) parts
      (by rw [remember_rows remember]; exact wrote _) fun _ => ?_
    exact ⟨is ▸ not_group ordinary, is ▸ named⟩
  | @added count i at1 used1 before rows back n put s₁ _ ordinary _ _ _ _ forget _ _ _ _ asMut write remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s₁.neighbours at1 n put write
    have forgotten := FailureForgotten.of_run forget
    have lists : broadcastParts s₁ = broadcastParts a := by rw [forgotten.rest]; rfl
    have base : clockParts b = clockParts s₁ := parts.trans (by rw [forgotten.rest]; rfl)
    exact (h.forgotten forgotten).written (row := learnedRow n address mac (learnUntil now a.keep_ms) now before.1 before.2)
      base (by rw [remember_rows remember]; exact wrote _) fun _ => ⟨mt (group_same lists _).mp (not_group ordinary), named⟩

theorem ToldRows.resolve4 {now : U64} {address : U32} (h : ToldRows told a)
    (ran : Link.resolve4 Mem a now address = ok b) : ToldRows told b := by
  have parts := resolve4_clockParts ran
  cases (resolve4_effect Mem a now address b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact h
  | full _ _ _ _ _ _ _ _ _ ask => exact h.same parts (ask_at_step_kept ask).unchanged.1
  | @taken count at_ p _ _ _ _ len place spot tail =>
    cases tail with
    | noCredit _ _ _ _ => exact h
    | @write rows rowsMut before n back put used1 due s1 _ asRef read _ _ forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      rw [mem_nb_ref, ok.injEq] at asRef
      subst asRef
      obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours p n put write
      obtain rfl := Option.some.inj ((LinkLayerResCap.slice_index_ok_bounds a.neighbours p before read).2.symm.trans here)
      exact h.written (row := lookupRow at_ count (pendingAt at_ count before) address before) parts
        (by rw [(ask_at_step_kept ask).unchanged.1]; exact wrote _) fun live => absurd live.1
          (isPending_ne_resolved (lookupRow_pending _ _ _ _))

theorem ToldRows.failDueArp {now : U64} (h : ToldRows told a) (ran : Link.fail_due_arp Mem a now = ok b) :
    ToldRows told b :=
  fail_due_arp_preserves (P := ToldRows told)
    (fun old queue =>
      have keep := queue_up_keeps_parts Mem queue
      old.step (by rw [keep.now]) (by simp only [broadcastParts, keep.ipv4_broadcasts, keep.broadcasts_len])
        fun n member => .inl (by rwa [keep.neighbours] at member))
    (fun {a at_ n put _ _} old _ _ write =>
      old.written rfl ((LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write).2.2 _)
        fun live => by cases live.1)
    h ran

theorem ToldRows.requestHeader {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : ToldRows told a) (ran : Link.request_header Mem a = ok (o, b)) : ToldRows told b := by
  cases (request_header_effect Mem a o b).mp ran with
  | early _ => exact h
  | scanned _ failed scan =>
    exact (h.failDueArp failed).same ((congrArg clockParts scan.frame).trans rfl)
      ((congrArg (·.neighbours) scan.frame).trans rfl)

theorem ToldRows.writeRequest {out out_ : Slice U8} (h : ToldRows told a)
    (ran : Link.write_request Mem a out = ok (b, out_)) : ToldRows told b := by
  have parts := write_request_clockParts ran
  obtain ⟨at_, count, _, _, same, other⟩ := write_request_effect Mem ran
  by_cases last : at_ = count
  · rw [same last]; exact h
  · obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
    exact h.written parts (by rw [rows]; exact wrote _) fun live => by cases live.1

theorem ToldRows.destination {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (h : ToldRows told a) (ran : Link.destination_for_send Mem a hop = ok (o, b)) : ToldRows told b := by
  have parts := destination_for_send_clockParts ran
  cases (destination_for_send_effect Mem _ _ _).mp ran with
  | kept => exact h
  | remembered _ _ remember => exact h.same parts (remember_rows remember)

/-- A new list strikes the rows of its addresses, so no row in date is of a broadcast. -/
theorem ToldRows.set_ipv4_broadcasts {broadcasts : Slice U32} (h : ToldRows told a) (coherent : LinkCoherent a)
    (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) : ToldRows told b := by
  intro n member live
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  have low : i < a.neighbours.val.length := by rw [nb_len_8] at inside ⊢; exact inside
  have old := List.getElem?_eq_getElem low
  obtain ⟨struck, others⟩ := LinkLayerTop.set_ipv4_broadcasts_row ran i _ _ old (List.getElem?_eq_getElem inside)
  rw [(set_ipv4_broadcasts_settings ran).1] at live
  have used : i < a.neighbours_used.val := by
    by_contra past
    rw [others past] at live
    have empty := (coherent.tail_empty i (Nat.le_of_not_lt past)
      (by rw [slice_len_8]; exact nb_len_8 a ▸ low) _ (by rw [slice_getElem_eq_array]; exact old)).1
    cases empty.symm.trans live.1
  rcases (struck used).2 with ⟨plain, stays⟩ | ⟨_, _, gone⟩ | ⟨_, _, stays⟩
  · rw [stays] at live ⊢
    obtain ⟨ordinary, pair⟩ := h _ (List.getElem_mem low) live
    refine ⟨fun group => ?_, pair⟩
    rcases group with multicast | broadcast
    · exact ordinary (.inl multicast)
    · obtain ⟨answer, run, iff⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast4_spec Mem b b.ipv4_broadcasts.to_slice rfl (a.neighbours.val[i]).address)
      have yes : answer = true := iff.mpr (by
        rw [Array.val_to_slice]
        exact broadcast_iff.mpr broadcast)
      exact plain (LinkStationSend.broadcast_hop4_of_broadcast4 Mem b _ (by rw [run, yes]))
  · rw [gone] at live
    cases live.1
  · rw [stays] at live
    exact absurd live.2 (Nat.lt_irrefl _)

end LinkLayerArp
