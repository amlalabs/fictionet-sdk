import LinkLayer.Effect.Emptied
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Learn
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.Arp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Inv.EmptyCleared

/-! # Each step of the ARP table keeps its empty rows cleared

`emptied` leaves a row that names no request and no time, and no step writes
another empty row (`EmptyCleared`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] instDecidableEqKept_linkLayer

namespace EmptyCleared

variable {a b : ArrayLink}

/-- One row written that is no empty row, or a cleared one. -/
theorem written {rows out : Std.Array Neighbour 8#usize} {i : Nat} {row : Neighbour}
    (h : EmptyCleared rows) (wrote : out.val = rows.val.set i row)
    (good : row.kept = .Empty → row.asked = .Never ∧ row.until = 0#u64) : EmptyCleared out := by
  intro n member
  rw [wrote] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact h n old
  · exact good

/-- A place that forgets a failure stays as cleared as it was. -/
theorem forgotten {address : U32} (h : EmptyCleared a.neighbours) (forgotten : FailureForgotten a address b) :
    EmptyCleared b.neighbours := by
  intro m member
  rw [forgotten.rows] at member
  obtain ⟨n, there, rfl⟩ := List.mem_map.mp member
  exact h n there

private theorem remember_same {i : Usize} (ran : Link.remember_neighbour Mem a i = ok b) :
    b.neighbours = a.neighbours := by
  cases (remember_neighbour_effect Mem a b i).mp ran
  rfl

theorem learn {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool} (h : EmptyCleared a.neighbours)
    (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : EmptyCleared b.neighbours := by
  cases (learn_effect Mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ => exact h
  | full _ _ _ _ _ forget _ _ => exact h.forgotten (.of_run forget)
  | @locked count i rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours i n put write
    exact h.written (wrote n) (h n (List.mem_of_getElem? here))
  | @merged count i rows back n put _ _ _ _ held asMut write _ remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours i n put write
    refine h.written (rows := a.neighbours) (by rw [remember_same remember]; exact wrote _) fun empty => ?_
    rw [held_eq_spec, here, ok.injEq, decide_eq_true_eq] at held
    exact absurd (held.1.symm.trans empty) (by decide)
  | @added count i at1 used1 before rows back n put s₁ _ _ _ _ _ _ forget _ _ _ _ asMut write remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s₁.neighbours at1 n put write
    exact (h.forgotten (.of_run forget)).written (rows := s₁.neighbours) (by rw [remember_same remember]; exact wrote _)
      fun empty => by cases empty

theorem resolve4 {now : U64} {address : U32} (h : EmptyCleared a.neighbours)
    (ran : Link.resolve4 Mem a now address = ok b) : EmptyCleared b.neighbours := by
  cases (resolve4_effect Mem a now address b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact h
  | full _ _ _ _ _ _ _ _ _ ask =>
    rw [(ask_at_keeps_parts Mem ask).neighbours]
    exact h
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
      refine h.written (rows := a.neighbours) (by rw [(ask_at_keeps_parts Mem ask).neighbours]; exact wrote _) fun empty => ?_
      exact (isPending_ne_empty (lookupRow_pending _ _ _ _) empty).elim

theorem arp {now : U64} {p : Slice U8} (h : EmptyCleared a.neighbours) (ran : Link.arp Mem a now p = ok b) :
    EmptyCleared b.neighbours := by
  cases (arp_effect Mem a now p b).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => exact h
  | elsewhere _ _ _ _ _ _ merge _ => exact h.learn merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have second : EmptyCleared s2.neighbours := by
      cases add with
      | merged => exact h.learn merge
      | added more => exact (h.learn merge).learn more
    cases answer with
    | other _ _ => exact second
    | request _ owe =>
      rw [(owe_keeps_parts Mem owe).neighbours]
      exact second

/-- The step that empties rows. -/
theorem failDueArp {now : U64} (h : EmptyCleared a.neighbours) (ran : Link.fail_due_arp Mem a now = ok b) :
    EmptyCleared b.neighbours :=
  fail_due_arp_preserves (P := fun s => EmptyCleared s.neighbours)
    (fun old queue => by rw [(queue_up_keeps_parts Mem queue).neighbours]; exact old)
    (fun {a at_ n put hold late} old here _ write => by
      obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write
      exact old.written (rows := a.neighbours) (wrote _) fun _ => ⟨rfl, rfl⟩) h ran

theorem requestHeader {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : EmptyCleared a.neighbours) (ran : Link.request_header Mem a = ok (o, b)) : EmptyCleared b.neighbours := by
  cases (request_header_effect Mem a o b).mp ran with
  | early _ => exact h
  | scanned _ failed scan =>
    have kept := h.failDueArp failed
    rw [scan.frame]
    exact kept

theorem writeRequest {out out' : Slice U8} (h : EmptyCleared a.neighbours)
    (ran : Link.write_request Mem a out = ok (b, out')) : EmptyCleared b.neighbours := by
  obtain ⟨at_, count, wanted, len, same, other⟩ := write_request_effect Mem ran
  rw [neighbours_len_eq, ok.injEq] at len
  subst len
  by_cases last : at_ = 8#usize
  · rw [same last]; exact h
  · obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
    exact h.written (rows := a.neighbours) (by rw [rows]; exact wrote _) fun empty => by cases empty

theorem destination {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (h : EmptyCleared a.neighbours) (ran : Link.destination_for_send Mem a hop = ok (o, b)) : EmptyCleared b.neighbours := by
  cases (destination_for_send_effect Mem _ _ _).mp ran with
  | kept => exact h
  | remembered _ _ remember =>
    rw [remember_same remember]
    exact h

end EmptyCleared

end LinkLayerArp
