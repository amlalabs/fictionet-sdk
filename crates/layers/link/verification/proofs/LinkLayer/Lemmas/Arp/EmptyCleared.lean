import LinkLayer.Effect.Emptied
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Merge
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

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] instDecidableEqKept_linkLayer

namespace EmptyCleared

variable {a b : lm.State}

/-- One row written that is no empty row, or a cleared one. -/
theorem written {rows out : lm.Neighbours} {i : Nat} {row : Neighbour}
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

private theorem remember_same {i : Usize} (ran : Link.remember_neighbour lm.mem a i = ok b) :
    b.neighbours = a.neighbours := by
  cases (remember_neighbour_effect lm.mem a b i).mp ran
  rfl

theorem learn {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool} (h : EmptyCleared a.neighbours)
    (ran : Link.merge lm.mem a address mac now insert announced = ok (merged, b)) : EmptyCleared b.neighbours := by
  cases (merge_effect lm.mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact h
  | full _ _ _ _ _ forget _ _ => exact h.forgotten (.of_run forget)
  | @merged _ i _ _ _ _ n put _ _ _ _ held _ _ _ asMut write remember =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, wrote⟩ := nb_index_mut_bounds a.neighbours i n put write
    refine h.written (rows := a.neighbours) (by rw [remember_same remember]; exact wrote _) fun empty => ?_
    rw [held_eq_spec, here, ok.injEq, decide_eq_true_eq] at held
    exact absurd (held.1.symm.trans empty) (by decide)
  | @added count i at1 used1 before rows back n put s₁ _ _ _ _ _ _ forget _ _ _ _ asMut write remember =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := nb_index_mut_bounds s₁.neighbours at1 n put write
    exact (h.forgotten (.of_run forget)).written (rows := s₁.neighbours) (by rw [remember_same remember]; exact wrote _)
      fun empty => by cases empty

theorem failDueArp {now : U64} (h : EmptyCleared a.neighbours) (ran : Link.fail_due_arp lm.mem a now = ok b) :
    EmptyCleared b.neighbours :=
  fail_due_arp_preserves (P := fun s => EmptyCleared s.neighbours)
    (fun old queue => by rw [(queue_up_keeps_parts lm.mem queue).neighbours]; exact old)
    (fun {a at_ n put _ _} old _ _ write =>
      old.written (rows := a.neighbours) ((nb_index_mut_bounds a.neighbours at_ n put write).2.2 _)
        fun _ => by simp [failedRow, emptiedRow])
    h ran

theorem resolve4 {now : U64} {address : U32} (h : EmptyCleared a.neighbours)
    (ran : Link.resolve4 lm.mem a now address = ok b) : EmptyCleared b.neighbours := by
  have hdue : ∀ {s1}, Resolve4Due lm.mem a now s1 → EmptyCleared s1.neighbours := fun due => by
    cases due with
    | skip => exact h
    | fail _ r => exact h.failDueArp r
  cases (resolve4_effect lm.mem a now address b).mp ran with
  | group _ => exact h
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have h1 := hdue due
    rw [(ask_at_keeps_parts lm.mem ask).neighbours]
    exact h1
  | @taken s1 _ count at_ p _ _ _ len place spot tail due =>
    have h1 := hdue due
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
      refine h1.written (rows := s1.neighbours) (by rw [(ask_at_keeps_parts lm.mem ask).neighbours]; exact wrote _) fun empty => ?_
      exact (isPending_ne_empty (lookupRow_pending _ _ _ _) empty).elim

theorem arp {now : U64} {p : Slice U8} (h : EmptyCleared a.neighbours) (ran : Link.arp lm.mem a now p = ok b) :
    EmptyCleared b.neighbours := by
  cases (arp_effect lm.mem a now p b).mp ran with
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
      rw [(owe_keeps_parts lm.mem owe).neighbours]
      exact second

theorem requestHeader {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : EmptyCleared a.neighbours) (ran : Link.request_header lm.mem a = ok (o, b)) : EmptyCleared b.neighbours := by
  cases (request_header_effect lm.mem a o b).mp ran with
  | early _ => exact h
  | scanned _ failed scan =>
    have kept := h.failDueArp failed
    rw [scan.frame]
    exact kept

theorem writeRequest {out out' : Slice U8} (h : EmptyCleared a.neighbours)
    (ran : Link.write_request lm.mem a out = ok (b, out')) : EmptyCleared b.neighbours := by
  obtain ⟨at_, count, wanted, len, same, other⟩ := write_request_effect lm.mem ran
  rw [neighbours_len_eq, ok.injEq] at len
  subst len
  by_cases last : at_ = a.neighbours.to_slice.len
  · rw [same last]; exact h
  · obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, _, wrote⟩ := nb_index_mut_bounds a.neighbours at_ n put index
    exact h.written (rows := a.neighbours) (by rw [rows]; exact wrote _) fun empty => by cases empty

theorem destination {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (h : EmptyCleared a.neighbours) (ran : Link.destination_for_send lm.mem a hop = ok (o, b)) : EmptyCleared b.neighbours := by
  cases (destination_for_send_effect lm.mem _ _ _).mp ran with
  | kept => exact h
  | remembered _ _ remember =>
    rw [remember_same remember]
    exact h

end EmptyCleared

end LinkLayerArp
