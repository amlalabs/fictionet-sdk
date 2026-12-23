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
import LinkLayer.Inv.ArpSpaced

/-! # An empty row's last request is a second old

`fail_due_arp` empties a row only when its last request is a second old, and
every other emptied row names no request. So writing an empty row again never
lets a request go early (RFC 1122 section 2.3.2.1). Each step of the ARP table
keeps this, at the link's own clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

namespace EmptySpacedAt

variable {a b : ArrayLink}

theorem later {rows : Std.Array Neighbour 8#usize} {early late : U64} (h : EmptySpacedAt rows early)
    (le : early.val ≤ late.val) : EmptySpacedAt rows late :=
  fun n member empty t asked => Nat.le_trans (h n member empty t asked) le

/-- The same rows, at a clock no earlier. -/
theorem of_rows (h : EmptySpacedAt a.neighbours a.now) (rows : b.neighbours = a.neighbours) (le : a.now.val ≤ b.now.val) :
    EmptySpacedAt b.neighbours b.now := by
  rw [rows]
  exact later h le

/-- One row written that is no empty row with a younger request. -/
theorem written {rows out : Std.Array Neighbour 8#usize} {now : U64} {i : Nat} {row : Neighbour}
    (h : EmptySpacedAt rows now) (wrote : out.val = rows.val.set i row)
    (good : row.kept = .Empty → ∀ t : U64, row.asked = .At t → t.val + 1000 ≤ now.val) :
    EmptySpacedAt out now := by
  intro n member
  rw [wrote] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact h n old
  · exact good

/-- A row of the table, written back with its state and its last request kept. -/
theorem kept {rows out : Std.Array Neighbour 8#usize} {now : U64} {i : Nat} {old row : Neighbour}
    (h : EmptySpacedAt rows now) (here : rows.val[i]? = some old) (wrote : out.val = rows.val.set i row)
    (state : row.kept = old.kept) (asked : row.asked = old.asked) : EmptySpacedAt out now :=
  written h wrote fun empty t at_ =>
    h old (List.mem_of_getElem? here) (state ▸ empty) t (asked ▸ at_)

private theorem remember_same {i : Usize} (ran : Link.remember_neighbour Mem a i = ok b) :
    b.neighbours = a.neighbours ∧ b.now = a.now := by
  cases (remember_neighbour_effect Mem a b i).mp ran
  exact ⟨rfl, rfl⟩

theorem learn {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool} (h : EmptySpacedAt a.neighbours a.now)
    (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : EmptySpacedAt b.neighbours b.now := by
  cases (learn_effect Mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ | full _ _ _ _ _ _ _ => exact h
  | @locked count i rows back n put _ _ _ _ asMut write _ =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours i n put write
    exact kept h here (wrote n) rfl rfl
  | @merged count i rows back n put _ _ _ _ _ asMut write _ remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours i n put write
    obtain ⟨rows, clock⟩ := remember_same remember
    exact kept (row := { n with link := mac, «until» := learnUntil now a.keep_ms, updated := now })
      (by rw [clock]; exact h) here (by rw [rows]; exact wrote _) rfl rfl
  | @added count i at1 used1 before rows rows' back _ _ len place _ _ _ taken _ _ asMut write remember =>
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, wrote⟩ := LinkLayerResCap.slice_update_ok_bounds a.neighbours at1 _ rows' write
    obtain ⟨rows, clock⟩ := remember_same remember
    exact written (rows := a.neighbours) (by rw [clock]; exact h) (by rw [rows]; exact wrote) fun empty => by cases empty

theorem resolve4 {now : U64} {address : U32} (h : EmptySpacedAt a.neighbours a.now)
    (ran : Link.resolve4 Mem a now address = ok b) : EmptySpacedAt b.neighbours b.now := by
  cases (resolve4_effect Mem a now address b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact h
  | full _ _ _ _ _ _ _ _ _ ask =>
    have keep := ask_at_keeps_parts Mem ask
    exact h.of_rows keep.neighbours (by rw [keep.now])
  | @taken count at_ p _ _ _ _ len place spot tail =>
    cases tail with
    | noCredit _ _ _ _ => exact h
    | @write rows rowsMut before n back put used1 due s1 _ _ _ _ _ forget asMut write _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a.neighbours = ok (rowsMut, back) at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours p n put write
      have keep := ask_at_keeps_parts Mem ask
      refine written (rows := a.neighbours) (by rw [keep.now]; exact h) (by rw [keep.neighbours]; exact wrote _)
        fun empty => by cases empty

theorem arp {now : U64} {p : Slice U8} (h : EmptySpacedAt a.neighbours a.now) (ran : Link.arp Mem a now p = ok b) :
    EmptySpacedAt b.neighbours b.now := by
  cases (arp_effect Mem a now p b).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => exact h
  | elsewhere _ _ _ _ _ _ merge _ => exact h.learn merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have second : EmptySpacedAt s2.neighbours s2.now := by
      cases add with
      | merged => exact h.learn merge
      | added more => exact (h.learn merge).learn more
    cases answer with
    | other _ _ => exact second
    | request _ owe =>
      have keep := owe_keeps_parts Mem owe
      exact second.of_rows keep.neighbours (by rw [keep.now])

/-- The step that empties rows: only one whose last request is a second old at `now`. -/
theorem failDueArp {now : U64} (h : EmptySpacedAt a.neighbours a.now) (clock : now.val ≤ a.now.val)
    (ran : Link.fail_due_arp Mem a now = ok b) : EmptySpacedAt b.neighbours b.now := by
  refine (fail_due_arp_preserves (P := fun s => EmptySpacedAt s.neighbours s.now ∧ now.val ≤ s.now.val) (fun old queue => ?_)
    (fun {a at_ n put free late} old here _ write => ?_) ⟨h, clock⟩ ran).1
  · have keep := queue_up_keeps_parts Mem queue
    exact ⟨old.1.of_rows keep.neighbours (by rw [keep.now]), by rw [keep.now]; exact old.2⟩
  · obtain ⟨_, _, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write
    refine ⟨written (rows := a.neighbours) old.1 (wrote _) fun _ t asked => ?_, old.2⟩
    have old_ := (spacedNow_iff n.asked now).mp late
    rw [show n.asked = .At t from asked] at old_
    exact Nat.le_trans old_ old.2

theorem requestHeader {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : EmptySpacedAt a.neighbours a.now) (ran : Link.request_header Mem a = ok (o, b)) : EmptySpacedAt b.neighbours b.now := by
  cases (request_header_effect Mem a o b).mp ran with
  | early _ => exact h
  | scanned _ failed scan =>
    exact (h.failDueArp (Nat.le_refl _) failed).of_rows (by rw [scan.frame]) (by rw [scan.frame])

theorem writeRequest {out out' : Slice U8} (h : EmptySpacedAt a.neighbours a.now)
    (ran : Link.write_request Mem a out = ok (b, out')) : EmptySpacedAt b.neighbours b.now := by
  obtain ⟨at_, count, wanted, len, same, other⟩ := write_request_effect Mem ran
  rw [neighbours_len_eq, ok.injEq] at len
  subst len
  by_cases last : at_ = 8#usize
  · rw [same last]; exact h
  · have keep := (other last).keeps
    obtain ⟨_, _, asMut, n, put, sent, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put index
    rw [nb_len_8] at inside
    obtain ⟨_, found⟩ := wanted_spec a a.now
    obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
    obtain ⟨-, row, there, open_⟩ := found.found inside
    obtain rfl := Option.some.inj (there.symm.trans here)
    refine written (rows := a.neighbours) (row := { row with sent := sent, asked := .At a.now })
      (by rw [keep.now]; exact h) (by rw [rows]; exact wrote _) fun empty => ?_
    rw [show row.kept = .Unresolved from open_.1] at empty
    cases empty

theorem destination {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (h : EmptySpacedAt a.neighbours a.now) (ran : Link.destination_for_send Mem a hop = ok (o, b)) : EmptySpacedAt b.neighbours b.now := by
  cases (destination_for_send_effect Mem _ _ _).mp ran with
  | kept => exact h
  | remembered _ _ remember =>
    obtain ⟨rows, clock⟩ := remember_same remember
    exact h.of_rows rows (by rw [clock])

end EmptySpacedAt

end LinkLayerArp
