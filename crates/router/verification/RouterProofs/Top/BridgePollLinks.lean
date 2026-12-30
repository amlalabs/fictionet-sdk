import RouterProofs.Top.BridgePollInvJudge
import RouterProofs.Effect.Router.PollSettleBase

/-! # Unconditional link-frame and slot-count preservation

Proves unconditional `SameLinks` and slot-count preservation across
`free_read`, `advance`, `drop_for`, `pass_made(..., false)`, `fail`, and
`end_waits` (discharging both `run_timers_poll_ok` and `SettleContract`). -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section PollTimers

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (slots : Slots)
  (rule : rules.Rule R)

/-! ## 1. Unconditional link-frame and slot-count preservation -/

/-- Two port lists have the same length and preserve every link predicate at
every active port index. -/
def SameLinks (ps1 ps2 : List (Port (Recorded D))) : Prop :=
  ps2.length = ps1.length ∧
  ∀ (P : Effect.Interface.PlacesLink → Prop) j,
    Effect.Router.ActiveAt ps1 j (fun u => P u.link) →
    Effect.Router.ActiveAt ps2 j (fun u => P u.link)

theorem sameLinks_refl (ps : List (Port (Recorded D))) : SameLinks ps ps :=
  ⟨rfl, fun _ _ h => h⟩

theorem sameLinks_trans {ps1 ps2 ps3 : List (Port (Recorded D))}
    (h12 : SameLinks ps1 ps2) (h23 : SameLinks ps2 ps3) : SameLinks ps1 ps3 :=
  ⟨h23.1.trans h12.1, fun P j h => h23.2 P j (h12.2 P j h)⟩

private theorem sameLinks_of_port_mut_same_link (hPorts : Keeps portRoom portsIn)
    {t : table.Table Ports Routes} {port : Usize}
    {o : Option (Used (Recorded D))} {back : Option (Used (Recorded D)) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (o, back))
    (next : Option (Used (Recorded D)))
    (hlink : match o, next with
      | none, none => True
      | some u1, some u2 => u2.link = u1.link
      | _, _ => False) :
    (back next).now = t.now ∧ SameLinks (portsIn t.ports) (portsIn (back next).ports) := by
  obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm2, hpm_back⟩ :=
    Table.port_mut_spec hPorts routeRoom t port (fun sl' => by
      obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port
      exact ⟨c, b, hok, hf.1⟩)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
  obtain ⟨_, _, hok1, hc1, hrest1⟩ := Effect.Interface.at_mut_ok sl port
  obtain ⟨hcEq, hbEq⟩ := Library.ok_pair_inj (hat_ok.symm.trans hok1)
  have hcurEq : o = ((portsIn t.ports)[port.val]?).bind (·.used) := by rw [hcEq, hc1, hslVal]
  refine ⟨rfl, (hpm_back next).2, fun P j hj p u hp hu => ?_⟩
  rw [(hpm_back next).1, hbEq] at hp
  by_cases hne : j = port.val
  · subst hne
    have h1 := (hrest1 next).2.1
    rw [hp] at h1
    cases hget : sl.val[port.val]? with
    | none => rw [hget] at h1; cases h1
    | some orig =>
      rw [hget] at h1
      dsimp only [Option.map] at h1
      have hgetP : (portsIn t.ports)[port.val]? = some orig := by rw [← hslVal]; exact hget
      cases o with
      | none =>
        cases next with
        | none =>
          cases hu0 : orig.used with
          | none => rw [hu0] at h1; obtain rfl := Option.some.inj h1.symm; cases hu
          | some u0 => rw [hgetP, Option.bind_some, hu0] at hcurEq; cases hcurEq
        | some _ => exact hlink.elim
      | some u1 =>
        cases next with
        | none => exact hlink.elim
        | some u2 =>
          dsimp only at hlink
          cases hu0 : orig.used with
          | none => rw [hgetP, Option.bind_some, hu0] at hcurEq; cases hcurEq
          | some u0 =>
            have hu0Eq : u0 = u1 := Option.some.inj (by rw [hgetP, Option.bind_some, hu0] at hcurEq; exact hcurEq.symm)
            subst hu0Eq
            simp only [hu0, Option.getD] at h1
            obtain rfl := Option.some.inj h1.symm
            obtain rfl := Option.some.inj hu.symm
            rw [hlink]; exact hj orig u0 hgetP hu0
  · rw [(hrest1 next).2.2 j hne, hslVal] at hp
    exact hj p u hp hu

theorem sameLinks_table_count (hPorts : Keeps portRoom portsIn)
    {t t' : table.Table Ports Routes} {orig : rules.Origin} {e : table.End}
    (h : table.Table.count portRoom routeRoom t orig e = ok t') :
    t'.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.count at h
  cases orig with
  | Host => obtain rfl := Library.ok_inj h; exact ⟨rfl, sameLinks_refl _⟩
  | Port port =>
    obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h1
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm none trivial
    | some _ =>
      obtain ⟨⟨_, cback⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      obtain ⟨i1, _, h3⟩ := Library.bind_ok_inv h2
      rcases hcb : cback i1 with ⟨_, _, _, _, _, _, _, _, _, _⟩
      rw [hcb] at h3
      obtain rfl := Library.ok_inj h3
      exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm (some _) rfl

theorem sameLinks_table_one_goes (hPorts : Keeps portRoom portsIn)
    {t t' : table.Table Ports Routes} {orig : rules.Origin}
    (h : table.Table.one_goes portRoom routeRoom t orig = ok t') :
    t'.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.one_goes at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  unfold table.Table.set_waiting at h2
  cases orig with
  | Host => obtain rfl := Library.ok_inj h2; exact ⟨rfl, sameLinks_refl _⟩
  | Port _ =>
    obtain ⟨⟨o, _⟩, hpm, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    cases o with
    | none => obtain rfl := Library.ok_inj h3; exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm none trivial
    | some _ =>
      obtain rfl := Library.ok_inj h3
      exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm (some _) rfl

private theorem sameLinks_table_one_waits (hPorts : Keeps portRoom portsIn)
    {t t' : table.Table Ports Routes} {orig : rules.Origin}
    (h : table.Table.one_waits portRoom routeRoom t orig = ok t') :
    t'.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.one_waits at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  unfold table.Table.set_waiting at h2
  cases orig with
  | Host => obtain rfl := Library.ok_inj h2; exact ⟨rfl, sameLinks_refl _⟩
  | Port _ =>
    obtain ⟨⟨o, _⟩, hpm, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    cases o with
    | none => obtain rfl := Library.ok_inj h3; exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm none trivial
    | some _ =>
      obtain rfl := Library.ok_inj h3
      exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm (some _) rfl

private theorem sameLinks_table_report (hPorts : Keeps portRoom portsIn)
    {t t' : table.Table Ports Routes} {orig : rules.Origin} {seen : header.Seen}
    {rep : message.Report} {out out' : Array U8 1280#usize} {told : Option Usize}
    (h : table.Table.report portRoom routeRoom t orig seen rep MTU out = ok (told, t', out')) :
    t'.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.report at h
  obtain ⟨bm, _, h1⟩ := Library.bind_ok_inv h
  cases bm with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj h1); exact ⟨rfl, sameLinks_refl _⟩
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨w, _, h2⟩ := Library.bind_ok_inv h1
    cases w with
    | NoRoute | Never => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj h2); exact ⟨rfl, sameLinks_refl _⟩
    | Hop _ =>
      obtain ⟨osrc, _, h3⟩ := Library.bind_ok_inv h2
      cases osrc with
      | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj h3); exact ⟨rfl, sameLinks_refl _⟩
      | some _ =>
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨⟨b1, t1⟩, hmt, h5⟩ := Library.bind_ok_inv h4
        simp only [Std.uncurry_apply_pair] at h5
        have hmtSL : t1.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn t1.ports) := by
          unfold table.Table.may_tell at hmt
          obtain ⟨_, _, m1⟩ := Library.bind_ok_inv hmt
          cases orig with
          | Host =>
            obtain ⟨⟨_, _⟩, _, m2⟩ := Library.bind_ok_inv m1
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj m2); exact ⟨rfl, sameLinks_refl _⟩
          | Port _ =>
            obtain ⟨⟨o, _⟩, hpm, m2⟩ := Library.bind_ok_inv m1
            cases o with
            | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj m2)
                      exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm none trivial
            | some _ =>
              obtain ⟨⟨_, _⟩, _, m3⟩ := Library.bind_ok_inv m2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj m3)
              exact sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpm (some _) rfl
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj h5); exact hmtSL
        | true =>
          simp only [↓reduceIte] at h5
          obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨⟨o1, _⟩, _, h7⟩ := Library.bind_ok_inv h6
          simp only [Std.uncurry_apply_pair] at h7
          cases o1 with
          | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj h7); exact hmtSL
          | some _ =>
            dsimp only at h7
            split at h7 <;> (obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj h7); exact hmtSL)

private theorem slice_index_mut_usize_len {α : Type} {s : Slice α} {i : Usize}
    {x : α} {back : α → Slice α}
    (h : Slice.index_mut_usize s i = ok (x, back)) (v : α) :
    (back v).length = s.length := by
  unfold Slice.index_mut_usize at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
  simp [Slice.set, Slice.length]

private theorem same_slots_len_give_back (hSlots : Keeps slotRoom slotsIn)
    {q q' : queue.Queue Slots} {at_ : Usize}
    (h : queue.Queue.give_back slotRoom q at_ = ok q') :
    (slotsIn q'.slots).length = (slotsIn q.slots).length := by
  unfold queue.Queue.give_back at h
  obtain ⟨⟨s, back⟩, hch, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨⟨s1, iback⟩, hidx, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain rfl := Library.ok_inj h2
  obtain ⟨s0, back0, hch0, _, hs0len, _, hback0⟩ := Room.change_spec hSlots q.slots
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hch.symm.trans hch0)
  have hs'len := slice_index_mut_usize_len hidx { s1 with next := q.free }
  dsimp only; rw [hback0 _ hs'len]; exact hs'len.trans hs0len

private theorem same_slots_len_remove (hSlots : Keeps slotRoom slotsIn)
    {q q' : queue.Queue Slots} {place : queue.Place} {o : Option queue.Place}
    (h : queue.Queue.remove slotRoom q place = ok (o, q')) :
    (slotsIn q'.slots).length = (slotsIn q.slots).length := by
  unfold queue.Queue.remove at h
  obtain ⟨⟨s, back⟩, hch, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨s0, back0, hch0, _, hs0len, _, hback0⟩ := Room.change_spec hSlots q.slots
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hch.symm.trans hch0)
  obtain ⟨sl, _, h2⟩ := Library.bind_ok_inv h1
  split at h2
  · obtain ⟨⟨s1, iback⟩, hidx, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
    have hs'len := slice_index_mut_usize_len hidx { s1 with next := sl.next }
    dsimp only; rw [hback0 _ hs'len]; exact hs'len.trans hs0len
  · obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
    dsimp only; rw [hback0 s rfl]; exact hs0len

private theorem same_slots_len_at_hand_mut (hSlots : Keeps slotRoom slotsIn)
    {q : queue.Queue Slots} {sl : memory.Slot MTU} {back : memory.Slot MTU → queue.Queue Slots}
    (h : queue.Queue.at_hand_mut slotRoom q = ok (sl, back)) (v : memory.Slot MTU) :
    (slotsIn (back v).slots).length = (slotsIn q.slots).length := by
  unfold queue.Queue.at_hand_mut at h
  obtain ⟨⟨s, rback⟩, hch, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨s0, rback0, hch0, _, hs0len, _, hrback0⟩ := Room.change_spec hSlots q.slots
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hch.symm.trans hch0)
  obtain ⟨⟨_, iback⟩, hidx, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨_, hbackEq⟩ := Prod.mk.inj (Library.ok_inj h2)
  rw [← hbackEq]
  have hslen := slice_index_mut_usize_len hidx v
  dsimp only; rw [hrback0 _ hslen]; exact hslen.trans hs0len

private theorem same_slots_len_append (hSlots : Keeps slotRoom slotsIn)
    {q q' : queue.Queue Slots} {at_ : Usize}
    (h : queue.Queue.append slotRoom q at_ = ok q') :
    (slotsIn q'.slots).length = (slotsIn q.slots).length := by
  unfold queue.Queue.append at h
  obtain ⟨⟨s, back⟩, hch, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨s0, back0, hch0, _, hs0len, _, hback0⟩ := Room.change_spec hSlots q.slots
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hch.symm.trans hch0)
  obtain ⟨⟨sl, iback1⟩, hidx1, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  have hs1len := slice_index_mut_usize_len hidx1 { sl with next := queue.END }
  split at h2
  · obtain ⟨⟨sl2, iback2⟩, hidx2, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    obtain rfl := Library.ok_inj h3
    have hs2len := slice_index_mut_usize_len hidx2 { sl2 with next := q.at_hand }
    dsimp only; rw [hback0 _ (hs2len.trans hs1len)]; exact (hs2len.trans hs1len).trans hs0len
  · obtain rfl := Library.ok_inj h2
    dsimp only; rw [hback0 _ hs1len]; exact hs1len.trans hs0len

theorem free_read_sameLinks (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R}
    (h : router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok s') :
    s'.table.now = s.table.now ∧ SameLinks (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length := by
  unfold router.Router.free_read at h
  cases hr : s.read_by_net with
  | none =>
    rw [hr] at h; dsimp only at h
    obtain rfl := Library.ok_inj h; exact ⟨rfl, sameLinks_refl _, rfl⟩
  | some at_ =>
    rw [hr] at h; dsimp only at h
    obtain ⟨q', hgb, h1⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h1
    exact ⟨rfl, sameLinks_refl _, same_slots_len_give_back slotRoom slotsIn hSlots hgb⟩

theorem drop_for_sameLinks (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {place : queue.Place} {e : table.End} {next : Option queue.Place}
    (h : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place e = ok (next, s')) :
    s'.table.now = s.table.now ∧ SameLinks (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length := by
  unfold router.Router.drop_for at h
  obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t1, ht1, h2⟩ := Library.bind_ok_inv h1
  have h1SL : t1.now = s.table.now ∧ SameLinks (portsIn s.table.ports) (portsIn t1.ports) := by
    cases hm : sl.held.is_made with
    | true => rw [hm] at ht1; simp only [↓reduceIte] at ht1; obtain rfl := Library.ok_inj ht1; exact ⟨rfl, sameLinks_refl _⟩
    | false => rw [hm] at ht1; simp only [Bool.false_eq_true, ↓reduceIte] at ht1; exact sameLinks_table_count portRoom routeRoom portsIn hPorts ht1
  unfold router.Router.drop_packet at h2
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨t2, hg, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨⟨_, q1⟩, hrem, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨q2, hgb, h6⟩ := Library.bind_ok_inv h5
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
  have h2SL := sameLinks_table_one_goes portRoom routeRoom portsIn hPorts hg
  exact ⟨h2SL.1.trans h1SL.1, sameLinks_trans h1SL.2 h2SL.2,
    (same_slots_len_give_back slotRoom slotsIn hSlots hgb).trans (same_slots_len_remove slotRoom slotsIn hSlots hrem)⟩

theorem advance_sameLinks (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {now : Instant}
    (h : router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok s') :
    now.micros.val.toNat / 1000 ≤ s'.table.now.micros.val.toNat / 1000 ∧
    s.table.now.micros.val.toNat / 1000 ≤ s'.table.now.micros.val.toNat / 1000 ∧
    SameLinks (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length := by
  unfold router.Router.advance at h
  rw [Table.advance_spec portRoom routeRoom s.table now, Std.bind_ok] at h
  simp only [Std.uncurry_apply_pair] at h
  set nextNow := if now.micros > s.table.now.micros then now else s.table.now
  have hgeNow : now.micros.val.toNat / 1000 ≤ nextNow.micros.val.toNat / 1000 := by
    simp only [nextNow]; split
    · exact Nat.le_refl _
    · rename_i hc; have : ¬ s.table.now.micros.val < now.micros.val := hc
      exact Nat.div_le_div_right (Int.toNat_le_toNat (by omega))
  have hgeOld : s.table.now.micros.val.toNat / 1000 ≤ nextNow.micros.val.toNat / 1000 := by
    simp only [nextNow]; split
    · rename_i hc; have : s.table.now.micros.val < now.micros.val := hc
      exact Nat.div_le_div_right (Int.toNat_le_toNat (by omega))
    · exact Nat.le_refl _
  cases hb : decide (s.table.expiry < nextNow.micros) with
  | false =>
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    exact ⟨hgeNow, hgeOld, sameLinks_refl _, rfl⟩
  | true =>
    rw [hb] at h
    simp only [↓reduceIte] at h
    obtain ⟨t1, hfe, h1⟩ := Library.bind_ok_inv h
    have ht1 : t1.now = nextNow ∧ t1.ports = s.table.ports := by
      unfold table.Table.find_expiry at hfe
      obtain ⟨_, _, f1⟩ := Library.bind_ok_inv hfe
      obtain ⟨_, _, f2⟩ := Library.bind_ok_inv f1
      obtain rfl := Library.ok_inj f2; exact ⟨rfl, rfl⟩
    have hdcLoop : ∀ next self steps,
        Counted.OkThen (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver) next self steps)
          (fun after => after.table.now = self.table.now ∧
            SameLinks (portsIn self.table.ports) (portsIn after.table.ports) ∧
            (slotsIn after.queue.slots).length = (slotsIn self.queue.slots).length) := by
      apply router.Router.drop_changed_loop.fixpoint_induct
        (motive := fun f => ∀ next self steps,
          Counted.OkThen (f next self steps)
            (fun after => after.table.now = self.table.now ∧
              SameLinks (portsIn self.table.ports) (portsIn after.table.ports) ∧
              (slotsIn after.queue.slots).length = (slotsIn self.queue.slots).length))
      · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
        apply Counted.okThen_func_admissible
      · intro _ ih next self steps
        rw [Counted.okThen_iff]; intro after hd
        cases next with
        | none => dsimp only at hd; obtain rfl := Library.ok_inj hd; exact ⟨rfl, sameLinks_refl _, rfl⟩
        | some place =>
          dsimp only at hd
          obtain ⟨i, _, d1⟩ := Library.bind_ok_inv hd
          by_cases hlt : steps < i
          · rw [ite_eq_left hlt] at d1
            obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
            obtain ⟨b, _, d3⟩ := Library.bind_ok_inv d2
            obtain ⟨⟨self1, next1⟩, hbr, d4⟩ := Library.bind_ok_inv d3
            simp only [Std.uncurry_apply_pair] at d4
            obtain ⟨steps1, _, d5⟩ := Library.bind_ok_inv d4
            have hstep : self1.table.now = self.table.now ∧
                SameLinks (portsIn self.table.ports) (portsIn self1.table.ports) ∧
                (slotsIn self1.queue.slots).length = (slotsIn self.queue.slots).length := by
              cases b with
              | true =>
                simp only [↓reduceIte] at hbr
                obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hbr
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj b1)
                exact ⟨rfl, sameLinks_refl _, rfl⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨⟨_, s2⟩, hdf, b1⟩ := Library.bind_ok_inv hbr
                simp only [Std.uncurry_apply_pair] at b1
                obtain ⟨hEqS, _⟩ := Prod.mk.inj (Library.ok_inj b1)
                rw [← hEqS]
                exact drop_for_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hdf
            obtain ⟨hn2, hsl2, hq2⟩ := (Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after d5
            exact ⟨hn2.trans hstep.1, sameLinks_trans hstep.2.1 hsl2, hq2.trans hstep.2.2⟩
          · rw [ite_eq_right hlt] at d1; obtain rfl := Library.ok_inj d1; exact ⟨rfl, sameLinks_refl _, rfl⟩
    unfold router.Router.drop_changed at h1
    obtain ⟨first, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨hn, hsl, hq⟩ := (Counted.okThen_iff _ _).mp (hdcLoop first { s with table := t1 } 0#usize) s' h2
    exact ⟨by rw [hn, ht1.1]; exact hgeNow, by rw [hn, ht1.1]; exact hgeOld, by rw [ht1.2] at hsl; exact hsl, hq⟩

private theorem pass_made_false_sameLinks (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {from_ : rules.Origin} {octets : Slice U8}
    (h : router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets false = ok s') :
    s'.table.now = s.table.now ∧ SameLinks (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length := by
  have hchg : ∀ (s0 s1 : router.Router Ports Routes Slots R) flow r,
      router.Router.change portRoom routeRoom slotRoom rule (recording driver) s0 flow = ok (r, s1) →
      s1.table = s0.table ∧ (slotsIn s1.queue.slots).length = (slotsIn s0.queue.slots).length := by
    intro s0 s1 flow r hc
    unfold router.Router.change at hc
    obtain ⟨_, _, c1⟩ := Library.bind_ok_inv hc; obtain ⟨_, _, c2⟩ := Library.bind_ok_inv c1
    obtain ⟨_, _, c3⟩ := Library.bind_ok_inv c2; obtain ⟨_, _, c4⟩ := Library.bind_ok_inv c3
    obtain ⟨⟨_, back⟩, hmut, c5⟩ := Library.bind_ok_inv c4; obtain ⟨⟨_, sl2⟩, _, c6⟩ := Library.bind_ok_inv c5
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj c6)
    exact ⟨rfl, same_slots_len_at_hand_mut slotRoom slotsIn hSlots hmut sl2⟩
  have hjudge : ∀ (s0 s1 : router.Router Ports Routes Slots R) fate,
      router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s0 true = ok (fate, s1) →
      s1.table = s0.table ∧ (slotsIn s1.queue.slots).length = (slotsIn s0.queue.slots).length := by
    intro s0 s1 fate hj
    unfold router.Router.judge at hj
    obtain ⟨_, _, j1⟩ := Library.bind_ok_inv hj
    obtain ⟨⟨r, sa⟩, ha, j2⟩ := Library.bind_ok_inv j1
    have hsa : sa.table = s0.table ∧ (slotsIn sa.queue.slots).length = (slotsIn s0.queue.slots).length := by
      unfold router.Router.ask_received at ha
      obtain ⟨_, _, a1⟩ := Library.bind_ok_inv ha; obtain ⟨_, _, a2⟩ := Library.bind_ok_inv a1
      obtain ⟨⟨res, r1, pkt1⟩, _, a3⟩ := Library.bind_ok_inv a2
      simp only [Std.uncurry_apply_pair] at a3
      cases res with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, Std.bind_ok] at a3
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj a3); exact ⟨rfl, rfl⟩
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, View.changed_eq, Std.bind_ok] at a3
        cases hpc : pkt1.changed with
        | none =>
          rw [hpc] at a3; dsimp only at a3
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj a3); exact ⟨rfl, rfl⟩
        | some flow =>
          rw [hpc] at a3; dsimp only at a3
          exact hchg { s0 with rule := r1 } sa flow r a3
    cases r with
    | Err _ => obtain ⟨_, _, j3⟩ := Library.bind_ok_inv j2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj j3); exact hsa
    | Ok _ =>
      obtain ⟨_, _, j3⟩ := Library.bind_ok_inv j2; obtain ⟨_, _, j4⟩ := Library.bind_ok_inv j3
      obtain ⟨o1, _, j5⟩ := Library.bind_ok_inv j4
      cases o1 with
      | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj j5); exact hsa
      | some _ =>
        obtain ⟨rf, _, j6⟩ := Library.bind_ok_inv j5
        cases rf with
        | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj j6); exact hsa
        | Ok _ =>
          obtain ⟨⟨r2, sb, _⟩, hb, j7⟩ := Library.bind_ok_inv j6
          have hsb : sb.table = sa.table ∧ (slotsIn sb.queue.slots).length = (slotsIn sa.queue.slots).length := by
            unfold router.Router.ask_routed at hb
            obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hb; obtain ⟨_, _, b2⟩ := Library.bind_ok_inv b1
            obtain ⟨⟨res, r1, pkt1, _⟩, _, b3⟩ := Library.bind_ok_inv b2
            simp only [Std.uncurry_apply_pair] at b3
            cases res with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok, Std.bind_ok] at b3
              obtain ⟨_, hEq⟩ := Prod.mk.inj (Library.ok_inj b3)
              obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
              exact ⟨rfl, rfl⟩
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, View.changed_eq, Std.bind_ok] at b3
              cases hpc : pkt1.changed with
              | none =>
                rw [hpc] at b3; dsimp only at b3
                obtain ⟨_, hEq⟩ := Prod.mk.inj (Library.ok_inj b3)
                obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
                exact ⟨rfl, rfl⟩
              | some flow =>
                rw [hpc] at b3; dsimp only at b3
                obtain ⟨⟨_, sc⟩, hc, b4⟩ := Library.bind_ok_inv b3
                simp only [Std.uncurry_apply_pair] at b4
                obtain ⟨_, hEq⟩ := Prod.mk.inj (Library.ok_inj b4)
                obtain ⟨hEqS, _⟩ := Prod.mk.inj hEq
                rw [← hEqS]
                exact hchg { sa with rule := r1 } sc flow _ hc
          cases r2 with
          | Err _ =>
            obtain ⟨_, _, j8⟩ := Library.bind_ok_inv j7; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj j8)
            exact ⟨hsb.1.trans hsa.1, hsb.2.trans hsa.2⟩
          | Ok _ =>
            obtain ⟨_, _, j8⟩ := Library.bind_ok_inv j7; obtain ⟨_, _, j9⟩ := Library.bind_ok_inv j8
            obtain ⟨o2, _, j10⟩ := Library.bind_ok_inv j9
            cases o2 with
            | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj j10); exact ⟨hsb.1.trans hsa.1, hsb.2.trans hsa.2⟩
            | some _ =>
              obtain ⟨_, _, j11⟩ := Library.bind_ok_inv j10; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj j11)
              exact ⟨hsb.1.trans hsa.1, hsb.2.trans hsa.2⟩
  have htakeFreeLen : ∀ (q q1 : queue.Queue Slots) o, queue.Queue.take_free slotRoom q = ok (o, q1) →
      (slotsIn q1.slots).length = (slotsIn q.slots).length := by
    intro q q1 o htf
    obtain ⟨o', q1', htf', hnone, hsome⟩ := Queue.take_free_spec hSlots q
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (htf.symm.trans htf')
    by_cases hlt : q.free.val < (slotsIn q.slots).length
    · rw [(hsome hlt).2]
    · rw [(hnone (by omega)).2]
  have hmrLoop : ∀ t q r1 b o busiest, ∀ next steps,
      Counted.OkThen (router.Router.make_room_loop portRoom routeRoom slotRoom rule (recording driver)
          next t q r1 b o busiest steps)
        (fun res => res.2.1.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn res.2.1.ports) ∧
          (slotsIn res.2.2.1.slots).length = (slotsIn q.slots).length) := by
    intro t q r1 b o busiest
    apply router.Router.make_room_loop.fixpoint_induct
      (motive := fun f => ∀ next steps,
        Counted.OkThen (f next steps)
          (fun res => res.2.1.now = t.now ∧ SameLinks (portsIn t.ports) (portsIn res.2.1.ports) ∧
            (slotsIn res.2.2.1.slots).length = (slotsIn q.slots).length))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih next steps
      rw [Counted.okThen_iff]; intro res hm
      cases next with
      | none => dsimp only at hm; obtain rfl := Library.ok_inj hm; exact ⟨rfl, sameLinks_refl _, rfl⟩
      | some place =>
        dsimp only at hm
        obtain ⟨i, _, m1⟩ := Library.bind_ok_inv hm
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at m1
          obtain ⟨_, _, m2⟩ := Library.bind_ok_inv m1
          obtain ⟨b1, _, m3⟩ := Library.bind_ok_inv m2
          cases b1 with
          | true =>
            simp only [↓reduceIte] at m3
            obtain ⟨⟨_, s1⟩, hdf, m4⟩ := Library.bind_ok_inv m3
            obtain ⟨⟨_, q1⟩, htf, m5⟩ := Library.bind_ok_inv m4
            obtain rfl := Library.ok_inj m5
            obtain ⟨hn1, hsl1, hq1⟩ := drop_for_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hdf
            exact ⟨hn1, hsl1, (htakeFreeLen _ _ _ htf).trans hq1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at m3
            obtain ⟨next1, _, m4⟩ := Library.bind_ok_inv m3
            obtain ⟨steps1, _, m5⟩ := Library.bind_ok_inv m4
            exact (Counted.okThen_iff _ _).mp (ih next1 steps1) res m5
        · rw [ite_eq_right hlt] at m1; obtain rfl := Library.ok_inj m1; exact ⟨rfl, sameLinks_refl _, rfl⟩
  have henter : ∀ (s0 s1 : router.Router Ports Routes Slots R),
      router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s0 = ok s1 →
      s1.table.now = s0.table.now ∧ SameLinks (portsIn s0.table.ports) (portsIn s1.table.ports) ∧
      (slotsIn s1.queue.slots).length = (slotsIn s0.queue.slots).length := by
    intro s0 s1 he
    unfold router.Router.enter at he
    obtain ⟨_, _, e1⟩ := Library.bind_ok_inv he
    obtain ⟨⟨o, sMR⟩, hmr, e2⟩ := Library.bind_ok_inv e1
    have hmrSL : sMR.table.now = s0.table.now ∧ SameLinks (portsIn s0.table.ports) (portsIn sMR.table.ports) ∧
        (slotsIn sMR.queue.slots).length = (slotsIn s0.queue.slots).length := by
      unfold router.Router.make_room at hmr
      obtain ⟨⟨o1, q1⟩, htf, r1⟩ := Library.bind_ok_inv hmr
      have hq1 := htakeFreeLen _ _ _ htf
      cases o1 with
      | some _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r1); exact ⟨rfl, sameLinks_refl _, hq1⟩
      | none =>
        obtain ⟨bus, _, r2⟩ := Library.bind_ok_inv r1; obtain ⟨fst, _, r3⟩ := Library.bind_ok_inv r2
        obtain ⟨res, hloop, r4⟩ := Library.bind_ok_inv r3
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r4)
        obtain ⟨hn, hsl, hq2⟩ := (Counted.okThen_iff _ _).mp (hmrLoop s0.table q1 s0.rule s0.is_lent s0.read_by_net bus fst 0#usize) res hloop
        exact ⟨hn, hsl, hq2.trans hq1⟩
    cases o with
    | none => obtain rfl := Library.ok_inj e2; exact hmrSL
    | some _ =>
      obtain ⟨q2, happ, e3⟩ := Library.bind_ok_inv e2
      obtain ⟨t2, how, e4⟩ := Library.bind_ok_inv e3
      obtain rfl := Library.ok_inj e4
      have howSL := sameLinks_table_one_waits portRoom routeRoom portsIn hPorts how
      exact ⟨howSL.1.trans hmrSL.1, sameLinks_trans hmrSL.2.1 howSL.2,
        (same_slots_len_append slotRoom slotsIn hSlots happ).trans hmrSL.2.2⟩
  unfold router.Router.pass_made at h
  obtain ⟨⟨_, bk0⟩, hmut0, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨sl1, _, h2⟩ := Library.bind_ok_inv h1
  have hlen0 := same_slots_len_at_hand_mut slotRoom slotsIn hSlots hmut0 { sl1 with origin := from_ }
  unfold router.Router.send_made at h2
  obtain ⟨⟨sl2, bk1⟩, hmut1, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  have hlen1 := (same_slots_len_at_hand_mut slotRoom slotsIn hSlots hmut1 { sl2 with time := s.table.now }).trans hlen0
  obtain ⟨⟨fate, sJ⟩, hj, h4⟩ := Library.bind_ok_inv h3
  simp only [Std.uncurry_apply_pair] at h4
  obtain ⟨htJ, hlenJ⟩ := hjudge _ sJ fate hj
  have hlen2 := hlenJ.trans hlen1
  cases fate with
  | Answer _ | Tell _ _ | Drop _ => obtain rfl := Library.ok_inj h4; exact ⟨by rw [htJ], by rw [htJ]; exact sameLinks_refl _, hlen2⟩
  | Pass held =>
    unfold router.Router.go at h4
    obtain ⟨⟨sl3, bk2⟩, hmut2, h5⟩ := Library.bind_ok_inv h4
    simp only [Std.uncurry_apply_pair] at h5
    have hlen3 := (same_slots_len_at_hand_mut slotRoom slotsIn hSlots hmut2 { sl3 with held }).trans hlen2
    cases hhop : held.hop with
    | Host =>
      rw [hhop] at h5; dsimp only at h5
      obtain ⟨hn, hsl, hq⟩ := henter _ s' h5
      exact ⟨by rw [hn, htJ], by rw [htJ] at hsl; exact hsl, hq.trans hlen3⟩
    | Port port _ =>
      rw [hhop] at h5; dsimp only at h5
      obtain ⟨t, ht, h6⟩ := Library.bind_ok_inv h5
      have htLater : t = router.Turn.Later := by
        unfold router.Router.turn at ht
        obtain ⟨o, _, ht1⟩ := Library.bind_ok_inv ht
        cases o with
        | none => exact (Library.ok_inj ht1).symm
        | some _ => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht1; exact (Library.ok_inj ht1).symm
      subst htLater
      dsimp only at h6
      obtain ⟨sE, he, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨hnE, hslE, hqE⟩ := henter _ sE he
      unfold router.Router.may_go at h7
      obtain ⟨⟨oM, _⟩, hpmM, h8⟩ := Library.bind_ok_inv h7
      simp only [Std.uncurry_apply_pair] at h8
      have hmgSL : s'.table.now = sE.table.now ∧ SameLinks (portsIn sE.table.ports) (portsIn s'.table.ports) ∧
          s'.queue = sE.queue := by
        cases oM with
        | none => obtain rfl := Library.ok_inj h8
                  exact ⟨(sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpmM none trivial).1,
                    (sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpmM none trivial).2, rfl⟩
        | some u =>
          obtain rfl := Library.ok_inj h8
          have hm := sameLinks_of_port_mut_same_link portRoom routeRoom portsIn hPorts hpmM
            (some { u with wake := 0#u64 }) rfl
          exact ⟨hm.1, hm.2, rfl⟩
      exact ⟨by rw [hmgSL.1, hnE, htJ],
        sameLinks_trans (by rw [htJ] at hslE; exact hslE) hmgSL.2.1,
        by rw [hmgSL.2.2]; exact hqE.trans hlen3⟩

theorem end_waits_sameLinks (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {port : Usize} {lost : fictionet_core.addresses.Address}
    {reason : fictionet_interface_packets.UnreachableReason}
    (h : router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason = ok s') :
    s'.table.now = s.table.now ∧ SameLinks (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    (slotsIn s'.queue.slots).length = (slotsIn s.queue.slots).length := by
  have hfailSL : ∀ (s0 s1 : router.Router Ports Routes Slots R) place wa next,
      router.Router.fail portRoom routeRoom slotRoom rule (recording driver) s0 place wa = ok (next, s1) →
      s1.table.now = s0.table.now ∧ SameLinks (portsIn s0.table.ports) (portsIn s1.table.ports) ∧
      (slotsIn s1.queue.slots).length = (slotsIn s0.queue.slots).length := by
    intro s0 s1 place wa next hf
    unfold router.Router.fail at hf
    obtain ⟨sl, _, f1⟩ := Library.bind_ok_inv hf; obtain ⟨_, _, f2⟩ := Library.bind_ok_inv f1
    obtain ⟨o, _, f3⟩ := Library.bind_ok_inv f2
    obtain ⟨⟨t1, _, told⟩, hrep, f4⟩ := Library.bind_ok_inv f3
    simp only [Std.uncurry_apply_pair] at f4
    have hrepSL : t1.now = s0.table.now ∧ SameLinks (portsIn s0.table.ports) (portsIn t1.ports) := by
      cases o with
      | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj hrep); exact ⟨rfl, sameLinks_refl _⟩
      | some _ =>
        dsimp only at hrep
        split at hrep
        · obtain ⟨⟨_, _, _⟩, hr, hrep2⟩ := Library.bind_ok_inv hrep
          simp only [Std.uncurry_apply_pair] at hrep2
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj hrep2)
          exact sameLinks_table_report portRoom routeRoom portsIn hPorts hr
        · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj hrep); exact ⟨rfl, sameLinks_refl _⟩
    obtain ⟨⟨_, s2⟩, hdf, f5⟩ := Library.bind_ok_inv f4
    simp only [Std.uncurry_apply_pair] at f5
    obtain ⟨hn2, hsl2, hq2⟩ := drop_for_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hdf
    cases told with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj f5); exact ⟨hn2.trans hrepSL.1, sameLinks_trans hrepSL.2 hsl2, hq2⟩
    | some _ =>
      obtain ⟨_, _, f6⟩ := Library.bind_ok_inv f5
      obtain ⟨s3, hpm, f7⟩ := Library.bind_ok_inv f6
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj f7)
      obtain ⟨hn3, hsl3, hq3⟩ := pass_made_false_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hpm
      exact ⟨hn3.trans (hn2.trans hrepSL.1), sameLinks_trans (sameLinks_trans hrepSL.2 hsl2) hsl3, hq3.trans hq2⟩
  have hewLoop : ∀ wa, ∀ next self steps,
      Counted.OkThen (router.Router.end_waits_loop portRoom routeRoom slotRoom rule (recording driver) next self port lost wa steps)
        (fun after => after.table.now = self.table.now ∧
          SameLinks (portsIn self.table.ports) (portsIn after.table.ports) ∧
          (slotsIn after.queue.slots).length = (slotsIn self.queue.slots).length) := by
    intro wa
    apply router.Router.end_waits_loop.fixpoint_induct
      (motive := fun f => ∀ next self steps,
        Counted.OkThen (f next self steps)
          (fun after => after.table.now = self.table.now ∧
            SameLinks (portsIn self.table.ports) (portsIn after.table.ports) ∧
            (slotsIn after.queue.slots).length = (slotsIn self.queue.slots).length))
    · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih next self steps
      rw [Counted.okThen_iff]; intro after he
      cases next with
      | none => dsimp only at he; obtain rfl := Library.ok_inj he; exact ⟨rfl, sameLinks_refl _, rfl⟩
      | some place =>
        dsimp only at he
        obtain ⟨i, _, e1⟩ := Library.bind_ok_inv he
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at e1
          obtain ⟨sl, _, e2⟩ := Library.bind_ok_inv e1
          obtain ⟨b, _, e3⟩ := Library.bind_ok_inv e2
          obtain ⟨⟨self1, next1⟩, hbr, e4⟩ := Library.bind_ok_inv e3
          simp only [Std.uncurry_apply_pair] at e4
          obtain ⟨steps1, _, e5⟩ := Library.bind_ok_inv e4
          have hstep : self1.table.now = self.table.now ∧
              SameLinks (portsIn self.table.ports) (portsIn self1.table.ports) ∧
              (slotsIn self1.queue.slots).length = (slotsIn self.queue.slots).length := by
            cases hb0 : (sl.held.is_asked && b) with
            | false =>
              rw [hb0] at hbr
              simp only [Bool.false_eq_true, ↓reduceIte] at hbr
              obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hbr
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj b1); exact ⟨rfl, sameLinks_refl _, rfl⟩
            | true =>
              rw [hb0] at hbr
              simp only [↓reduceIte] at hbr
              obtain ⟨b1, _, br1⟩ := Library.bind_ok_inv hbr
              cases b1 with
              | true =>
                simp only [↓reduceIte] at br1
                obtain ⟨⟨_, s2⟩, hf, br2⟩ := Library.bind_ok_inv br1
                simp only [Std.uncurry_apply_pair] at br2
                obtain ⟨hEqS, _⟩ := Prod.mk.inj (Library.ok_inj br2)
                rw [← hEqS]
                exact hfailSL self s2 place wa _ hf
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at br1
                obtain ⟨_, _, br2⟩ := Library.bind_ok_inv br1
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj br2); exact ⟨rfl, sameLinks_refl _, rfl⟩
          obtain ⟨hn2, hsl2, hq2⟩ := (Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after e5
          exact ⟨hn2.trans hstep.1, sameLinks_trans hstep.2.1 hsl2, hq2.trans hstep.2.2⟩
        · rw [ite_eq_right hlt] at e1; obtain rfl := Library.ok_inj e1; exact ⟨rfl, sameLinks_refl _, rfl⟩
  unfold router.Router.end_waits at h
  obtain ⟨wa, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨fst, _, h2⟩ := Library.bind_ok_inv h1
  exact (Counted.okThen_iff _ _).mp (hewLoop wa fst s 0#usize) s' h2

end PollTimers

end RouterProofs.Top
