import FictionetLayerLink
import Library
import LinkLayer.Effect.DropOwedArp
import LinkLayer.Lemmas.Arp.NextArp
import LinkLayer.Record.SameTactic

/-! # `Link::address4`, the one place proofs read it

`Link::address4` installs or withdraws an IPv4 address. It changes the address
table, its length, the ARP timer and the queue of frames owed, and keeps every
other part of the link (`address4_frame`). `address4_held` says which addresses
the link holds after it, in which order, which frames are still owed and when the
ARP timer is set again; `address4_reads` that what it does depends on the table
and the queue alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- Installing an address changes the IPv4 addresses, their count and the ARP timer alone. -/
theorem install4_frame (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {a : U32} (run : Link.address4 mem s (.Install a) = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } := by
  unfold Link.address4 at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  · split at run
    · iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      rfl
    · cases Library.ok_inj run
      rfl

/-- `Link::address4` changes the IPv4 addresses, their count, the ARP timer and the queue of frames owed
alone. -/
theorem address4_frame (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due,
                  owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } := by
  cases rq with
  | Install _ =>
    rw [install4_frame mem run]
  | Withdraw _ =>
    unfold Link.address4 Link.withdraw4 at run
    obtain ⟨left, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨owed, start, len, rfl⟩ : ∃ owed start len,
        left = { s with owed := owed, owed_start := start, owed_len := len } :=
      ⟨_, _, _, drop_owed_arp_frame mem dropped⟩
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run
      rfl
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      rfl

/-- With no frame owed `Link::address4` changes the IPv4 addresses, their count and the ARP timer alone. -/
theorem address4_frame_none (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (none : s.owed_len = 0#usize) (run : Link.address4 mem s rq = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } := by
  cases rq with
  | Install _ => exact install4_frame mem run
  | Withdraw _ =>
    unfold Link.address4 Link.withdraw4 at run
    obtain ⟨left, dropped, rest⟩ := Library.bind_ok_inv run
    clear run
    cases drop_owed_arp_none mem none dropped
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv rest
    split at run
    · cases Library.ok_inj run
      rfl
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      iterate 4 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      rfl

theorem address4_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    LinkRecord.Keeps [.addresses, .addressesLen, .arpDue, .owed, .owedStart, .owedLen] s s' := by
  have frame := address4_frame mem run
  frame_same [frame]

/-- The IPv4 addresses the link holds, the first one the sender of its ARP requests. -/
abbrev held4 (s : ArrayLink) : List U32 := s.addresses.val.take s.addresses_len.val

/-- The addresses held after `rq`: one held already goes last, a new one goes last unless four are held; a
withdrawn one leaves. -/
def heldAfter (held : List U32) : fictionet_interface_packets.Address4Request → List U32
  | .Install address =>
    if address ∈ held then held.erase address ++ [address]
    else if held.length = 4 then held
    else held ++ [address]
  | .Withdraw address => held.erase address

/-- The frames owed after `rq`: a withdrawal drops the replies that claim the address. -/
def owedAfter (owed : List Owed) : fictionet_interface_packets.Address4Request → List Owed
  | .Install _ => owed
  | .Withdraw address => owed.filter fun item => !claims address item

/-- The ARP timer is at the next request due: never while the link has no address. -/
structure ArpDueSet (s : ArrayLink) : Prop where
  none : s.addresses_len.val = 0 → s.arp_due.val = U64.max
  some : 0 < s.addresses_len.val → NextArpAddressed s s.arp_due

/-- `Link::address4` on `s` answers `s'`. The ARP timer is set again when the count of addresses changes. -/
structure Address4Done (s : ArrayLink) (rq : fictionet_interface_packets.Address4Request) (s' : ArrayLink) :
    Prop where
  run : Link.address4 Mem s rq = ok s'
  held : held4 s' = heldAfter (held4 s) rq
  len : s'.addresses_len.val ≤ 4
  owed : owedRing s' = owedAfter (owedRing s) rq
  owedStart : s.owed_start.val < 8 → s'.owed_start.val < 8
  owedLen : s'.owed_len.val ≤ s.owed_len.val
  due : (s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due) ∨ ArpDueSet s'
  /-- One held already, or one more than four, changes at most the order of the addresses. -/
  again : ∀ address, rq = .Install address → address ∈ held4 s ∨ (held4 s).length = 4 →
    s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due ∧
      s'.addresses.val.drop s.addresses_len.val = s.addresses.val.drop s.addresses_len.val

private theorem close_up_spec (len : Usize) (hlen : len.val ≤ 4) :
    ∀ (m : Nat) (places : Slice U32) (at' : Usize),
      places.val.length = 4 → at'.val < len.val → len.val - 1 - at'.val = m →
      ∃ places', close_up places at' len = ok places' ∧
        places'.val.length = 4 ∧
        places'.val.take (len.val - 1) =
          places.val.take at'.val ++ (places.val.drop (at'.val + 1)).take (len.val - 1 - at'.val) ∧
        places'.val.drop len.val = places.val.drop len.val := by
  intro m
  induction m with
  | zero =>
    intro places at' hpl hat hm
    rw [close_up, close_up_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hnot : ¬ (at1 < len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨places, rfl, hpl, ?_, rfl⟩
    have heq : len.val - 1 = at'.val := by omega
    rw [heq, Nat.sub_self, List.take_zero, List.append_nil]
  | succ m ih =>
    intro places at' hpl hat hm
    rw [close_up, close_up_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hlt : at1 < len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec places at1 (by simp [Slice.length, hpl]; scalar_tac))
    rw [hv, Std.bind_ok]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec places at' v (by simp [Slice.length, hpl]; omega))
    rw [hpl1, Std.bind_ok]
    have hpl1_val : pl1.val = places.val.set at'.val v := by rw [hpl1v, slice_set_val]
    have hpl1_len : pl1.val.length = 4 := by rw [hpl1_val, List.length_set, hpl]
    obtain ⟨pl2, hpl2, hpl2_len, htake, hdropped⟩ := ih pl1 at1 hpl1_len (by scalar_tac) (by scalar_tac)
    refine ⟨pl2, hpl2, hpl2_len, ?_, by rw [hdropped, hpl1_val, List.drop_set_of_lt (by omega)]⟩
    rw [htake]
    have h1 : pl1.val.take at1.val = places.val.take at'.val ++ [v] := by
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [hpl1_val, ha1, List.take_set, List.take_succ_eq_append_getElem (by omega)]
      exact list_take_append_set places.val at'.val _ v (by omega)
    have h2 : (pl1.val.drop (at1.val + 1)).take (len.val - 1 - at1.val) =
        (places.val.drop (at'.val + 2)).take (len.val - 1 - (at'.val + 1)) := by
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [ha1, hpl1_val, List.drop_set_of_lt (by omega)]
    rw [h1, h2, List.append_assoc]
    congr 1
    have hdrop : places.val.drop (at'.val + 1) = v :: places.val.drop (at'.val + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), hvv]
      congr 1
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      simp only [ha1]
    rw [hdrop]
    have hsub : len.val - 1 - at'.val = (len.val - 1 - (at'.val + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
    rfl

private theorem arpDueSet_of {s : ArrayLink} (addresses : Std.Array U32 4#usize) (len : Usize) :
    ∃ due, Link.next_arp Mem { s with addresses := addresses, addresses_len := len } = ok due ∧
      ArpDueSet { s with addresses := addresses, addresses_len := len, arp_due := due } := by
  obtain ⟨due, run, none, some⟩ := next_arp_spec { s with addresses := addresses, addresses_len := len }
  exact ⟨due, run, none, fun pos => ⟨(some pos).below, (some pos).reached⟩⟩

private theorem held4_length {s : ArrayLink} (len : s.addresses_len.val ≤ 4) :
    (held4 s).length = s.addresses_len.val := by
  rw [List.length_take, addrs_len_4, Nat.min_eq_left len]

private theorem not_held {s : ArrayLink} {a : U32} {idx : Usize} (len : s.addresses_len.val ≤ 4)
    (place : Place4SpecPost s a idx) (absent : ¬ idx < s.addresses_len) : a ∉ held4 s := by
  intro member
  obtain ⟨j, inHeld, read⟩ := List.getElem_of_mem member
  have below : j < s.addresses_len.val := by rw [← held4_length len]; exact inHeld
  refine place.before j (by scalar_tac) ?_
  rw [List.getElem?_eq_getElem (by rw [addrs_len_4]; omega), ← read, List.getElem_take]

/-- What closing the gap at the place `idx` of the address `a` leaves in `moved`. -/
structure ClosedUp (s : ArrayLink) (a : U32) (idx : Usize) (moved : Slice U32) : Prop where
  run : close_up s.addresses.to_slice idx s.addresses_len = ok moved
  size : moved.val.length = 4
  left : moved.val.take (s.addresses_len.val - 1) = (held4 s).erase a
  past : moved.val.drop s.addresses_len.val = s.addresses.val.drop s.addresses_len.val
  holds : a ∈ held4 s

private theorem closed_up {s : ArrayLink} {a : U32} {idx : Usize} (len : s.addresses_len.val ≤ 4)
    (place : Place4SpecPost s a idx) (below : idx.val < s.addresses_len.val) : ∃ moved, ClosedUp s a idx moved := by
  have four : idx.val < s.addresses.val.length := by rw [addrs_len_4]; omega
  have here : s.addresses.val[idx.val]'four = a := by
    have read := place.found below
    rw [List.getElem?_eq_getElem four] at read
    exact Option.some.inj read
  have split : held4 s = s.addresses.val.take idx.val ++
      a :: (s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val) := by
    have parts := List.take_add (i := idx.val) (j := s.addresses_len.val - idx.val) (l := s.addresses.val)
    rw [Nat.add_sub_of_le (Nat.le_of_lt below)] at parts
    rw [held4, parts, List.drop_eq_getElem_cons four, here,
      show s.addresses_len.val - idx.val = (s.addresses_len.val - 1 - idx.val) + 1 by omega, List.take_succ_cons]
  have first : a ∉ s.addresses.val.take idx.val := by
    intro member
    obtain ⟨j, inTake, read⟩ := List.getElem_of_mem member
    have before : j < idx.val := by rw [List.length_take] at inTake; omega
    refine place.before j before ?_
    rw [List.getElem?_eq_getElem (by omega), ← read, List.getElem_take]
  obtain ⟨moved, shift, size, left, past⟩ := close_up_spec s.addresses_len len (s.addresses_len.val - 1 - idx.val)
    s.addresses.to_slice idx (by simp) below rfl
  refine ⟨moved, { run := shift, size := size, left := ?_, past := by rw [past, Array.val_to_slice]
                   holds := by rw [split]; simp }⟩
  rw [left, split, List.erase_append_right _ first, List.erase_cons_head, Array.val_to_slice]

private theorem places_len (s : ArrayLink) : s.addresses.to_slice.len = 4#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Array.val_to_slice]

theorem install_held (s : ArrayLink) (a : U32) (len : s.addresses_len.val ≤ 4) : ∃ s', Address4Done s (.Install a) s' := by
  obtain ⟨idx, place⟩ := place4_spec s a len
  by_cases below : idx < s.addresses_len
  · obtain ⟨moved, closed⟩ := closed_up len place below
    obtain ⟨last, less, lastVal⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
    obtain ⟨table, put, tableVal⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec moved last a (by simp [Slice.length, closed.size]; scalar_tac))
    have lastIs : last.val = s.addresses_len.val - 1 := by scalar_tac
    have tableIs : table.val = moved.val.set last.val a := by rw [tableVal, slice_set_val]
    refine ⟨{ s with addresses := arrayMutBack s.addresses table },
      { run := ?_, held := ?_, len := len, owed := rfl, owedStart := id, owedLen := le_refl _,
        due := .inl ⟨rfl, rfl⟩, again := fun _ _ _ => ⟨rfl, rfl, ?_⟩ }⟩
    · unfold Link.address4
      simp only [place.run, Std.bind_ok, array_as_mut_eq, Std.uncurry_apply_pair, below, ↓reduceIte, closed.run,
        less, put]
    · rw [heldAfter, ite_eq_left closed.holds, ← closed.left, ← lastIs]
      change (arrayMutBack s.addresses table).val.take s.addresses_len.val = _
      have pos : 0 < s.addresses_len.val := by scalar_tac
      rw [arrayMutBack_val s.addresses table (by rw [tableIs, List.length_set, closed.size]; rfl), tableIs,
        show s.addresses_len.val = last.val + 1 by omega, List.take_set,
        List.take_succ_eq_append_getElem (by rw [closed.size]; omega)]
      exact list_take_append_set moved.val last.val _ a (by rw [closed.size]; omega)
    · have pos : 0 < s.addresses_len.val := by scalar_tac
      change (arrayMutBack s.addresses table).val.drop s.addresses_len.val = _
      rw [arrayMutBack_val s.addresses table (by rw [tableIs, List.length_set, closed.size]; rfl), tableIs,
        List.drop_set_of_lt (by omega), closed.past]
  · have holds := not_held len place below
    by_cases full : (held4 s).length = 4
    · have noRoom : ¬ s.addresses_len < 4#usize := by rw [held4_length len] at full; scalar_tac
      have back : arrayMutBack s.addresses s.addresses.to_slice = s.addresses := by
        rw [Std.Array.eq_iff, arrayMutBack_val s.addresses s.addresses.to_slice (by simp [Array.val_to_slice]),
          Array.val_to_slice]
      refine ⟨s, { run := ?_, held := ?_, len := len, owed := rfl, owedStart := id, owedLen := le_refl _,
                   due := .inl ⟨rfl, rfl⟩, again := fun _ _ _ => ⟨rfl, rfl, rfl⟩ }⟩
      · unfold Link.address4
        simp only [place.run, Std.bind_ok, array_as_mut_eq, Std.uncurry_apply_pair, below, places_len, noRoom,
          ↓reduceIte, back]
      · rw [heldAfter, ite_eq_right holds, ite_eq_left full]
    · have room : s.addresses_len.val < 4 := by rw [held4_length len] at full; omega
      obtain ⟨table, put, tableVal⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.addresses.to_slice s.addresses_len a
          (by simp [Slice.length, Array.val_to_slice]; omega))
      obtain ⟨more, sum, moreVal⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      obtain ⟨due, next, set⟩ := arpDueSet_of (s := s) (arrayMutBack s.addresses table) more
      refine ⟨_, { run := ?_, held := ?_, len := ?_, owed := ?_, owedStart := ?_, owedLen := ?_, due := .inr set
                   again := fun other named stays => by
                     cases named
                     rcases stays with held | most
                     exacts [absurd held holds, absurd most full] }⟩
      · unfold Link.address4
        have fits : s.addresses_len < 4#usize := by scalar_tac
        simp only [place.run, Std.bind_ok, array_as_mut_eq, Std.uncurry_apply_pair, below, places_len, fits,
          ↓reduceIte, put, sum, next]
      · rw [heldAfter, ite_eq_right holds, ite_eq_right full]
        have tableIs : table.val = s.addresses.val.set s.addresses_len.val a := by
          rw [tableVal, slice_set_val, Array.val_to_slice]
        have moreIs : more.val = s.addresses_len.val + 1 := by scalar_tac
        change (arrayMutBack s.addresses table).val.take more.val = _
        rw [arrayMutBack_val s.addresses table (by rw [tableIs, List.length_set, addrs_len_4]; rfl), tableIs, moreIs,
          List.take_set, List.take_succ_eq_append_getElem (by rw [addrs_len_4]; omega)]
        exact list_take_append_set s.addresses.val s.addresses_len.val _ a (by rw [addrs_len_4]; omega)
      · change more.val ≤ 4
        scalar_tac
      · rfl
      · exact id
      · exact le_refl _

private theorem withdraw_done (s : ArrayLink) (a : U32) (len : s.addresses_len.val ≤ 4)
    (start : s.owed_start.val < 8) (queued : s.owed_len.val ≤ 8) : ∃ s', Address4Done s (.Withdraw a) s' := by
  obtain ⟨left, dropped⟩ := drop_owed_arp_spec s a start queued
  obtain ⟨owed, first, count, rfl⟩ : ∃ owed first count,
      left = { s with owed := owed, owed_start := first, owed_len := count } :=
    ⟨_, _, _, drop_owed_arp_frame Mem dropped.run⟩
  obtain ⟨idx, place⟩ := place4_spec s a len
  have found : Link.place4 Mem { s with owed := owed, owed_start := first, owed_len := count } a = ok idx :=
    (place4_same (s := s) rfl rfl a).trans place.run
  by_cases absent : idx = s.addresses_len
  · refine ⟨{ s with owed := owed, owed_start := first, owed_len := count },
      { run := ?_, held := ?_, len := len, owed := dropped.owed, owedStart := fun _ => dropped.start,
                 owedLen := dropped.len, due := .inl ⟨rfl, rfl⟩, again := fun _ named => by cases named }⟩
    · unfold Link.address4 Link.withdraw4
      simp only [dropped.run, found, Std.bind_ok]
      rw [ite_eq_left absent]
    · exact (List.erase_of_not_mem (not_held len place (by rw [absent]; exact lt_irrefl _))).symm
  · have below : idx.val < s.addresses_len.val :=
      Nat.lt_of_le_of_ne place.le fun e => absent (UScalar.eq_of_val_eq e)
    obtain ⟨moved, closed⟩ := closed_up len place below
    obtain ⟨fewer, less, fewerVal⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
    obtain ⟨table, clear, tableVal⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec moved fewer 0#u32 (by simp [Slice.length, closed.size]; scalar_tac))
    obtain ⟨due, next, set⟩ := arpDueSet_of
      (s := { s with owed := owed, owed_start := first, owed_len := count }) (arrayMutBack s.addresses table) fewer
    refine ⟨{ s with owed := owed, owed_start := first, owed_len := count
                     addresses := arrayMutBack s.addresses table, addresses_len := fewer, arp_due := due },
      { run := ?_, held := ?_, len := ?_, owed := dropped.owed, owedStart := fun _ => dropped.start,
                 owedLen := dropped.len, due := .inr set, again := fun _ named => by cases named }⟩
    · unfold Link.address4 Link.withdraw4
      simp only [dropped.run, found, Std.bind_ok]
      rw [ite_eq_right absent]
      simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair, closed.run, less, clear, next]
    · have tableIs : table.val = moved.val.set fewer.val 0#u32 := by rw [tableVal, slice_set_val]
      have fewerIs : fewer.val = s.addresses_len.val - 1 := by scalar_tac
      change (arrayMutBack s.addresses table).val.take fewer.val = (held4 s).erase a
      rw [arrayMutBack_val s.addresses table (by rw [tableIs, List.length_set, closed.size]; rfl), tableIs, fewerIs,
        List.take_set_of_le (le_refl _)]
      exact closed.left
    · change fewer.val ≤ 4
      scalar_tac

/-- The addresses a withdrawal leaves, whatever the queue of frames owed is. -/
theorem withdraw4_held {s s' : ArrayLink} {a : U32} (len : s.addresses_len.val ≤ 4)
    (run : Link.address4 Mem s (.Withdraw a) = ok s') :
    held4 s' = (held4 s).erase a ∧ s'.addresses_len.val ≤ 4 := by
  obtain ⟨t, done⟩ := withdraw_done { s with owed_start := 0#usize, owed_len := 0#usize } a len
    (by scalar_tac) (by scalar_tac)
  suffices same : s'.addresses = t.addresses ∧ s'.addresses_len = t.addresses_len by
    refine ⟨?_, by rw [same.2]; exact done.len⟩
    rw [held4, same.1, same.2]
    exact done.held
  have other := done.run
  unfold Link.address4 Link.withdraw4 at run other
  obtain ⟨left, dropped, run⟩ := Library.bind_ok_inv run
  obtain ⟨left0, dropped0, other⟩ := Library.bind_ok_inv other
  obtain ⟨owed, first, count, rfl⟩ : ∃ owed first count,
      left = { s with owed := owed, owed_start := first, owed_len := count } :=
    ⟨_, _, _, drop_owed_arp_frame Mem dropped⟩
  obtain ⟨owed0, first0, count0, rfl⟩ : ∃ owed first count,
      left0 = { s with owed := owed, owed_start := first, owed_len := count } := by
    have frame := drop_owed_arp_frame Mem dropped0
    exact ⟨_, _, _, frame⟩
  obtain ⟨idx, found, run⟩ := Library.bind_ok_inv run
  obtain ⟨idx0, found0, other⟩ := Library.bind_ok_inv other
  obtain rfl := Library.ok_inj (found.symm.trans
    ((place4_same (s := { s with owed := owed0, owed_start := first0, owed_len := count0 })
      (t := { s with owed := owed, owed_start := first, owed_len := count }) rfl rfl a).trans found0))
  by_cases absent : idx = s.addresses_len
  · rw [ite_eq_left absent] at run other
    cases Library.ok_inj run
    cases Library.ok_inj other
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right absent] at run other
    simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at run other
    obtain ⟨moved, closed, run⟩ := Library.bind_ok_inv run
    obtain ⟨moved0, closed0, other⟩ := Library.bind_ok_inv other
    obtain rfl := Library.ok_inj (closed.symm.trans closed0)
    obtain ⟨fewer, less, run⟩ := Library.bind_ok_inv run
    obtain ⟨fewer0, less0, other⟩ := Library.bind_ok_inv other
    obtain rfl := Library.ok_inj (less.symm.trans less0)
    obtain ⟨table, clear, run⟩ := Library.bind_ok_inv run
    obtain ⟨table0, clear0, other⟩ := Library.bind_ok_inv other
    obtain rfl := Library.ok_inj (clear.symm.trans clear0)
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, other⟩ := Library.bind_ok_inv other
    cases Library.ok_inj run
    cases Library.ok_inj other
    exact ⟨rfl, rfl⟩

theorem address4_held (s : ArrayLink) (rq : fictionet_interface_packets.Address4Request)
    (len : s.addresses_len.val ≤ 4) (start : s.owed_start.val < 8) (queued : s.owed_len.val ≤ 8) :
    ∃ s', Address4Done s rq s' := by
  cases rq with
  | Install a => exact install_held s a len
  | Withdraw a => exact withdraw_done s a len start queued

/-- The bounds of the queue hold after it. -/
theorem address4_queue {s s' : ArrayLink} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 Mem s rq = ok s') (start : s.owed_start.val < 8) (queued : s.owed_len.val ≤ 8) :
    s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ 8 := by
  unfold Link.address4 at run
  cases rq with
  | Install _ =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨start, queued⟩
    · split at run
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨start, queued⟩
      · cases Library.ok_inj run
        exact ⟨start, queued⟩
  | Withdraw a =>
    unfold Link.withdraw4 at run
    obtain ⟨left, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨start', len'⟩ : left.owed_start.val < 8 ∧ left.owed_len.val ≤ s.owed_len.val := by
      obtain ⟨_, done⟩ := drop_owed_arp_spec s a start queued
      cases Library.ok_inj (dropped.symm.trans done.run)
      exact ⟨done.start, done.len⟩
    have bounds : left.owed_start.val < 8 ∧ left.owed_len.val ≤ 8 := ⟨start', Nat.le_trans len' queued⟩
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run
      exact bounds
    · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact bounds

/-- `Link::next_arp` after a change of the addresses, on two links. -/
private theorem next_due_same {s t : ArrayLink} {places : Std.Array U32 4#usize} {len : Usize} {due : U64}
    (ran : Link.next_arp Mem { s with addresses := places, addresses_len := len } = ok due) :
    ∃ due', Link.next_arp Mem { t with addresses := places, addresses_len := len } = ok due' ∧
      (t.neighbours = s.neighbours → due' = due) := by
  obtain ⟨due', ran', -⟩ := next_arp_spec { t with addresses := places, addresses_len := len }
  refine ⟨due', ran', fun rows => Library.ok_inj ?_⟩
  rw [← ran', ← ran]
  exact next_arp_same rows rfl

/-- What `address4_reads` says of the links `s'` and `t'` that one request leaves of `s` and `t`. -/
structure Address4Same (s t s' t' : ArrayLink) : Prop where
  addresses : t'.addresses = s'.addresses
  count : t'.addresses_len = s'.addresses_len
  owed : t'.owed = s'.owed
  owedStart : t'.owed_start = s'.owed_start
  owedLen : t'.owed_len = s'.owed_len
  due : t.neighbours = s.neighbours → t.arp_due = s.arp_due → t'.arp_due = s'.arp_due

/-- What it does depends on the addresses and the queue alone; the new ARP timer also on the ARP table. -/
theorem address4_reads {s t s' : ArrayLink} {rq : fictionet_interface_packets.Address4Request}
    (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len) (owed : t.owed = s.owed)
    (first : t.owed_start = s.owed_start) (queued : t.owed_len = s.owed_len)
    (run : Link.address4 Mem s rq = ok s') : ∃ t', Link.address4 Mem t rq = ok t' ∧ Address4Same s t s' t' := by
  unfold Link.address4 at run ⊢
  cases rq with
  | Install a =>
    have place : Link.place4 Mem t a = Link.place4 Mem s a := place4_same table count a
    dsimp only at run ⊢
    rw [place]
    obtain ⟨idx, found, run⟩ := Library.bind_ok_inv run
    rw [found, Std.bind_ok]
    simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair, table, count] at run ⊢
    by_cases below : idx < s.addresses_len
    · rw [ite_eq_left below] at run ⊢
      obtain ⟨_, shift, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, less, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, put, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      rw [shift, Std.bind_ok, less, Std.bind_ok, put, Std.bind_ok]
      exact ⟨_, rfl, rfl, rfl, owed, first, queued, fun _ due => due⟩
    · rw [ite_eq_right below] at run ⊢
      by_cases room : s.addresses_len < s.addresses.to_slice.len
      · simp only [room, ↓reduceIte] at run ⊢
        obtain ⟨_, put, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, sum, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, due', same⟩ := next_due_same (t := t) due
        cases Library.ok_inj run
        rw [put, Std.bind_ok, sum, Std.bind_ok, due', Std.bind_ok]
        exact ⟨_, rfl, rfl, rfl, owed, first, queued, fun rows _ => same rows⟩
      · simp only [room, ↓reduceIte] at run ⊢
        cases Library.ok_inj run
        exact ⟨_, rfl, rfl, rfl, owed, first, queued, fun _ due => due⟩
  | Withdraw a =>
    dsimp only at run ⊢
    unfold Link.withdraw4 at run ⊢
    obtain ⟨left, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨ring, start, len, rfl⟩ : ∃ ring start len,
        left = { s with owed := ring, owed_start := start, owed_len := len } :=
      ⟨_, _, _, drop_owed_arp_frame Mem dropped⟩
    have dropped' : Link.drop_owed_arp Mem t a =
        ok { t with owed := ring, owed_start := start, owed_len := len } := by
      rw [drop_owed_arp_ring Mem s t a owed first queued, dropped]
      simp only [bind_tc_eq, Std.bind_ok]
    rw [dropped', Std.bind_ok]
    have place := place4_same (s := { s with owed := ring, owed_start := start, owed_len := len })
      (t := { t with owed := ring, owed_start := start, owed_len := len }) table count a
    rw [place]
    obtain ⟨idx, found, run⟩ := Library.bind_ok_inv run
    rw [found, Std.bind_ok]
    dsimp only at run ⊢
    rw [count]
    by_cases absent : idx = s.addresses_len
    · rw [ite_eq_left absent] at run ⊢
      cases Library.ok_inj run
      exact ⟨_, rfl, table, rfl, rfl, rfl, rfl, fun _ due => due⟩
    · rw [ite_eq_right absent] at run ⊢
      simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair, table] at run ⊢
      obtain ⟨_, shift, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, less, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, clear, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, due', same⟩ :=
        next_due_same (s := { s with owed := ring, owed_start := start, owed_len := len })
          (t := { t with owed := ring, owed_start := start, owed_len := len }) due
      cases Library.ok_inj run
      rw [shift, Std.bind_ok, less, Std.bind_ok, clear, Std.bind_ok, due', Std.bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun rows _ => same rows⟩

/-- Withdrawing an address the link holds leaves it one address fewer, and no more frames owed. -/
theorem withdraw4_fewer {s s' : ArrayLink} {a : U32} (holds : a ∈ held4 s)
    (run : Link.address4 Mem s (.Withdraw a) = ok s') :
    s'.addresses_len.val < s.addresses_len.val ∧ s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp holds
  obtain ⟨below, here⟩ : j < s.addresses_len.val ∧ s.addresses.val[j]? = some a := by
    rw [List.getElem?_take] at here
    split at here
    · exact ⟨by assumption, here⟩
    · cases here
  unfold Link.address4 Link.withdraw4 at run
  obtain ⟨left, dropped, run⟩ := Library.bind_ok_inv run
  have fewer := drop_owed_arp_no_more Mem dropped
  obtain ⟨owed, start, len, rfl⟩ : ∃ owed start len,
      left = { s with owed := owed, owed_start := start, owed_len := len } :=
    ⟨_, _, _, drop_owed_arp_frame Mem dropped⟩
  obtain ⟨idx, placed, run⟩ := Library.bind_ok_inv run
  have before : idx.val < s.addresses_len.val := place4_held (j := j) below here placed
  split at run
  · rename_i last
    rw [last] at before
    exact absurd before (Nat.lt_irrefl _)
  · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨count, less, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨down, sub, value⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
    cases Library.ok_inj (sub.symm.trans less)
    exact ⟨by dsimp only; scalar_tac, fewer⟩

end LinkEffect
