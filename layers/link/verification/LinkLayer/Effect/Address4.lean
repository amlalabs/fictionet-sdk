import FictionetLayerLink
import Library
import LinkLayer.Lemmas.Arp.NextArp
import LinkLayer.Record.SameTactic

/-! # `Link::address4`, the one place proofs read it

`Link::address4` installs or withdraws an IPv4 address. It changes the address
table, its length and the ARP timer, and keeps every other part of the link
(`address4_frame`). `address4_held` says which addresses the link holds after it
and when the ARP timer is set again; `address4_reads` that what it does to the
table depends on the table alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::address4` changes the IPv4 addresses, their count and the ARP
timer alone. -/
theorem address4_frame (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } := by
  unfold Link.address4 at run
  cases rq with
  | Install _ =>
    obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
    cases b with
    | true =>
      cases Library.ok_inj run
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      split at run
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        rfl
      · cases Library.ok_inj run
        rfl
  | Withdraw _ =>
    unfold Link.withdraw4 at run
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

theorem address4_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    LinkRecord.Keeps [.addresses, .addressesLen, .arpDue] s s' := by
  have frame := address4_frame mem run
  frame_same [frame]

/-- The IPv4 addresses the link holds, in the order they were installed. -/
abbrev held4 (s : ArrayLink) : List U32 := s.addresses.val.take s.addresses_len.val

/-- The addresses held after `rq`: a new one goes last unless four are held; a withdrawn one leaves. -/
def heldAfter (held : List U32) : fictionet_interface_packets.Address4Request → List U32
  | .Install address => if address ∈ held ∨ held.length = 4 then held else held ++ [address]
  | .Withdraw address => held.erase address

/-- The ARP timer is at the next request due: never while the link has no address. -/
structure ArpDueSet (s : ArrayLink) : Prop where
  none : s.addresses_len.val = 0 → s.arp_due.val = U64.max
  some : 0 < s.addresses_len.val → NextArpAddressed s s.arp_due

/-- `Link::address4` on `s` answers `s'`. -/
structure Address4Done (s : ArrayLink) (rq : fictionet_interface_packets.Address4Request) (s' : ArrayLink) :
    Prop where
  run : Link.address4 Mem s rq = ok s'
  held : held4 s' = heldAfter (held4 s) rq
  len : s'.addresses_len.val ≤ 4
  same : heldAfter (held4 s) rq = held4 s → s' = s
  due : heldAfter (held4 s) rq ≠ held4 s → ArpDueSet s'

private theorem withdraw4_loop_spec (len : Usize) (hlen : len.val ≤ 4) :
    ∀ (m : Nat) (places : Slice U32) (at' : Usize),
      places.val.length = 4 → at'.val < len.val → len.val - 1 - at'.val = m →
      ∃ places', fictionet_layer_link.Link.withdraw4_loop len at' places = ok places' ∧
        places'.val.length = 4 ∧
        places'.val.take (len.val - 1) =
          places.val.take at'.val ++ (places.val.drop (at'.val + 1)).take (len.val - 1 - at'.val) := by
  intro m
  induction m with
  | zero =>
    intro places at' hpl hat hm
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    rw [hat1, Std.bind_ok]
    have hnot : ¬ (at1 < len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨places, rfl, hpl, ?_⟩
    have heq : len.val - 1 = at'.val := by omega
    rw [heq, Nat.sub_self, List.take_zero, List.append_nil]
  | succ m ih =>
    intro places at' hpl hat hm
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1]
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
    obtain ⟨pl2, hpl2, hpl2_len, htake⟩ := ih pl1 at1 hpl1_len (by scalar_tac) (by scalar_tac)
    refine ⟨pl2, hpl2, hpl2_len, ?_⟩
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

theorem address4_held (s : ArrayLink) (rq : fictionet_interface_packets.Address4Request)
    (len : s.addresses_len.val ≤ 4) : ∃ s', Address4Done s rq s' := by
  have count : (held4 s).length = s.addresses_len.val := by
    rw [List.length_take, addrs_len_4, Nat.min_eq_left len]
  have places : s.addresses.to_slice.len = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  cases rq with
  | Install a =>
    have ours := ours_spec s a len
    by_cases stays : a ∈ held4 s ∨ (held4 s).length = 4
    · have kept : heldAfter (held4 s) (.Install a) = held4 s := ite_eq_left stays
      refine ⟨s, { run := ?_, held := kept.symm, len := len, same := fun _ => rfl, due := fun new => absurd kept new }⟩
      unfold Link.address4
      by_cases holds : a ∈ s.addresses.val.take s.addresses_len.val
      · simp only [ours, holds, decide_true, Std.bind_ok, ↓reduceIte]
      · have full : ¬ s.addresses_len < 4#usize := by
          have four := stays.resolve_left holds
          rw [count] at four
          scalar_tac
        have back : arrayMutBack s.addresses s.addresses.to_slice = s.addresses := by
          rw [Std.Array.eq_iff, arrayMutBack_val s.addresses s.addresses.to_slice (by simp [Array.val_to_slice]),
            Array.val_to_slice]
        simp only [ours, holds, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, array_as_mut_eq,
          Std.uncurry_apply_pair, places, full, back]
    · have holds : a ∉ s.addresses.val.take s.addresses_len.val := fun h => stays (.inl h)
      have room : s.addresses_len.val < 4 := by
        have : s.addresses_len.val ≠ 4 := fun h => stays (.inr (count.trans h))
        omega
      have adds : heldAfter (held4 s) (.Install a) = held4 s ++ [a] := ite_eq_right stays
      obtain ⟨table, put, tableVal⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.addresses.to_slice s.addresses_len a
          (by simp [Slice.length, Array.val_to_slice]; omega))
      obtain ⟨more, sum, moreVal⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      obtain ⟨due, next, set⟩ := arpDueSet_of (s := s) (arrayMutBack s.addresses table) more
      refine ⟨_, { run := ?_, held := ?_, len := ?_, same := ?_, due := fun _ => set }⟩
      · unfold Link.address4
        have fits : s.addresses_len < 4#usize := by scalar_tac
        simp only [ours, holds, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, array_as_mut_eq,
          Std.uncurry_apply_pair, places, fits, put, sum, next]
      · rw [adds]
        have tableIs : table.val = s.addresses.val.set s.addresses_len.val a := by
          rw [tableVal, slice_set_val, Array.val_to_slice]
        have moreIs : more.val = s.addresses_len.val + 1 := by scalar_tac
        change (arrayMutBack s.addresses table).val.take more.val = _
        rw [arrayMutBack_val s.addresses table (by rw [tableIs, List.length_set, addrs_len_4]; rfl), tableIs, moreIs,
          List.take_set, List.take_succ_eq_append_getElem (by rw [addrs_len_4]; omega)]
        exact list_take_append_set s.addresses.val s.addresses_len.val _ a (by rw [addrs_len_4]; omega)
      · change more.val ≤ 4
        scalar_tac
      · intro kept
        rw [adds] at kept
        exact absurd (congrArg List.length kept) (by simp)
  | Withdraw a =>
    obtain ⟨idx, place⟩ := place4_spec s a len
    by_cases absent : idx = s.addresses_len
    · have holds : a ∉ held4 s := by
        intro member
        obtain ⟨j, inHeld, read⟩ := List.getElem_of_mem member
        have below : j < s.addresses_len.val := by rw [← count]; exact inHeld
        refine place.before j (by rw [absent]; exact below) ?_
        rw [List.getElem?_eq_getElem (by rw [addrs_len_4]; omega), ← read, List.getElem_take]
      have kept : heldAfter (held4 s) (.Withdraw a) = held4 s := List.erase_of_not_mem holds
      refine ⟨s, { run := ?_, held := kept.symm, len := len, same := fun _ => rfl, due := fun new => absurd kept new }⟩
      unfold Link.address4 Link.withdraw4
      simp only [place.run, Std.bind_ok]
      rw [ite_eq_left absent]
    · have below : idx.val < s.addresses_len.val := by
        have : idx.val ≠ s.addresses_len.val := fun e => absent (UScalar.eq_of_val_eq e)
        have := place.le
        omega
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
      have goes : heldAfter (held4 s) (.Withdraw a) = s.addresses.val.take idx.val ++
          (s.addresses.val.drop (idx.val + 1)).take (s.addresses_len.val - 1 - idx.val) := by
        change (held4 s).erase a = _
        rw [split, List.erase_append_right _ first, List.erase_cons_head]
      obtain ⟨moved, shift, movedLen, movedVal⟩ :=
        withdraw4_loop_spec s.addresses_len len (s.addresses_len.val - 1 - idx.val)
          s.addresses.to_slice idx (by simp) below rfl
      obtain ⟨fewer, less, fewerVal⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      obtain ⟨table, clear, tableVal⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec moved fewer 0#u32 (by simp [Slice.length, movedLen]; scalar_tac))
      obtain ⟨due, next, set⟩ := arpDueSet_of (s := s) (arrayMutBack s.addresses table) fewer
      refine ⟨_, { run := ?_, held := ?_, len := ?_, same := ?_, due := fun _ => set }⟩
      · unfold Link.address4 Link.withdraw4
        simp only [place.run, Std.bind_ok]
        rw [ite_eq_right absent]
        simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair, shift, less, clear, next]
      · rw [goes]
        have tableIs : table.val = moved.val.set fewer.val 0#u32 := by rw [tableVal, slice_set_val]
        have fewerIs : fewer.val = s.addresses_len.val - 1 := by scalar_tac
        change (arrayMutBack s.addresses table).val.take fewer.val = _
        rw [arrayMutBack_val s.addresses table (by rw [tableIs, List.length_set, movedLen]; rfl), tableIs, fewerIs,
          List.take_set_of_le (le_refl _), movedVal, Array.val_to_slice]
      · change fewer.val ≤ 4
        scalar_tac
      · intro kept
        change (held4 s).erase a = held4 s at kept
        have holds : a ∈ held4 s := by rw [split]; simp
        have shorter := List.length_erase_of_mem holds
        rw [kept] at shorter
        have := List.length_pos_of_mem holds
        omega

/-- Withdrawing an address the table holds shortens it. -/
theorem withdraw_held_shortens {s next : ArrayLink} {a : U32} {at_ : Usize} (inside : at_.val < s.addresses_len.val)
    (held : Array.index_usize s.addresses at_ = ok a) (run : Link.address4 Mem s (.Withdraw a) = ok next) :
    next.addresses_len.val < s.addresses_len.val := by
  obtain ⟨idx, place, before⟩ := place4_of_held inside held
  change Link.withdraw4 Mem s a = ok next at run
  unfold Link.withdraw4 at run
  rw [place, Std.bind_ok, ite_eq_right (by scalar_tac)] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨len, count, run⟩ := Library.bind_ok_inv run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨len', sub, value⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.addresses_len) (y := 1#usize)
    (by scalar_tac))
  obtain rfl := Library.ok_inj (count.symm.trans sub)
  change len.val < s.addresses_len.val
  scalar_tac

/-- What it does to the table depends on the table alone; the new ARP timer also on the ARP table. -/
theorem address4_reads {s t s' : ArrayLink} {rq : fictionet_interface_packets.Address4Request}
    (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len)
    (run : Link.address4 Mem s rq = ok s') :
    ∃ t', Link.address4 Mem t rq = ok t' ∧ t'.addresses = s'.addresses ∧ t'.addresses_len = s'.addresses_len ∧
      (t.neighbours = s.neighbours → t.arp_due = s.arp_due → t'.arp_due = s'.arp_due) := by
  have next : ∀ {places : Std.Array U32 4#usize} {len : Usize} {due : U64},
      Link.next_arp Mem { s with addresses := places, addresses_len := len } = ok due →
      ∃ due', Link.next_arp Mem { t with addresses := places, addresses_len := len } = ok due' ∧
        (t.neighbours = s.neighbours → due' = due) := by
    intro places len due ran
    obtain ⟨due', ran', -⟩ := next_arp_spec { t with addresses := places, addresses_len := len }
    refine ⟨due', ran', fun rows => Library.ok_inj ?_⟩
    rw [← ran', ← ran]
    exact next_arp_same rows rfl
  unfold Link.address4 at run ⊢
  cases rq with
  | Install a =>
    have ours : Link.ours Mem t a = Link.ours Mem s a := ours_same table count a
    dsimp only at run ⊢
    rw [ours]
    obtain ⟨held, holds, run⟩ := Library.bind_ok_inv run
    rw [holds, Std.bind_ok]
    cases held with
    | true =>
      cases Library.ok_inj run
      exact ⟨t, rfl, table, count, fun _ due => due⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair, table, count]
        at run ⊢
      by_cases room : s.addresses_len < s.addresses.to_slice.len
      · simp only [room, ↓reduceIte] at run ⊢
        obtain ⟨_, put, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, sum, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, due', same⟩ := next due
        cases Library.ok_inj run
        rw [put, Std.bind_ok, sum, Std.bind_ok, due', Std.bind_ok]
        exact ⟨_, rfl, rfl, rfl, fun rows _ => same rows⟩
      · simp only [room, ↓reduceIte] at run ⊢
        cases Library.ok_inj run
        exact ⟨_, rfl, rfl, rfl, fun _ due => due⟩
  | Withdraw a =>
    have place : Link.place4 Mem t a = Link.place4 Mem s a := place4_same table count a
    dsimp only at run ⊢
    unfold Link.withdraw4 at run ⊢
    rw [place]
    obtain ⟨idx, found, run⟩ := Library.bind_ok_inv run
    rw [found, Std.bind_ok, count]
    by_cases absent : idx = s.addresses_len
    · rw [ite_eq_left absent] at run ⊢
      cases Library.ok_inj run
      exact ⟨t, rfl, table, count, fun _ due => due⟩
    · rw [ite_eq_right absent] at run ⊢
      simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair, table] at run ⊢
      obtain ⟨_, shift, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, less, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, clear, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, due', same⟩ := next due
      cases Library.ok_inj run
      rw [shift, Std.bind_ok, less, Std.bind_ok, clear, Std.bind_ok, due', Std.bind_ok]
      exact ⟨_, rfl, rfl, rfl, fun rows _ => same rows⟩

end LinkEffect
