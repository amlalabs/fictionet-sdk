import FictionetRouter.Groups.table_next_stop
import FictionetRouter.Groups.table_Table_stop
import RouterProofs.Inv.Room
import RouterProofs.Effect.Table.Leads

/-! # Effect of `table::next_stop` and `Table::stop`

This is the only file that unfolds `table.next_stop` and `table.Table.stop`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

private theorem array_index_mut_range_to_ok {N : Usize} (a : Array U8 N) (len : Usize)
    (h : len.val ≤ N.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := len } = ok (s, back) ∧
      s.length = len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    hl, ↓reduceIte, bind_tc_ok]
  exact ⟨_, _, rfl, by simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left h]⟩

/-- `table::next_stop` succeeds whenever `header.header4` returns a slice of at
most 60 octets and `options.follow_route` succeeds on it. -/
theorem next_stop_ok {D : Type} (ports : Slice (interface.Port D))
    (from_ : rules.Origin) (p : Slice U8)
    (hHdr : ∃ hdr : Slice U8, header.header4 p = ok hdr ∧ hdr.length ≤ 60)
    (hFollow : ∀ (s : Slice U8), s.length ≤ 60 →
      ∃ s' : Slice U8, options.follow_route s ports from_ (Array.repeat 4#usize 0#u8) = ok s') :
    ∃ addr : fictionet_core.addresses.Address, table.next_stop ports from_ p = ok addr := by
  obtain ⟨hdr, hhdr, hlen⟩ := hHdr
  have hle : (Slice.len hdr).val ≤ (60#usize).val := by
    rw [Slice.len_val]
    have : (60#usize).val = 60 := by decide
    omega
  obtain ⟨s, back0, hm0, hs_len⟩ :=
    array_index_mut_range_to_ok (Array.repeat 60#usize 0#u8) (Slice.len hdr) hle
  have hcopy_len : s.length = hdr.length := by
    simpa only [Slice.len_val] using hs_len
  obtain ⟨s1, hcp, _⟩ :=
    Library.ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s hdr hcopy_len)
  obtain ⟨s2, back1, hm1, hs2_len⟩ :=
    array_index_mut_range_to_ok (back0 s1) (Slice.len hdr) hle
  have hs2_le : s2.length ≤ 60 := by
    rw [hs2_len, Slice.len_val]
    exact hlen
  obtain ⟨s3, hfol⟩ := hFollow s2 hs2_le
  obtain ⟨b16, hb16, _⟩ := Library.ok_of_spec (Array.index_usize_spec (back1 s3) 16#usize (by scalar_tac))
  obtain ⟨b17, hb17, _⟩ := Library.ok_of_spec (Array.index_usize_spec (back1 s3) 17#usize (by scalar_tac))
  obtain ⟨b18, hb18, _⟩ := Library.ok_of_spec (Array.index_usize_spec (back1 s3) 18#usize (by scalar_tac))
  obtain ⟨b19, hb19, _⟩ := Library.ok_of_spec (Array.index_usize_spec (back1 s3) 19#usize (by scalar_tac))
  refine ⟨fictionet_core.addresses.Address.V4 (Array.make 4#usize [b16, b17, b18, b19]), ?_⟩
  unfold table.next_stop
  simp only [hhdr, bind_ok, hm0, uncurry_apply_pair, hcp, hm1, hfol, hb16, hb17, hb18, hb19]

/-- `Table::stop` always returns `Ok stop` or `Err fate` whenever its option,
header, ownership, and equality helpers are total. -/
theorem stop_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hHdr : seen.is_plain = false → ∃ hdr : Slice U8, header.header4 seen.octets = ok hdr ∧ hdr.length ≤ 60)
    (hHas : ∀ hdr, ∃ b : Bool, options.has_route hdr = ok b)
    (hStrict : ∀ hdr, ∃ b : Bool, options.is_strict hdr = ok b)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, ∃ b : Bool, interface.owns s from_ a = ok b)
    (hFollow : ∀ (s : Slice (interface.Port D)) (hdr : Slice U8), hdr.length ≤ 60 →
      ∃ hdr' : Slice U8, options.follow_route hdr s from_ (Array.repeat 4#usize 0#u8) = ok hdr')
    (hSame : ∀ a b, ∃ r : Bool, kinds.same a b = ok r) :
    ∃ res : core.result.Result table.Stop table.Fate,
      table.Table.stop portRoom routeRoom t from_ seen = ok res := by
  obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
  unfold table.Table.stop
  rw [hall, bind_ok]
  cases hp : seen.is_plain with
  | true =>
    exact ⟨.Ok _, by simp only [↓reduceIte, stop_at_eq, bind_ok]; rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hdr, hhdr, hlen⟩ := hHdr hp
    obtain ⟨hasR, hhas⟩ := hHas hdr
    rw [hhdr, bind_ok, hhas, bind_ok]
    cases hasR with
    | false =>
      exact ⟨.Ok _, by simp only [Bool.false_eq_true, ↓reduceIte, stop_at_eq, bind_ok]; rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨isS, hstr⟩ := hStrict hdr
      obtain ⟨owns, howns⟩ := hOwns ports seen.destination
      rw [hstr, bind_ok, howns, bind_ok]
      cases owns with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨addr, hns⟩ := next_stop_ok ports from_ seen.octets ⟨hdr, hhdr, hlen⟩ (hFollow ports)
        obtain ⟨eq, heq⟩ := hSame addr seen.destination
        exact ⟨.Ok { address := addr, is_strict := isS, is_followed := ¬ eq },
          by rw [hns, bind_ok, heq, bind_ok]⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases isS with
        | true => exact ⟨.Err (.Tell .Unrouted .OffRoute), rfl⟩
        | false => exact ⟨.Ok _, by simp only [Bool.false_eq_true, ↓reduceIte, stop_at_eq, bind_ok]; rfl⟩

end RouterProofs.Table
