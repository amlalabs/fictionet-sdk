import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # The native results of `send_room`

Each literal call, with the octets its caller left in the run, is one that
`UdpSendRoomCall` describes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

theorem udpSockets_send_room_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back))
    (written : Slice U8) (length : ∀ first, answer = .Ok first → written.length = first.length) :
    UdpSendRoomCall udp before st handle len to_ written answer (back (udpRoomReturned answer written)) := by
  unfold sockets.udp_calls.UdpSockets.send_room at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨es', readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
    have here : es[slot]? = some entry := at_
    simp only [readEs, Std.bind_ok, core.slice.Slice.get, here] at ran
    obtain ⟨limits, limitsAt, ran⟩ := Library.bind_ok_inv ran
    rw [mutRow, Std.bind_ok] at ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      dsimp only
      rw [storage.rows.2.2.2 _ _ _ mutRow]
      exact .noRow selected readRow
    | some row =>
      have kept : UdpRoomRefused udp before
          { before with udp := { before.udp with rows := rowBack (some row) } } :=
        ⟨rfl, udpSplitRowsSame_of_back storage.rows mutRow⟩
      dsimp only at ran
      obtain ⟨found, ends, ran⟩ := Library.bind_ok_inv ran
      cases found with
      | Err why =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact .ends selected readRow (udpSendEnds_of (entries := before.entries) limitsAt ends) kept
      | Ok found =>
        obtain ⟨loc, rem, check⟩ := found
        dsimp only at ran
        obtain ⟨b, isB, ran⟩ := Library.bind_ok_inv ran
        cases b
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨b1, isB1, ran⟩ := Library.bind_ok_inv ran
        cases b1
        rotate_left
        · simp only [↓reduceIte] at ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          obtain ⟨nonzero, notHeld⟩ := holds_source_of_unheld isB1
          have named : check ≠ .Unspecified := by rintro rfl; simp at isB
          exact .unheld (ends := (loc, rem, check)) selected readRow
            (udpSendEnds_of (entries := before.entries) limitsAt ends) named nonzero notHeld kept
        all_goals simp only [Bool.false_eq_true, ↓reduceIte] at ran
        all_goals
          obtain ⟨placed, place_, ran⟩ := Library.bind_ok_inv ran
          cases placed with
          | none =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            exact .full selected readRow (udpSendEnds_of (entries := before.entries) limitsAt ends) place_ kept
          | some place =>
            simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
            obtain ⟨last, hlast, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨old, octetsBack, readOld, mutOld, keepOld⟩ := storage.payload row.tx.payload
            rw [mutOld, Std.bind_ok] at ran
            simp only [uncurry_apply_pair] at ran
            obtain ⟨⟨first, put_⟩, hfirst, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨isAnswer, isBack⟩ := Prod.mk.inj (Library.ok_inj ran)
            subst isAnswer
            have valLast := Library.add_val hlast
            rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hfirst
            have inside : last.val ≤ old.length := by
              by_contra past
              unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at hfirst
              split at hfirst
              · rename_i h; exact past h.2
              · simp at hfirst
            obtain ⟨first', put', hfirst', shape⟩ := UdpLayerRfc.range_mut_spec
              ({ start := place, «end» := last } : core.ops.range.Range Usize) old
              (by show place.val ≤ last.val; omega) inside
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hfirst'.symm.trans hfirst))
            have firstLen : first'.length = len.val := by
              rw [shape.length]; show last.val - place.val = _; omega
            have size : written.length = len.val := (length _ rfl).trans firstLen
            have written_ : (put' written).val = old.val.setSlice! place.val written.val := by
              rw [shape.write, Slice.setSlice!_val]
            obtain rfl := (udpSplitEnds_source (ends_of_mono (limits_to_le limitsAt) ends)).2.2.1
            rw [← isBack]
            exact .room selected (udpSendEnds_of (entries := before.entries) limitsAt ends) place_ readOld
              ⟨by
                rw [shape.val]
                show old.val.slice place.val last.val = _
                rw [List.slice, valLast, Nat.add_sub_cancel_left]; rfl, firstLen⟩
              ⟨rfl, old, put' written, readOld, keepOld (put' written)
                  (by show (put' written).val.length = old.val.length; rw [written_, List.length_setSlice!]),
                by omega, written_⟩
              (udpSplitRowWritten_of_back storage.rows mutRow _)
              (udpSplitEntryWritten_of_back readEs keepEs at_ _) rfl

/-- Every refusal leaves the entries as the same storage, an earlier reservation
among them, and every row as it read, octets included. -/
theorem UdpSendRoomCall.refused {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {why : sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written (.Err why) after) : UdpRoomRefused udp before after := by
  cases call with
  | invalidHandle | noRow => exact ⟨rfl, rfl, fun _ => rfl⟩
  | ends _ _ _ kept | unheld _ _ _ _ _ _ kept | full _ _ _ _ kept => exact kept

end StackGlue.Poll
