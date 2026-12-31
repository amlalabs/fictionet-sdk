import FictionetStack.Groups.sockets_layout_TcpPlaces
import FictionetStack.Groups.sockets_tcp_forget_rooms_loop
import Library
import StackProofs.Lemmas.SliceWritten
import StorageLaws

/-! What the end of a poll does to the rooms `send_room` gave: the count of polls goes on, and where it starts
again at zero every room is forgotten. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackEffect

/-- An entry with its room forgotten. -/
def roomless (entry : sockets.TcpEntry) : sockets.TcpEntry := { entry with room := 0#usize }

private theorem forget_rooms_from (left : Nat) : ∀ (before : Slice sockets.TcpEntry) (at_ : Usize),
    before.val.length = at_.val + left → ∃ after, sockets.tcp.forget_rooms_loop before at_ = ok after ∧
      ∀ i : Nat, after.val[i]? = if i < at_.val then before.val[i]? else before.val[i]?.map roomless := by
  induction left with
  | zero =>
    intro before at_ size
    have over : ¬ at_ < Slice.len before := by scalar_tac
    exact ⟨before, by rw [sockets.tcp.forget_rooms_loop]; simp only [over, ↓reduceIte], by grind⟩
  | succ left ih =>
    intro before at_ size
    have inside : at_.val < before.val.length := by omega
    have less : at_ < Slice.len before := inside
    obtain ⟨next, advance, one⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have one : next.val = at_.val + 1 := one
    have read : before[at_]? = some before.val[at_.val] := List.getElem?_eq_getElem inside
    have wrote : (before.set_opt at_ (some (roomless before.val[at_.val]))).val =
        before.val.set at_.val (roomless before.val[at_.val]) := by
      rw [Slice.set_opt_val_eq, StackGlue.Poll.list_set_opt_some]
    obtain ⟨after, rest, same⟩ := ih (before.set_opt at_ (some (roomless before.val[at_.val]))) next
      (by rw [wrote]; grind)
    refine ⟨after, ?_, fun i => ?_⟩
    · rw [sockets.tcp.forget_rooms_loop]
      simp only [less, ↓reduceIte, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, read, advance]
      exact rest
    · rw [same, wrote, one, List.getElem?_set]
      rcases Nat.lt_trichotomy i at_.val with before_ | rfl | after_
      · simp [before_, Nat.lt_succ_of_lt before_, before_.ne']
      · simp only [inside, ↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self, List.getElem?_eq_getElem, Option.map_some]
        rfl
      · simp [after_.ne, Nat.not_lt.mpr after_, after_.not_gt]

/-- `forget_rooms` forgets the room of every entry, and changes nothing else. -/
theorem forget_rooms_spec (before : Slice sockets.TcpEntry) :
    ∃ after, sockets.tcp.forget_rooms before = ok after ∧ after.val = before.val.map roomless := by
  obtain ⟨after, ran, same⟩ := forget_rooms_from before.val.length before 0#usize (by simp)
  exact ⟨after, ran, List.ext_getElem? fun i => by simpa using same i⟩

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- The entries of `after` are those of `before`, each with its room forgotten. -/
def RoomsForgot (tcp : sockets.TcpMemory TM TE B G C O) (before after : TcpSocks) : Prop :=
  ∃ entries back new, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back) ∧
    new.val = entries.val.map roomless ∧ after.entries = back new

/-- The same, read. -/
theorem RoomsForgot.read (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    (forgot : RoomsForgot tcp before after) : ∃ old new, (EntriesRef).as_ref before.entries = ok old ∧
      (EntriesRef).as_ref after.entries = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) entry, new.val[i]? = some entry → ∃ was, old.val[i]? = some was ∧ entry = roomless was := by
  obtain ⟨entries, back, new, lent, same, gave⟩ := forgot
  obtain ⟨old, _, read, lent', again⟩ := law before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent'.symm.trans lent)
  have length : new.length = old.length := by rw [Slice.length, same, List.length_map]
  refine ⟨old, new, read, gave ▸ again new length, length, fun i entry here => ?_⟩
  rw [same, List.getElem?_map] at here
  obtain ⟨was, at_, rfl⟩ := Option.map_eq_some_iff.mp here
  exact ⟨was, at_, rfl⟩

/-- What the end of a poll leaves of the rooms given: the count goes on by one where a room was given, the mark
of a room given is cleared, and the entries lose their rooms where the count is at zero again. -/
structure RoomsEnded (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks) (entries : TE) (epoch : U64)
    (mark : Bool) : Prop where
  counted : epoch = if before.room_given then core.num.U64.wrapping_add before.epoch 1#u64 else before.epoch
  cleared : mark = false
  left : if before.room_given = true ∧ epoch = 0#u64 then RoomsForgot tcp before { before with entries }
    else entries = before.entries

/-- The step of `finish_egress_poll` that ends the rooms. -/
theorem rooms_ended {before : TcpSocks} {entries : TE} {epoch : U64} {mark : Bool}
    (ran : (if before.room_given then do
        let next ← lift (core.num.U64.wrapping_add before.epoch 1#u64)
        let left ← if next = 0#u64 then do
            let (held, back) ← (EntriesMut).as_mut before.entries
            let new ← sockets.tcp.forget_rooms held
            ok (back new)
          else ok before.entries
        ok (left, next, false)
      else ok (before.entries, before.epoch, before.room_given)) = ok (entries, epoch, mark)) :
    RoomsEnded tcp before entries epoch mark := by
  cases room : before.room_given with
  | false =>
    simp only [room, Bool.false_eq_true, ↓reduceIte] at ran
    cases Library.ok_inj ran
    exact ⟨by simp [room], rfl, by simp [room]⟩
  | true =>
    simp only [room, ↓reduceIte, lift, Std.bind_ok] at ran
    obtain ⟨left, ended, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    refine ⟨by simp [room], rfl, ?_⟩
    split at ended
    · rename_i zero
      obtain ⟨⟨held, back⟩, lent, ended⟩ := Library.bind_ok_inv ended
      obtain ⟨new, forgot, ended⟩ := Library.bind_ok_inv ended
      obtain ⟨_, forgot', same⟩ := forget_rooms_spec held
      obtain rfl := Library.ok_inj (forgot'.symm.trans forgot)
      rw [ite_eq_left ⟨room, zero⟩]
      exact ⟨held, back, _, lent, same, (Library.ok_inj ended).symm⟩
    · rename_i more
      rw [ite_eq_right fun zero => more zero.2]
      exact (Library.ok_inj ended).symm

end StackEffect
