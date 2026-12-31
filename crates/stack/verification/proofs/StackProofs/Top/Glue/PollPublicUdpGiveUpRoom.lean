import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect

/-! # `give_up_room` empties the reservation of one entry, and writes nothing else -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {handle : sockets.UdpHandle}
  {answer : core.result.Result Unit sockets.InvalidHandle}

/-- What `give_up_room` leaves: for a refused handle the table as it was, else the entry without a reservation, whether
it had one or not. -/
inductive UdpRoomGivenUp (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (handle : sockets.UdpHandle) : core.result.Result Unit sockets.InvalidHandle → Prop
  | refused (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) (same : after = before) :
      UdpRoomGivenUp udp before after handle (.Err ())
  | gone {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
      (written : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (rest : after = { before with entries := after.entries }) : UdpRoomGivenUp udp before after handle (.Ok ())

theorem udpSockets_give_up_room_call (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    (ran : sockets.udp_calls.UdpSockets.give_up_room udp before handle = ok (answer, after)) :
    UdpRoomGivenUp udp before after handle answer := by
  unfold sockets.udp_calls.UdpSockets.give_up_room at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact .refused lookup rfl
  | Ok slot =>
    obtain ⟨entries, back, read, access, keep⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of read lookup
    obtain ⟨_, read', here⟩ := selected.read
    obtain rfl := Library.ok_inj (read.symm.trans read')
    have here' : entries[slot]? = some entry := here
    simp only [core.result.Result.Insts.CoreOpsTry.branch, access, core.slice.Slice.get_mut, Std.bind_ok,
      uncurry_apply_pair, here'] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .gone selected (udpSplitEntryWritten_of_back read keep here _) rfl

/-- Every other field of the table stays, the sockets with their queues among them. -/
theorem UdpRoomGivenUp.rest {before after : UdpSocks} (call : UdpRoomGivenUp udp before after handle answer) :
    after = { before with entries := after.entries } := by
  cases call with
  | refused _ same => rw [same]
  | gone _ _ rest => exact rest

theorem UdpRoomGivenUp.effect {before after : UdpSocks} {capacity : Usize}
    (call : UdpRoomGivenUp udp before after handle answer)
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (gives : sockets.UdpHandle → Prop) : UdpCallEffect udp before after capacity False (handle = ·) gives := by
  cases call with
  | refused lookup same =>
    refine .steady (.of_eq same) fun h is _ _ _ _ live => ?_
    subst is
    exact live.not_refused lookup
  | gone selected written rest =>
    have named := selected.named table minted
    have wrote : UdpSlotWritten udp _ _ _ before after := ⟨written, fun _ _ => by rw [rest]⟩
    exact .ended selected wrote (wrote.occupied table (by rw [rest]) (by rw [rest]) (by rw [rest]) (by rw [rest])
      named rfl rfl rfl) (by simp [udpEntryReserved, sockets.udp.Pending.NONE])
      (fun _ is => is.symm) (wrote.bare named) rfl

#print axioms udpSockets_give_up_room_call
#print axioms UdpRoomGivenUp.effect

end StackGlue.Poll
