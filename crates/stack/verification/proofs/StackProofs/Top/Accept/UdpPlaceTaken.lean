import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.UdpWaiting
import StackProofs.Top.Glue.PollPublicUdpAddFull
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # The places for UDP sockets, by the records

There are as many as rows (`udpPlacesNow_eq`), and a row that `add_udp` passed over is a place that the text calls
taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p}

theorem udpPlacesNow_eq (records : RecordsOf n m r) (holds : StackAcceptJoin.HoldsSettings s m) :
    udpPlacesNow s r = m.udpRows.val := by
  rw [holds.udpRows, udpPlacesNow, Records.udpMade, records.udpRun]

theorem StandsWith.udp_place_taken (stands : StandsWith o s n before m g r) {row : U32}
    (taken : UdpSlotTaken p.udp before.sockets.udp (UScalar.cast .Usize row)) : UdpPlaceTaken r g row := by
  obtain ⟨entries, entry, read, found, why⟩ := taken
  have at_ : UdpEntryAt before.sockets row entry := ⟨entries, read, by
    rw [slice_getElem?_eq_val, handleRow_val] at found; exact found⟩
  rcases why with named | ⟨socket, there, waits⟩ | spent
  · obtain ⟨_, read', length, -, facts⟩ := stands.reached.udp.carrier.table.backing
    cases Library.ok_inj (read.symm.trans read')
    have fact := facts _ entry (length ▸ (List.getElem?_eq_some_iff.mp found).1) found
    rw [named] at fact
    exact .inl ⟨⟨entry.tag, row⟩, (stands.program.udps _).mpr ⟨entry, fact.2.2, at_, rfl⟩, rfl⟩
  · obtain ⟨_, _, _, _, tx⟩ := stands.reached.udpQueuesRead _ _ there
    have many := waiting_length stands.reached stands.records stands.unowed there tx
    refine .inr (.inl ⟨_, handleRow_val row, fun none_ => ?_⟩)
    rw [none_] at many
    exact (Nat.ne_of_gt waits) many
  · refine .inr (.inr ?_)
    rw [← stands.program.udpRows row entry at_]
    exact u32_max_val ▸ Nat.le_of_not_lt spent

/-- A scan from the first row that found none passed over every place. -/
theorem StandsWith.no_udp_place (stands : StandsWith o s n before m g r) {searched : p.UdpTable}
    (scan : UdpAddScan p.udp m.udpRows before.sockets.udp 0#usize (.Err ()) searched) : NoUdpPlace s r g := fun row inside =>
  stands.udp_place_taken <| scan.full p.storage.udpLayer.rows p.storage.udpEntries rfl (row := row)
    (show (UScalar.cast .Usize row : Usize).val < _ by
      rw [handleRow_val, ← udpPlacesNow_eq stands.records stands.holds]; exact inside) (Nat.zero_le _)

end StackAccept
