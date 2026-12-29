import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.StandsSameState
import StackProofs.Top.Accept.TellsUdpCalls
import StackProofs.Top.Accept.UdpWaiting
import StackProofs.Top.Glue.PollPublicUdpAddFull
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # `Tells`: `add_udp` that found no place

`add_udp` refuses only when every place is taken: by a socket the program has, by datagrams that a closed socket left
to be sent, or because the place was given out as often as a handle can count. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p}

theorem noUdpPlace_of_refused (stands : StandsWith o s n before m g r) {e : sockets.Full} {now : p.Sockets}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (.Err e, now)) : NoUdpPlace s r g := by
  intro row inside
  have ⟨rows, entriesLaw⟩ := And.intro p.storage.udpLayer.rows p.storage.udpEntries
  have table := stands.reached.udp.carrier.table
  obtain ⟨scan, -⟩ := socketSet_add_udp_layer_frame rows entriesLaw table ran
  obtain ⟨entries, entry, read, found, why⟩ := scan.full rows entriesLaw rfl (row := row)
    (show (UScalar.cast .Usize row : Usize).val < _ by rw [handleRow_val, ← stands.holds.udpPlaces]; exact inside)
    (Nat.zero_le _)
  have at_ : UdpEntryAt before.sockets row entry := ⟨entries, read, by
    rw [slice_getElem?_eq_val, handleRow_val] at found; exact found⟩
  rcases why with named | ⟨socket, there, waits⟩ | spent
  · obtain ⟨_, read', length, -, facts⟩ := table.backing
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

theorem tellsCall_addUdp_refused (e : sockets.Full) (now : p.Sockets)
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (.Err e, now)) :
    TellsCall o s (PublicCall.addUdp (p := p) (before := before) (.Err e) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} addressing _ stands saw _ _ read => ?_
  obtain ⟨_, rfl, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  obtain rfl := no_items read rfl
  change ∃ told, TellsUdp s (r.and {}) addressing _ [] [] g told _
  rw [Records.and_nothing]
  exact ⟨g, rfl, rfl, rfl, noUdpPlace_of_refused stands ran⟩

#print axioms noUdpPlace_of_refused
#print axioms tellsCall_addUdp_refused

end StackAccept
