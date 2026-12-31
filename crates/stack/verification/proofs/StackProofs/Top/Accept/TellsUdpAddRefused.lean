import StackProofs.Top.Accept.TellsUdpCalls
import StackProofs.Top.Accept.UdpPlaceTaken

/-! # `Tells`: `add_udp` that found no place

`add_udp` refuses for a reason that `NoUdpPlace` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem tellsCall_addUdp_refused {buffers : sockets.layout.UdpBuffers} (e : sockets.Full) (now : p.Sockets)
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (.Err e, now)) :
    TellsCall o s (PublicCall.addUdp (p := p) (before := before) buffers (.Err e) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items step} stands saw valid reached shown read => ?_
  obtain ⟨_, ⟨run, _, _, counted, refits, rfl⟩, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  obtain rfl := items_of_ran read
  have table := reached.udp.carrier.table.rowCount
  exact ⟨g, rfl, udpCalls_refit_items refits.isRefit, rfl, shown.denied ▸ stands.no_udp_place ran table
    (udpPlacesNow_eq reached (stands.records.step valid read) (stands.holds.follows valid.follows))
    (by simp [recordsSeen, acceptedIn]) (by simp [recordsSeen, UdpRecord.seen, udpRan_seen_others])⟩

#print axioms tellsCall_addUdp_refused

end StackAccept
