import StackProofs.Top.Accept.TellsUdpCalls
import StackProofs.Top.Accept.UdpPlaceTaken

/-! # `Tells`: `add_udp` that found no place

`add_udp` refuses only when every place is taken: by a socket the program has, by datagrams that a closed socket left
to be sent, or because the place was given out as often as a handle can count. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

theorem tellsCall_addUdp_refused (e : sockets.Full) (now : p.Sockets)
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (.Err e, now)) :
    TellsCall o s (PublicCall.addUdp (p := p) (before := before) (.Err e) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} addressing _ stands saw _ _ read => ?_
  obtain ⟨_, ⟨_, counted, rfl⟩, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  obtain ⟨_, add, room, -⟩ := socketSet_add_udp_native_exact p.storage.udpLayer.rows p.storage.udpEntries
    p.storage.udpGrow stands.reached.udp.carrier.table ran
  cases Library.ok_inj (counted.symm.trans room.rowCount)
  cases add with
  | full scan =>
  rw [ite_eq_left rfl] at read ⊢
  obtain rfl := no_items read rfl
  change ∃ told, TellsUdp s (r.and {}) addressing _ [] [] g told _
  rw [Records.and_nothing]
  exact ⟨g, rfl, rfl, rfl, stands.no_udp_place scan⟩

#print axioms tellsCall_addUdp_refused

end StackAccept
