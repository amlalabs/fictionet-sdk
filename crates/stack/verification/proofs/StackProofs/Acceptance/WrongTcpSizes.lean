import StackProofs.Acceptance.Tells

/-! # Memory of another size than the program asked for

Each TCP socket has the memory it was opened with. Refused are

* a stack that opens a socket on memory of another size than the one asked for (`other_memory_refuted`);
* a stack that turns down every opening though its storage refused nothing (`refuses_every_tcp_opening_refuted`);
* a stack that changes the memory of a socket the program has (`memory_taken_away_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (memoryPlaces)
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r more : Records} {g g' : Program}

/-- TCP's record has other memory for the new socket than what the program asked for. -/
theorem other_memory_refuted {step : Step} {h : sockets.TcpHandle} {buffers : sockets.layout.TcpBuffers}
    {places : sockets.layout.TcpPlaces} (atOpen : s.tcpAtOpen = true) (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
    (call : step.call = .tcpAdd buffers (.Ok h)) (other : g'.memory s (r.and more) h ≠ memoryPlaces places) : ¬ Tells o s r more g g' step := by
  rintro ⟨⟨tcp, -⟩, -, has, -⟩
  rw [call] at tcp
  obtain ⟨-, -, -, -, _, given, rfl⟩ := tcp
  rw [TcpMemoryAt, ite_eq_left atOpen] at given
  obtain ⟨_, again, rfl⟩ := given
  cases Library.ok_inj (asked.symm.trans again)
  exact other ((has h List.mem_cons_self).trans (by simp [put]))

/-- The storage refused nothing, a handle can name one place more, and a socket can have the buffers asked for: then the
socket is opened. -/
theorem refuses_every_tcp_opening_refuted {step : Step} {calls : List UserCall} {e : sockets.Full} {buffers : sockets.layout.TcpBuffers}
    (atOpen : s.tcpAtOpen = true) (gave : ∀ what, ¬ step.denied what) (few : tcpPlacesNow s r ≤ U32.max)
    (receive : buffers.receive_bytes.val ≤ Usize.max / 2) (send : buffers.send_bytes.val ≤ Usize.max / 2) :
    ¬ TellsTcp o s r step calls g g' (.tcpAdd buffers (.Err e)) := by
  rintro ⟨-, -, ⟨-, stays⟩ | ⟨-, _, -, no⟩ | no⟩
  · exact (stays atOpen).elim (gave _) few.not_gt
  · exact gave _ no
  · exact no.elim receive.not_gt send.not_gt

/-- A call that opens nothing puts no memory in the place of a socket the program has. -/
theorem memory_taken_away_refuted {log : List TcpLayerTopJoin.TcpSettleEv} {e : TcpLayerTopJoin.TcpSettleEv}
    {call : ProgramCall} {h : sockets.TcpHandle} {memory : RowPlaces} (keeps : h ∈ g'.tcps) (opens : g'.tcpRows = g.tcpRows)
    (member : e ∈ log) (fitted : e.fitted h.row.val = some memory) : ¬ TellsMemory s log g g' call := by
  intro tells
  obtain ⟨-, ⟨-, none_⟩ | ⟨⟨given, rows, new, there, -⟩, -⟩⟩ := tells e member _ _ fitted
  · exact none_ h keeps rfl
  · rw [List.self_eq_append_left.mp (opens.symm.trans rows)] at there
    cases there

end StackAccept
