import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Lemmas.OwnedSocketSetNew
import TcpLayer.Top.Calls.NewCountInstalled

/-! # The TCP table of a fresh network has the places the settings say

`MadeAsAsked.tcpPlaces` counts the row arena `Tcp::new` was given. The table of a fresh network has that
many rows of TCP's own, and that many entries: `SocketSet::new` takes only entries that match the rows,
and only as many rows as a handle can name.
Nothing is assumed. Not a clause of the whole-stack statement: the start of the table-length part of `ProgramOf`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

theorem tcpPlaces_at_start {o : Offsets} {start : PublicNetStart p state} {s : Settings}
    (asked : MadeAsAsked o start s) :
    (∃ n, sockets.tcp.TcpSockets.rows p.tcp state.sockets.tcp = ok n ∧ n.val = s.tcpPlaces) ∧
      (∃ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok es ∧
        es.length = s.tcpPlaces) ∧
      s.tcpPlaces ≤ U32.max := by
  obtain ⟨n, counted, places, _⟩ := asked.tcpPlaces
  obtain ⟨n', counted', kept, _⟩ :=
    TcpTop.new_rows_count_installed p.storage.tcpLayer.rows start.tcpNew start.installed
  obtain rfl := Library.ok_inj (counted.symm.trans counted')
  obtain ⟨_, _, tcp2, _, top, _, _, _, _, _, tcpMatch, _, topRan, width, _, _, _, _, _, eq⟩ :=
    StackEffect.socketSet_new_ok_iff.mp start.socketsNew
  have table : state.sockets.tcp = tcp2 := by rw [eq]
  obtain ⟨entries, rows, read, ran, size, _⟩ := StackEffect.tcpSockets_entries_match_true p.storage.tcpEntries tcpMatch
  have host : tcp2.host = start.tcpHost := by
    rw [← table]
    exact (socket_set_new_fields start.socketsNew).tcpHostEq
  have same : rows = n := by
    have ran' := ran
    rw [StackEffect.tcpSockets_rows_eq, host] at ran'
    exact Library.ok_inj (ran'.symm.trans kept)
  subst same
  obtain rfl := Library.ok_inj (topRan.symm.trans ran)
  obtain ⟨fits, answered, wide⟩ := StackEffect.row_u32_answers top
  obtain rfl := Library.ok_inj (answered.symm.trans width)
  rw [table]
  exact ⟨⟨top, ran, places.symm⟩, ⟨entries, read, size.trans places.symm⟩, by rw [places]; exact wide.mp rfl⟩

#print axioms tcpPlaces_at_start

end StackAccept
