import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # `Tells`: `add_tcp`

The two arms of `TellsTcp` for `.tcpAdd`. A handle is given for a row the program holds no socket of,
one of the table's places, and the ledger gains it; `add_tcp` refuses only when every place is taken:
by a socket the program has, by a connection it gave up that is not over, or because the place was
given out as often as a handle can count.

Stated at a state where the ledger is true of the native state (`ProgramOf`) and the table's entries
in use have tags (`PublicTcpTableKept`). Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem tellsTcp_add_given (program : ProgramOf o s before g r) {h : sockets.TcpHandle} {next : p.Sockets}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok h, next))
    (r' : Records) (step : Step) :
    TellsTcp o s r' step [] g { g.withoutTcp h with tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows }
      (.tcpAdd (.Ok h)) := by
  obtain ⟨fresh, notHeld, places, -⟩ := TcpTableOf.added program ran
  exact ⟨rfl, fresh, notHeld, places, rfl⟩

theorem tellsTcp_add_refused (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp) {e : sockets.Full} {next : p.Sockets}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err e, next))
    (r' : Records) (step : Step) : TellsTcp o s r' step [] g g (.tcpAdd (.Err e)) := by
  refine ⟨rfl, rfl, fun row inside => ?_⟩
  obtain ⟨⟨n, rowsRan, count⟩, ⟨es, read, length⟩, small⟩ := program.tcpPlaces
  have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows p.tcp before.sockets.tcp = ok r → r.val ≤ U32.max := by
    intro r' ran'
    obtain rfl := Library.ok_inj (rowsRan.symm.trans ran')
    omega
  obtain ⟨rows, rowsRan', none_⟩ := socketSet_add_tcp_full_places p.storage.tcpEntries read rowsLe ran
  obtain rfl := Library.ok_inj (rowsRan.symm.trans rowsRan')
  have within : row.val < es.val.length := Nat.lt_of_lt_of_eq inside length.symm
  obtain ⟨entry, found⟩ : ∃ entry, es.val[row.val]? = some entry := ⟨_, List.getElem?_eq_getElem within⟩
  have at_ : TcpEntryAt before.sockets row entry := ⟨es, read, found⟩
  have taken := none_ (UScalar.cast .Usize row) entry (by rw [handleRow_val, count]; exact inside)
    (by
      have here : es.val[(UScalar.cast .Usize row : Usize).val]? = some entry := by rw [handleRow_val]; exact found
      exact here)
  cases state : entry.state with
  | Named =>
    have minted := table.tagged.tagged es read row.val entry found state
    exact .inl ⟨⟨entry.tag, row⟩, (program.tcps _).2 ⟨entry, minted, at_, rfl⟩, rfl⟩
  | Leaving => exact .inr (.inl ((program.leaving row entry at_ state).imp fun _ x => ⟨x.1, x.2.1⟩))
  | Free =>
    rcases taken with used | spent
    · exact absurd state used
    · refine .inr (.inr ?_)
      rw [← program.tcpRows row entry at_]
      have top : core.num.U32.MAX.val = U32.max := by simp [core.num.U32.MAX, U32.max, U32.numBits]; rfl
      have notBelow : ¬ entry.generation.val < core.num.U32.MAX.val := spent
      omega

#print axioms tellsTcp_add_given
#print axioms tellsTcp_add_refused

end StackAccept
