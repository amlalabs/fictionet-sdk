import NetProofs.Acceptance.OpenCalls
import StackProofs.Effect.AddTcp
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpRowMemory
import StackProofs.Top.Accept.TcpRowsFilled
import StackProofs.Top.Glue.PollTcpPlaceSizes
import StackProofs.Top.Glue.PollTcpRowGiven

/-! # The row that a new TCP socket takes, and its memory

`TcpSuits`, `TcpPicked` and `TcpHas`, of what the stack's `add_tcp` answers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {m : PublicModel p} {buffers : TcpBuffers}

section
variable (reached : PublicReached p (stateOf n dev) m)
include reached

/-- A row that suits is one the walk for a free row can take. -/
theorem TcpSuits.row (seated : TcpSeated p.tcp n.sockets.tcp) {row : Nat} (suits : TcpSuits n buffers row) :
    ∃ i : Usize, i.val = row ∧ TcpRowSuits p.tcp n.sockets.tcp ⟨buffers.receive_bytes, buffers.send_bytes⟩ i := by
  obtain ⟨entries, e, read, held, free, more, -, receive, send⟩ := suits
  have inside := (List.getElem?_eq_some_iff.mp held).1
  have most := entries.property
  obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = row := ⟨.ofNatCore row (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
  exact ⟨i, rfl, reached.tcp_row_suits seated read ((slice_getElem?_eq_val _ _).trans held) free more receive send⟩

/-- Where the memory is there from the start, the walk takes no other. -/
theorem TcpSuits.of_row (seated : TcpSeated p.tcp n.sockets.tcp) (filled : TcpRowsFilled p n.sockets.tcp)
    (keeps : p.tcp.AT_OPEN = ok false) {i : Usize}
    (suits : TcpRowSuits p.tcp n.sockets.tcp ⟨buffers.receive_bytes, buffers.send_bytes⟩ i) : TcpSuits n buffers i.val := by
  obtain ⟨entries, _, read, -⟩ := p.storage.tcpEntries n.sockets.tcp.entries
  obtain ⟨_, again, whether⟩ := tcpSockets_free_iff (at_ := i) read
  obtain ⟨e, here, free, more⟩ := whether.mp (Library.ok_inj (again.symm.trans suits.free))
  obtain ⟨row, slot⟩ := seated.row entries read i e here
  obtain ⟨_, sizes, receive, send, -⟩ := suits.holds
  cases Library.ok_inj ((reached.tcp_place_sizes seated read here).1.symm.trans sizes)
  exact ⟨entries, e, read, (slice_getElem?_eq_val _ _).symm.trans here, free, more, filled keeps i row slot, receive, send⟩

/-- `add_tcp` gives the socket a row with the memory asked for. Where the memory is there from the start, it is the
smallest that is free and large enough. -/
theorem add_tcp_picks (kept : PublicTcpTableKept p n.sockets.tcp) (filled : TcpRowsFilled p n.sockets.tcp)
    {h : sockets.TcpHandle} {next : p.Sockets}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets buffers = ok (.Ok h, next)) :
    TcpPicked n buffers [h.row.val] ∧ TcpHas (withSockets n next) h.row.val buffers := by
  have sized := kept.seated.sized
  obtain ⟨larger, fitted, looked, is, -⟩ := add_tcp_taken p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨_, grown, given, -⟩ := looked.took p.storage.tcpLayer p.storage.tcpMemory sized
  have rows : next.tcp.host.rows = fitted.host.rows := congrArg (·.tcp.host.rows) is
  unfold TcpHas tcpMemoryOf
  rw [show (withSockets n next).sockets.tcp.host.rows = _ from rows, ← handleRow_val h.row]
  by_cases gives : p.tcp.AT_OPEN = ok true
  · obtain ⟨_, asked, has⟩ := given.memory (reached.tcpLive.grown grown)
      (kept.toTcpRowsNumbered.grown p.storage.tcpLayer p.storage.tcpEntries grown) gives
    refine ⟨fun keeps => (nomatch Library.ok_inj (gives.symm.trans keeps)), fun _ => ⟨_, asked, has⟩, ?_⟩
    obtain ⟨_, _, again, -⟩ := tcpPlaces_at_open buffers
    cases Library.ok_inj (asked.symm.trans again)
    rw [has]
    exact ⟨le_rfl, le_rfl⟩
  generalize some_ : some (UScalar.cast .Usize h.row) = found at looked
  cases looked with
  | free opens | full opens | made opens => exact (gives opens).elim
  | kept keeps free =>
    subst some_
    obtain ⟨entries, _, read, -⟩ := p.storage.tcpEntries n.sockets.tcp.entries
    obtain ⟨_, _, counted, -⟩ := sized
    obtain ⟨_, again, picked⟩ := tcpSockets_free_row_spec p.storage.tcpLayer ((tcpSockets_rows_eq _).trans counted) read
      ⟨buffers.receive_bytes, buffers.send_bytes⟩
    cases Library.ok_inj (free.symm.trans again)
    have suits := TcpSuits.of_row reached kept.seated filled keeps picked.toTcpRowSuits
    have sizes {i : Usize} (suits : TcpSuits n buffers i.val) : sockets.tcp.TcpSockets.buffer_sizes p.tcp n.sockets.tcp i =
        ok ⟨(tcpMemoryOf n i.val).receive_bytes, (tcpMemoryOf n i.val).send_bytes⟩ := by
      obtain ⟨_, _, read, held, -⟩ := suits
      exact (reached.tcp_place_sizes kept.seated read ((slice_getElem?_eq_val _ _).trans held)).1
    refine ⟨fun _ row is => ?_, fun opens => (gives opens).elim, suits.choose_spec.choose_spec.2.2.2.2.2⟩
    cases List.mem_singleton.mp is
    refine ⟨suits, fun other there away => ?_⟩
    obtain ⟨i, rfl, row⟩ := there.row reached kept.seated
    exact (picked.first row (sizes suits) (sizes there)).imp_right fun ⟨same, before⟩ =>
      ⟨same, before.lt_of_ne fun eq => away (List.mem_singleton.mpr eq.symm)⟩

end

/-- A socket on a row whose memory stayed has what it had. -/
theorem TcpHas.kept {left : NetOf p} {row : Nat} (has : TcpHas n row buffers)
    (same : tcpMemoryOf left row = tcpMemoryOf n row) : TcpHas left row buffers := by
  unfold TcpHas
  rw [same]
  exact has

end NetAccept
