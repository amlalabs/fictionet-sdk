import StackProofs.Top.Glue.PollTcpTableRanCloseEntries
import TcpLayer.Effect.Stream.CloseAt
import TcpLayer.Top.Answers.Host

/-! # What `close` asks of the host at the row of its handle

One CLOSE at the place of the row. At a CLOSED row `close` is refused, and so is the CLOSE. At a row that is not CLOSED
and not released the CLOSE is on the connection of the row (RFC 9293 3.10.4). The room the socket had is taken back
(`public_tcp_close_entries`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerStepClock (stepped stepped_eq step_clock_eq)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle}
  {answer : core.result.Result Unit sockets.tcp.CloseError} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {at_ : Usize} {row : conn.Conn B G}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `close` finds no row and changes nothing, or it finds one. -/
theorem tcp_close_row (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts')) :
    (answer = .Err .InvalidHandle ∧ ts' = ts ∧ sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) ∨
      ∃ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) := by
  cases StackEffect.close_to_run run with
  | stale row => exact .inl ⟨rfl, rfl, row⟩
  | gone row | taken row => exact .inr ⟨_, row⟩

/-- At `h`'s row `room := 0`; every other row, the clock and the count of polls are as they were. -/
theorem public_tcp_close_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts'))
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e → es'[at_]? = some { e with room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  cases StackEffect.close_to_run run with
  | stale row => cases Library.ok_inj (slot.symm.trans row)
  | gone row drop | taken row drop =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (slot.symm.trans row))
    exact (tcp_drop_room_entries entriesLaw drop read).2.2

private theorem close_at_row (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts'))
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_)) :
    ∃ res, stream.Tcp.close_at TcpMem ts.host ts.now at_ = ok (res, ts'.host) ∧
      (answer = .Err .InvalidState ∧ StackEffect.NoConnection res ∨
        answer = .Ok () ∧ ¬ StackEffect.NoConnection res) := by
  cases StackEffect.close_to_run run with
  | stale row => cases Library.ok_inj (slot.symm.trans row)
  | gone row drop close left =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (slot.symm.trans row))
    rw [tcp_drop_room_host drop, ((StackEffect.ClockKept.drop_room_leaves (.refl _)).of_run drop).1] at close
    exact ⟨_, close, .inl ⟨rfl, left⟩⟩
  | taken row drop close left =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (slot.symm.trans row))
    rw [tcp_drop_room_host drop, ((StackEffect.ClockKept.drop_room_leaves (.refl _)).of_run drop).1] at close
    exact ⟨_, close, .inr ⟨rfl, left⟩⟩

private theorem close_call (law : RowsLawful TcpRows) (named : tcpCloseCalls tcp ts h = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row)) :
    ∃ said host, calls = [(.inl (.Close (tcpPlaceName at_ (some row)), tcpNoOctets), .inl (said, []))] ∧
      Tcp.host_call TcpMem ts.host ts.now (.Close (tcpPlaceName at_ (some row))) = ok (said, host) := by
  simp only [tcpCloseCalls, slot, Std.bind_ok] at named
  obtain ⟨_, drop, named⟩ := Library.bind_ok_inv named
  obtain ⟨_, asked, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  rw [tcp_drop_room_host drop, ((StackEffect.ClockKept.drop_room_leaves (.refl _)).of_run drop).1] at asked
  obtain ⟨⟨_, _⟩, place, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨⟨said, host⟩, called, asked⟩ := Library.bind_ok_inv asked
  obtain rfl := Library.ok_inj asked
  obtain ⟨_, _, seen, lent⟩ := law.1 ts.host.rows at_
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (lent.symm.trans place)
  obtain rfl := Library.ok_inj (seen.symm.trans read)
  exact ⟨said, host, rfl, called⟩

private theorem row_lent (law : RowsLawful TcpRows) {host : Tcp TM B G C O} {now : U64}
    (read : layer.Rows.row TcpRows host.rows at_ = ok (some row)) :
    ∃ back, layer.Rows.row_mut TcpRows (stepped host now).rows at_ = ok (some row, back) := by
  obtain ⟨_, back, seen, lent⟩ := law.1 host.rows at_
  obtain rfl := Library.ok_inj (seen.symm.trans read)
  exact ⟨back, by rw [stepped_eq]; exact lent⟩

/-- `close` at a CLOSED row. -/
theorem public_tcp_close_closed (law : RowsLawful TcpRows)
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts')) (named : tcpCloseCalls tcp ts h = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row)) (closed : row.incarnation.state = .Closed) :
    answer = .Err .InvalidState ∧
      ∃ who, calls = [(.inl (.Close who, tcpNoOctets), .inl (.Refused .ConnectionDoesNotExist, []))] := by
  obtain ⟨_, close, outcome⟩ := close_at_row run slot
  obtain ⟨_, lent⟩ := row_lent law (now := ts.now) read
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (close.symm.trans (TcpEffect.close_at_closed _ _ _ _ lent closed))
  obtain ⟨_, _, rfl, called⟩ := close_call law named slot read
  have notNamed : ¬ TcpEffect.ownsName row (tcpPlaceName at_ (some row)).generation := by
    rintro ⟨same, -⟩
    simp only [tcpPlaceName, closed, tcpStateClosed, Bool.true_or, ↓reduceIte] at same
    split at same <;> simp_all
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, Std.bind_ok, uncurry_apply_pair, stepped_eq, tcpPlaceName_at] at called
  obtain rfl := (TcpLayerAnswers.close_answer law read called).1 notNamed
  exact ⟨(outcome.resolve_right fun is => is.2 trivial).1, _, rfl⟩

/-- `close` at a row that is not CLOSED and that the program holds. -/
theorem public_tcp_close_open (law : RowsLawful TcpRows)
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, ts')) (named : tcpCloseCalls tcp ts h = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (read : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row)) (open_ : row.incarnation.state ≠ .Closed)
    (owned : row.orphaned = false) :
    ∃ said, calls = [(.inl (.Close ⟨at_, row.generation⟩, tcpNoOctets), .inl (said, []))] ∧
      Tcp.host_call TcpMem ts.host ts.now (.Close ⟨at_, row.generation⟩) = ok (said, ts'.host) ∧
      (answer = .Ok () ∨ said = .Refused .ConnectionDoesNotExist) := by
  obtain ⟨res, close, outcome⟩ := close_at_row run slot
  obtain ⟨_, lent⟩ := row_lent law (now := ts.now) read
  have seated := TcpEffect.close_at_seated _ _ _ _ lent fun is => absurd is open_
  rw [close, Std.bind_ok, uncurry_apply_pair] at seated
  obtain ⟨_, _, rfl, called⟩ := close_call law named slot read
  have asked : tcpPlaceName at_ (some row) = ⟨at_, row.generation⟩ := by
    cases state : row.incarnation.state <;> simp_all [tcpPlaceName, tcpStateClosed]
  rw [asked] at called ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans seated)
  refine ⟨_, rfl, called, outcome.symm.imp And.left fun ⟨_, none_⟩ => ?_⟩
  unfold StackEffect.NoConnection at none_
  split at none_ <;> first | rfl | exact none_.elim

#print axioms tcp_close_row
#print axioms public_tcp_close_entries
#print axioms public_tcp_close_closed
#print axioms public_tcp_close_open

end StackGlue.Poll
