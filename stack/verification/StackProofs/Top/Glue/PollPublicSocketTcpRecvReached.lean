import StackProofs.Top.Glue.PollPublicSocketTcpRecvSlice
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax

/-! # What `recv_slice` gives in a reached state

No premise on the row: the relation of the host says that its buffer is well formed and
that a row with the peer's FIN is open to receive no more. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

/-- A row of a reached host that took the peer's FIN is in no state open to receive. -/
theorem tcp_reached_fin_shut {laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {mtu : U32}
    {host : Tcp TM B G C O} {log events}
    (reached : TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst laws config key
      cookieKey mtu host log events) {slot : Usize} {row : conn.Conn B G}
    (place : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      host.rows slot = ok (some row)) : row.incarnation.recv.fin = true → ¬ TcpReceiveOpen row := by
  intro fin opens
  obtain ⟨_, _, top, _⟩ := reached
  obtain ⟨cs, _, ⟨rows, records⟩, _, _⟩ := top.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have inside : slot.val < count.val := by
    by_contra past
    cases Library.ok_inj (place.symm.trans (laws.rows.2.2.1 _ _ slot counted (Nat.le_of_not_lt past)))
  have held : SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst host slot row := ⟨count, counted, inside, place⟩
  have four : HasFourTuple row.state := by
    rcases opens with state | state | state <;> simp [HasFourTuple, show row.state = _ from state]
  obtain ⟨inc, last, matched, _⟩ := (rows.connected held four).matched
  have none_ := TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin rows held matched
    ((records.records slot row held).last inc last).2.1.recv_fin_state opens
  rw [show row.incarnation.recv.fin = false from none_] at fin
  cases fin

/-- `recv_slice` on a connection of a reached host, in any state: exactly `min out.length unread`
octets, the next ones, and the row keeps the rest. -/
theorem tcpSockets_recv_slice_reached {laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {mtu : U32}
    {table next : sockets.tcp.TcpSockets TM TE B G C O} {log events}
    (reached : TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst laws config key
      cookieKey mtu { table.host with device_mtu := mtu } log events)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (answer, next, written)) :
    TcpLivePeekSlice (bufLaw laws) row out answer written ∧ TcpRestUnread tcp laws next slot row answer :=
  tcpSockets_recv_slice_live laws at_ (open_resolution_rows_ringWf reached at_.rowAt).2
    (tcp_reached_fin_shut reached at_.rowAt) run

#print axioms tcpSockets_recv_slice_reached

end StackGlue.Poll
