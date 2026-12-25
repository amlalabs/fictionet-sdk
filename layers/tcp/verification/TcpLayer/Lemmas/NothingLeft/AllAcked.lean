import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean

/-! # The row of a connection with nothing in flight

The log says that all sent is acknowledged. Then so does the row, and what the log has queued is what the row's
buffer holds. With text queued, or with its FIN unsent, the row is not in TIME-WAIT. After CLOSE, a FIN not sent is
queued (`fin_queued`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem all_acked (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (acked : (sndState inc.agreed inc.proto).synAcked = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt) :
    row.send.iss.val < row.send.una.val ∧ row.send.una = row.send.max ∧
      queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
  have same := active.2.2.2
  have wf := (rows.slot_wf i row active.1).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have sent : row.send.iss.val < row.send.max.val := by
    by_contra unsent
    have none_ := (same.unsent_syn_no_syns four (by omega)).1
    rw [sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto none_] at acked
    cases acked
  obtain ⟨-, una, nxt, past, -⟩ := same.snd_sync four sent
  rw [acked] at past
  have past := of_decide_eq_true past.symm
  have all : row.send.una = row.send.max := by
    have bound := wf.send_room.1
    rw [una, nxt, TcpLayerArrive.ofNat32_eq] at idle
    exact UScalar.eq_of_val_eq (by omega)
  refine ⟨past, all, ?_⟩
  have split_ := same.written_eq four
  have start : textStart row = row.send.max.val := by unfold textStart; rw [all] at past ⊢; omega
  unfold queued
  rw [start, max_self] at split_
  omega

theorem fin_queued (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (asked : (entries inc.log).any Entry.closeCall = true) (noFin : ourFinSeq inc.proto = none) :
    row.send.fin = .Queued := by
  have same := active.2.2.2
  cases state : row.send.fin with
  | None => exact absurd state ((same.fin_called_iff four).mpr asked)
  | Queued => rfl
  | Sent at_ => rw [(same.fin_sent_iff four).1 at_ state] at noFin; cases noFin

theorem not_timeWait_of_text (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) (notBefore : NotBeforeInv deviceMtu mem laws s own l)
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (some_ : 0 < row.send_buffer.len.val) :
    row.state ≠ .TimeWait := fun waits => by
  rw [(TcpLayerTopCloseArriveCommon.timeWait_send_clean reads rows notBefore active waits).2.2.1] at some_
  exact absurd some_ (by decide)

theorem not_timeWait_of_no_fin (active : ActiveRowInc deviceMtu mem laws s own l i row inc)
    (four : HasFourTuple row.state) (noFin : ourFinSeq inc.proto = none) : row.state ≠ .TimeWait := fun waits => by
  have over := (active.2.2.2.state_sync four).2.2.2
  rw [waits] at over
  unfold ourFinAcked at over
  rw [noFin] at over
  cases over

end TcpLayerNothingLeft
