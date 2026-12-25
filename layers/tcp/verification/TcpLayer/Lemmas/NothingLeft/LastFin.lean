import TcpLayer.Lemmas.NothingLeft.AllAcked
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.Row.Edge.Inside

/-! # A connection with only its FIN to send

With nothing in flight, its text gone and CLOSE called, the row holds a FIN after no text.
`DueInv.fin_queued_ready` then has the row owe it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}

/-- The row of a connection with nothing in flight, its text gone and CLOSE called owes the FIN, unless its
window takes no octet or it is held after an ECN-Echo. -/
theorem fin_owed (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (due : DueInv deviceMtu mem laws s own l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (acked : (sndState inc.agreed inc.proto).synAcked = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (noText : queued inc.agreed (entries inc.log) = 0)
    (asked : (entries inc.log).any Entry.closeCall = true) (noFin : ourFinSeq inc.proto = none)
    {base : UInt32} {window : Nat} (seen : peerAckWindow inc.agreed inc.proto = some (base, window))
    (room : 0 < window)
    (ahead : (maxOfferedEdge inc.agreed inc.proto).all (lt32 (sndState inc.agreed inc.proto).una) = true)
    (noHold : row.ecn.timer_hold = false) :
    RowReadyOrDeferred row ∧ row.send.fin = .Queued ∧ row.send.una = row.send.max := by
  have same := active.2.2.2
  obtain ⟨past, all, held⟩ := all_acked rows active four acked idle
  obtain ⟨-, una, -⟩ := same.snd_sync four (all ▸ past)
  have fin : row.send.fin = .Queued := by
    cases state : row.send.fin with
    | None => exact absurd state ((same.fin_called_iff four).mpr asked)
    | Queued => rfl
    | Sent at_ => rw [(same.fin_sent_iff four).1 at_ state] at noFin; cases noFin
  have empty : row.send_buffer.len = 0#usize := UScalar.eq_of_val_eq (held.symm.trans noText)
  refine ⟨(due.fin_queued_ready i row inc active fin all empty noHold).resolve_right fun shut => ?_, fin, all⟩
  unfold peerAckWindow at seen
  obtain ⟨last, set_, is⟩ := Option.map_eq_some_iff.mp seen
  have wide : last.2.2 = window := congrArg Prod.snd is
  obtain ⟨_, best, behind⟩ := (same.edge_sync four (not_timeWait_of_no_fin active four noFin)).edge_of_shut set_
    (by rw [wide]; exact room) shut
  rw [best, Option.all_some, una] at ahead
  exact absurd (behind.symm.trans ahead) (by decide)

end TcpLayerNothingLeft
