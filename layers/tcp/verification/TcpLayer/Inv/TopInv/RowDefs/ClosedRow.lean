import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef

/-! # What a CLOSED row keeps of the connection that ended on it

`Conn::receive_refusal` and `Conn::receive_end` (user.rs) answer a RECEIVE in CLOSED from
three places of the row: the unread octets, `recv.fin` and `ended`. `ClosedRowHeld` says
what they are in the connection's log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The end `ended` names, as the specification writes it. -/
def endError : user.CallError → Option CallError
  | .ConnectionReset => some .connectionReset
  | .ConnectionRefused => some .connectionRefused
  | .ConnectionTimedOut => some .connectionTimedOut
  | _ => none

/-- What the log of a connection that ended still takes: reports owed before the end, and the
answers of RECEIVE. Every other call on it is refused at the host. -/
def entryAfterEnd : Entry Msg → Bool
  | .report .. | .user _ (.receive _) | .refused _ (.receive _) _ => true
  | _ => false

/-- `es` has a protocol event, and after its last one only entries of a connection that ended. -/
def LastEvent (es : List (Entry Msg)) : Prop :=
  ∃ before last after, es = before ++ last :: after ∧ last.event?.isSome = true ∧
    after.all entryAfterEnd = true

/-- What a CLOSED row keeps while its application still holds the connection: the octets
acknowledged and not yet given, whether the peer's FIN was taken, and why the connection
ended. -/
structure ClosedRowHeld {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  /-- Every octet acknowledged was given or is unread. -/
  octets : rcvdData inc.agreed inc.proto =
    (receivedStream (entries inc.log)).length + row.recv_buffer.len.val
  /-- The unread octets are the peer's, at their places in the stream. -/
  bytes : ∀ k, k < row.recv_buffer.len.val →
    let at_ := (receivedStream (entries inc.log)).length + k
    let b := ringByteAt lwB row.recv_buffer k
    (peerOctets inc.agreed inc.proto)[at_]? = some (some b) ∧
      (at_, b) ∈ acceptedBytes inc.agreed inc.proto
  /-- `recv.fin` is the peer's FIN. -/
  fin : (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin
  /-- `ended` is how the connection ended. With none and no FIN of the peer, it did not end
  by a reset, a refusal or a timeout. -/
  why : match row.incarnation.ended with
    | some e => ∃ e', endError e = some e' ∧ endsWith inc.agreed inc.proto e' = true
    | none => row.recv.fin = false → ∀ e, e.isEnd = true → endsWith inc.agreed inc.proto e = false
  /-- "Reset" is said only of a connection whose SYN was acknowledged; before that it is "refused". -/
  reset : row.incarnation.ended = some .ConnectionReset → (sndState inc.agreed inc.proto).synAcked = true
  /-- Every RECEIVE told an end was told this one. -/
  told : ∀ t d e, Entry.refused t (.receive d) e ∈ entries inc.log → e.isEnd = true →
    row.incarnation.ended.bind endError = some e
  /-- After the end the log has reports and the answers of RECEIVE. -/
  after_end : ∀ before after, entries inc.log = before ++ after → ended (proj before) = true →
    ∀ x ∈ after, entryAfterEnd x = true

/-- The clause for a CLOSED row and the last connection log of its name. The application
holds the connection, and the row keeps what is left of it (`held`); or the application gave
it up, and the row, unless it is released, keeps nothing (`dropped`). -/
structure ClosedRowOk {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  held : heldAfterEnd (entries inc.log) = true → row.orphaned = false → ClosedRowHeld lwB row inc
  dropped : heldAfterEnd (entries inc.log) = false → row.orphaned = false →
    row.recv_buffer.len = 0#usize ∧ row.recv.fin = false ∧ row.incarnation.ended = none

end TcpLayerTopInv
