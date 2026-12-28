import StackProofs.Top.Glue.PollPublicTcpSplitSendState
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Lemmas.Data.Send.SendRoomWrite

/-! # The octets of a split send, where they lie

The free room of a send buffer is the part of its storage past the octets held.
`tcpTail` reads it. The caller's octets lie there after the loan, held by no
count. `send_written` raises the count over the octets that lie there then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringSlice ringBytes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}

/-- The `count` octets of storage past the ones `r` holds, in the order they would
be sent: to the end of the storage, then from its start. -/
def tcpTail (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Nat) : List U8 :=
  ringSlice (law.view r.storage).val (r.start.val + r.len.val) count

/-- The `count` octets a `send_written` counts: the ones that lie in the free room, and zeros where the room
is shorter, which the layer then refuses. -/
def tcpWrittenOctets (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Usize) : Slice U8 :=
  Slice.from ((tcpTail law r ((law.view r.storage).length - r.len.val) ++ List.replicate count.val 0#u8).take count.val)
    (by rw [List.length_take]; scalar_tac)

/-- How many octets the first run of the free room has: to the end of the room or
of the storage. -/
def tcpFirstRun (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) : Nat :=
  min ((law.view r.storage).length - r.len.val)
    ((law.view r.storage).length - (r.start.val + r.len.val) % (law.view r.storage).length)

/-- `after` is `before` with `written` in the first run of its free room: the octets
held, their place and their count are the same, and so is every octet of storage
outside the run. -/
structure TcpRoomFilled (law : PoolProofs.Lawful bR bM) (before after : ring.Ring B) (written : Slice U8) :
    Prop where
  ring : after = { before with storage := after.storage }
  size : (law.view after.storage).length = (law.view before.storage).length
  held : ringBytes law after = ringBytes law before
  tail : tcpTail law after written.length = written.val
  outside : ∀ p, p < (law.view before.storage).length →
    ¬ ((before.start.val + before.len.val) % (law.view before.storage).length ≤ p ∧
      p < (before.start.val + before.len.val) % (law.view before.storage).length + written.length) →
    (law.view after.storage).val[p]? = (law.view before.storage).val[p]?

variable {TM G C O : Type} {mem : memory.Memory TM B G C O}
local notation "Host" => Tcp TM B G C O
local notation "RowsOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The host after the loan: the one connection's send buffer is filled, and every
other row, and every other field of the host, is as it was. -/
structure TcpHostRoomFilled (laws : TcpStorageLaws mem) (before after : Host) (slot : Usize)
    (written : Slice U8) : Prop where
  host : after = { before with rows := after.rows }
  rows : (RowsOps).count after.rows = (RowsOps).count before.rows
  other : ∀ i, i ≠ slot → (RowsOps).row after.rows i = (RowsOps).row before.rows i
  row : ∃ conn sendBuffer, (RowsOps).row before.rows slot = ok (some conn) ∧
    (RowsOps).row after.rows slot = ok (some { conn with send_buffer := sendBuffer }) ∧
    TcpRoomFilled (bufLaw laws) conn.send_buffer sendBuffer written

/-- The row after a taken SEND of `count` octets at the moment `now` is the one TCP's SEND leaves
(`TcpEffect.plainRow`): no storage changes, and the count goes over the octets that lie past the held ones. -/
structure TcpConnTaken (laws : TcpStorageLaws mem) (before after : conn.Conn B G) (now : U64)
    (count : Usize) : Prop where
  conn : after = TcpEffect.plainRow { before with now := if now > before.now then now else before.now } count
    { before.send_buffer with len := after.send_buffer.len }
  room : count.val ≤ ((bufLaw laws).view before.send_buffer.storage).length - before.send_buffer.len.val
  len : after.send_buffer.len.val = before.send_buffer.len.val + count.val
  accepted : ringBytes (bufLaw laws) after.send_buffer =
    ringBytes (bufLaw laws) before.send_buffer ++ tcpTail (bufLaw laws) before.send_buffer count.val

/-- The host after the layer answered a SEND on the row `slot`: its clock is moved on
to `now`, the one row is written, and nothing else changes. A refused SEND changes
only the moment the row keeps. -/
structure TcpHostSendWritten (laws : TcpStorageLaws mem) (before after : Host) (now : U64) (slot : Usize)
    (count : Usize) (said : fictionet_interface_streams.tcp.TcpHostAnswer) : Prop where
  host : after = { before with
    text_untimed := after.text_untimed, clock := TcpLayerStepClock.effNow before now, rows := after.rows }
  rows : (RowsOps).count after.rows = (RowsOps).count before.rows
  other : ∀ i, i ≠ slot → (RowsOps).row after.rows i = (RowsOps).row before.rows i
  row : ∃ conn conn', (RowsOps).row before.rows slot = ok (some conn) ∧
    (RowsOps).row after.rows slot = ok (some conn') ∧
    ((said = .Taken ∧ TcpConnTaken laws conn conn' (TcpLayerStepClock.effNow before now) count) ∨
      ((∃ e, said = .Refused e) ∧
        conn' = { conn with now := if TcpLayerStepClock.effNow before now > conn.now
                                   then TcpLayerStepClock.effNow before now else conn.now }))

end StackGlue.Poll
