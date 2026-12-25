import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.OpensWithin
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import CoreProofs.Lemmas.RowsAgree

/-! # The host calls of one call on the TCP table

A call on the TCP table is, for the layer, a list of host calls with their answers.
`TcpHostRan` is that list, with the time the calls are made at. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle OpensWithin tcpHostApiWithSettleOn)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {TM B G C O : Type}

/-- A fresh TCP host has the device MTU zero. The first sync with the interface, or an
active open, writes the interface's. -/
abbrev tcpAtMtu {TM B G C O : Type} (host : fictionet_layer_tcp.Tcp TM B G C O) (mtu : U32) :
    fictionet_layer_tcp.Tcp TM B G C O := { host with device_mtu := mtu }

theorem tcpAtMtu_self {TM B G C O : Type} {host : fictionet_layer_tcp.Tcp TM B G C O} {mtu : U32}
    (has : host.device_mtu = mtu) : tcpAtMtu host mtu = host := by rw [tcpAtMtu, ← has]

/-- The host after octets were queued at `now` on one of its rows, which is `row` with them. -/
abbrev writtenHost (host : fictionet_layer_tcp.Tcp TM B G C O) (now : U64) (rows : C) (row : fictionet_layer_tcp.conn.Conn B G) : fictionet_layer_tcp.Tcp TM B G C O :=
  { host with
    text_untimed := host.text_untimed || TcpEffect.textUntimed row
    clock := effNow host now, rows }

/-- The host calls made at the time `now`, in order, with what TCP answered: those of one public call,
or of one step of a poll. A settlement of a closed place takes no time, so it is a call at `now` like any
other. `rows` is a
native write back that reads the same, and `room` one that wrote in free room alone.
`sent` is a SEND the table made on the row itself, of octets that lie in its free room. It
is the host's SEND at `now`, but leaves the row's clock where it was. `received` is the same for a
RECEIVE: `count` unread octets, the next ones, read and consumed on the row itself. An OPEN
and a settlement ask for one of the rows `opens`. -/
inductive TcpHostRan (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (laws : TcpLayerTopInv.TcpStorageLaws mem) (deviceMtu : U32) (opens : Usize → Prop) (now : U64) :
    fictionet_layer_tcp.Tcp TM B G C O → List (TcpSettleCall × TcpSettleAnswer) →
      fictionet_layer_tcp.Tcp TM B G C O → Prop where
  | nil (host : fictionet_layer_tcp.Tcp TM B G C O) : TcpHostRan mem laws deviceMtu opens now host [] host
  | call {host next last : fictionet_layer_tcp.Tcp TM B G C O} {question : TcpSettleCall}
      {answer : TcpSettleAnswer} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (admitted : (tcpHostApiWithSettleOn mem deviceMtu).admits host question)
      (within : OpensWithin opens question)
      (ran : (tcpHostApiWithSettleOn mem deviceMtu).call host now question = ok (answer, next))
      (rest : TcpHostRan mem laws deviceMtu opens now next more last) :
      TcpHostRan mem laws deviceMtu opens now host ((question, answer) :: more) last
  | rows {host last : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows host.rows)
      (rest : TcpHostRan mem laws deviceMtu opens now { host with rows } more last) :
      TcpHostRan mem laws deviceMtu opens now host more last
  | room {host last : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws host rows)
      (rest : TcpHostRan mem laws deviceMtu opens now { host with rows } more last) :
      TcpHostRan mem laws deviceMtu opens now host more last
  | sent {host last : fictionet_layer_tcp.Tcp TM B G C O}
      {nm : fictionet_interface_streams.tcp.TcpName}
      {data : Slice U8} {row row' : fictionet_layer_tcp.conn.Conn B G}
      {back : Option (fictionet_layer_tcp.conn.Conn B G) → C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (place : fictionet_core.layer.Rows.row_mut mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        host.rows nm.row = ok (some row, back))
      (owned : TcpEffect.ownsName row nm.generation)
      (ran : fictionet_layer_tcp.user.Conn.send_written_urgent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row (Slice.len data) false = ok (.Ok (), row'))
      (written : ∀ len : Usize, len.val = row.send_buffer.len.val + data.val.length →
        TcpLayerTopDataRing.ringBytes (TcpLayerTopInv.bufLaw laws) { row.send_buffer with len } =
          TcpLayerTopDataRing.ringBytes (TcpLayerTopInv.bufLaw laws) row.send_buffer ++ data.val)
      (rest : TcpHostRan mem laws deviceMtu opens now (writtenHost host now (back (some row')) row') more last) :
      TcpHostRan mem laws deviceMtu opens now host
        ((.inl (.SendWritten nm (Slice.len data) false, data), .inl (.Taken, [])) :: more) last
  | received {host last : fictionet_layer_tcp.Tcp TM B G C O}
      {nm : fictionet_interface_streams.tcp.TcpName}
      {count : Usize} {data : Slice U8} {row row' : fictionet_layer_tcp.conn.Conn B G}
      {back : Option (fictionet_layer_tcp.conn.Conn B G) → C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (place : fictionet_core.layer.Rows.row_mut mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        host.rows nm.row = ok (some row, back))
      (owned : TcpEffect.ownsName row nm.generation)
      (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
      (consumed : fictionet_layer_tcp.user.Conn.consume
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row')
      (rest : TcpHostRan mem laws deviceMtu opens now
        { host with clock := effNow host now, rows := back (some row') } more last) :
      TcpHostRan mem laws deviceMtu opens now host
        ((.inl (.ReceiveRead nm count, data),
          .inl (.Received count, TcpLayerTopDataRing.ringBytes (TcpLayerTopInv.bufLaw laws) row.recv_buffer)) :: more) last

/-- What the calls add to the TCP history. -/
def tcpHostEvents (calls : List (TcpSettleCall × TcpSettleAnswer)) : List LayerEvSettle :=
  calls.flatMap fun (question, answer) => [.above (.call question), .up (.answer answer)]

theorem TcpHostRan.trans {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
    {host middle last : fictionet_layer_tcp.Tcp TM B G C O} {one two : List (TcpSettleCall × TcpSettleAnswer)}
    (first : TcpHostRan mem laws deviceMtu opens now host one middle)
      (then_ : TcpHostRan mem laws deviceMtu opens now middle two last) :
    TcpHostRan mem laws deviceMtu opens now host (one ++ two) last := by
  induction first with
  | nil _ => exact then_
  | call admitted within ran _ ih => exact .call admitted within ran (ih then_)
  | rows same _ ih => exact .rows same (ih then_)
  | room held _ ih => exact .room held (ih then_)
  | sent place owned ran written _ ih => exact .sent place owned ran written (ih then_)
  | received place owned some_ held consumed _ ih => exact .received place owned some_ held consumed (ih then_)

end StackGlue.Poll
