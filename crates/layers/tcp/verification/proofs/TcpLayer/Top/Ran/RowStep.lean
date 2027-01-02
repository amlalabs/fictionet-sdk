import FictionetLayerTcp.Groups.stream_Tcp_status
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Top.Join.OpensWithin
import TcpLayer.Top.Join.SettleRel

/-! # What a call does to the table of rows

`RowStep` says of each step of a run of calls (`TcpTop.CallsRan`) what it does to the rows, in the terms that the lemmas
of TCP on one row speak of. It is read inside TCP alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (effNow)
open TcpLayerTopDataRing (ringBytes)
open TcpLayerTopFrameSendHeld (RowsHeld)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace TcpRan

variable {M Bf Rn Rw Ow : Type}

/-- The host after octets were queued at `now` on one of its rows, which is `row` with them. -/
abbrev writtenHost (host : Tcp M Bf Rn Rw Ow) (now : U64) (rows : Rw) (row : conn.Conn Bf Rn) : Tcp M Bf Rn Rw Ow :=
  { host with text_untimed := host.text_untimed || TcpEffect.textUntimed row, clock := effNow host now, rows }

/-- One step, with the one call it puts on record or none. -/
inductive RowStep (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (deviceMtu : U32)
    (opens : Usize → Prop) (now : U64) (host : Tcp M Bf Rn Rw Ow) :
    List (TcpSettleCall × TcpSettleAnswer) → Tcp M Bf Rn Rw Ow → Prop where
  | call {next : Tcp M Bf Rn Rw Ow} {memoryOf} {question : TcpSettleCall} {answer : TcpSettleAnswer}
      (admitted : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).admits host question) (within : OpensWithin opens question)
      (ran : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call host now question = ok (answer, next)) :
      RowStep mem laws deviceMtu opens now host [(question, answer)] next
  /-- The same rows, but for octets in the free room of a send buffer. -/
  | room {rows : Rw} (held : RowsHeld mem laws host rows) :
      RowStep mem laws deviceMtu opens now host [] { host with rows }
  /-- Octets were written in the free room, then a SEND counted them on the row itself. It leaves the clock of the row. -/
  | sent {nm : TcpName} {data : Slice U8} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {rows last : Rw}
      (room : RowsHeld mem laws host rows)
      (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows nm.row = ok (some row, back))
      (owned : TcpEffect.ownsName row nm.generation)
      (ran : user.Conn.send_written_urgent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row (Slice.len data) false = ok (.Ok (), row'))
      (written : ∀ len : Usize, len.val = row.send_buffer.len.val + data.val.length →
        ringBytes (bufLaw laws) { row.send_buffer with len } = ringBytes (bufLaw laws) row.send_buffer ++ data.val)
      (same : RowsHeld mem laws (writtenHost host now (back (some row')) row') last) :
      RowStep mem laws deviceMtu opens now host [(.inl (.SendWritten nm (Slice.len data) false, data), .inl (.Taken, []))]
        (writtenHost host now last row')
  /-- A RECEIVE of the next `count` unread octets on the row itself. It leaves the clock of the row. -/
  | received {nm : TcpName} {count : Usize} {data : Slice U8} {row row' : conn.Conn Bf Rn}
      {back : Option (conn.Conn Bf Rn) → Rw}
      (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows nm.row = ok (some row, back))
      (owned : TcpEffect.ownsName row nm.generation)
      (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
      (consumed : user.Conn.consume
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row') :
      RowStep mem laws deviceMtu opens now host
        [(.inl (.ReceiveRead nm count, data), .inl (.Received count, ringBytes (bufLaw laws) row.recv_buffer))]
        { host with clock := effNow host now, rows := back (some row') }
  /-- A CLOSE or an ABORT at a place where no name has a STATUS: the clock of the host moves, and no row changes. -/
  | refused {call : TcpHostCall} {nm : TcpName} {data : Slice U8} {rows : Rw} (asks : call = .Close nm ∨ call = .Abort nm)
      (gone : ∀ generation, stream.Tcp.status mem host ⟨nm.row, generation⟩ = ok none)
      (same : RowsHeld mem laws { host with clock := effNow host now } rows) :
      RowStep mem laws deviceMtu opens now host [(.inl (call, data), .inl (.Refused .ConnectionDoesNotExist, []))]
        { host with clock := effNow host now, rows }

end TcpRan
