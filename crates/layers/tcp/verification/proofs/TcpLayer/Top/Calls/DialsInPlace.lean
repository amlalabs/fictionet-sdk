import TcpLayer.Top.Calls.DialClock
import TcpLayer.Top.Calls.DialsStand
import TcpLayer.Top.Join.HoldersInPlace

/-! # A SEND or a receive made on the row itself chooses no number

It leaves the marks of the dials (`DialsMarked`), and a dial that has no number has none after it (`DialClock`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {pair : Lookup.Pair Address}
  {row row' : conn.Conn Bf Rn} {i count : Usize} {back : Option (conn.Conn Bf Rn) → Rw}

section Send

variable {urgent : Bool} {answer : core.result.Result Unit user.CallError}
  (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
  (ran : user.Conn.send_written_urgent
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count urgent = ok (answer, row'))
  (written : s'.rows = back (some row'))
include place ran written

theorem DialsMarked.of_send_in_place (marked : DialsMarked mem s) (laws : TcpStorageLaws mem)
    (mark : s.text_untimed = true → s'.text_untimed = true) : DialsMarked mem s' :=
  marked.of_write laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» ran) written mark

theorem DialClock.of_send_in_place (clock : DialClock mem s nm none) (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s' l h) (on : DialTo l nm pair) : DialClock mem s' nm none :=
  clock.of_write marked (.of_holders (RunsKept.of_send_written laws place ran written).holders) place
    (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» ran).number written rel on

end Send

section Receive

variable (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
  (ran : user.Conn.consume
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row')
  (written : s'.rows = back (some row'))
include place ran written

theorem DialsMarked.of_consume_in_place (marked : DialsMarked mem s) (laws : TcpStorageLaws mem)
    (mark : s.text_untimed = true → s'.text_untimed = true) : DialsMarked mem s' :=
  marked.of_write laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» ran) written mark

theorem DialClock.of_consume_in_place (clock : DialClock mem s nm none) (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s' l h) (on : DialTo l nm pair) : DialClock mem s' nm none :=
  clock.of_write marked (.of_holders (.of_consume laws place ran written)) place
    (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» ran).number written rel on

end Receive

#print axioms DialClock.of_send_in_place
#print axioms DialClock.of_consume_in_place

end TcpTop
