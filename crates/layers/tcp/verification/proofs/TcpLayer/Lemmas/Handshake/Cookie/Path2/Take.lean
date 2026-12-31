import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.TakeRow

/-!
# The take from the lookup that named a slot

`takeGeneral` once the lookup named slot `at_` of the host `after`
(`ListenLookup`: the first lookup with the row's tick leaving it open, or the
second lookup after the first row closed in its tick), and the confirm hook
ran there. `run_of_lookup` is the run; `takeOut_of_lookup` is
`TcpLayerTopHandshakeTakeRow.TakeOut` when the hook left the host as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- The run of `takeGeneral` from the lookup that named `at_`, the
confirm hook's run at `mtu` and what the row then did (`AtRow` at `mtu`). -/
theorem run_of_lookup (mem : memory.Memory M Bf Rn Rw Ow)
    {start clocked after s3 s' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {traffic : U8} {startNow clock : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize} {r : Arrived}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock mtu =
      ok s3)
    (atRow : TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg traffic clock mtu r s') :
    TcpEffect.takeGeneral mem start net bytes sy traffic startNow mtu = ok (r, s') := by
  cases lookup with
  | kept find tick =>
    exact TcpLayerTakeGeneral.of_run mem
      (.kept advance dec seg ign (.row find tick confirm atRow))
  | moved find tick findAgain =>
    exact TcpLayerTakeGeneral.of_run mem
      (.kept advance dec seg ign (.moved find tick findAgain confirm atRow))

/-- `TakeOut` from the lookup that named `at_`, the confirm hook leaving
`after` as it was. -/
theorem takeOut_of_lookup {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {start clocked after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {traffic : U8} {startNow clock : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends}
    {wr present : Bool} {ecr : U32}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock mtu = ok after)
    (marks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some row, back))
    (notTimeWait : row.incarnation.state ≠ .TimeWait)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wouldReset : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.row_would_owe_reset mem after at_ sg = ok wr)
    (opening : after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.syn_would_owe_reset mem after at_ sg decoded.options.mss net mtu = ok false)
    (settled : ∀ r1 row', arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row after.key after.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic) (TcpEffect.rowSynOffer row sg)
          clock mtu = ok (r1, row') →
      row.incarnation.state ≠ .Listen ∨ TcpEffect.synUnsent row' = false) :
    TcpLayerTopHandshakeTakeRow.TakeOut mem laws start net bytes sy traffic startNow clock mtu decoded sg at_
      after row back ends wr present ecr :=
  TcpLayerTopHandshakeTakeRow.takeOut_of_reach mem laws
    (fun _ _ atRow => run_of_lookup mem advance dec seg ign lookup quiet atRow)
    marks mutate notTimeWait readEnds wouldReset opening settled

end TcpLayerCookieListenSplit
