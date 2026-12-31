import TcpLayer.Lemmas.Handshake.Cookie.Records.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Flight
import TcpLayer.Lemmas.PathRetry.Keeps

/-!
# The final row's path retry after a seated cookie confirmation

RFC 4987 section 3.6, RFC 9293 section 3.10.7.4: the seated row's flight
table is the one `accept_syn` cleared (`Flight::clear`: no group, no retry,
no pending mark), and its <SYN,ACK> is not in it. The <ACK> moves SND.UNA to
SND.MAX = ISS + 1: `Flight::acknowledge` on an idle table returns it unchanged
(`acknowledge_idle`), and the receive tail keeps it
(`synRecv_go_flight_post`). So the final row has nothing outstanding and a
cleared table, and meets `RowPathRetry` against any log
(`RowPathRetry.of_cleared`), in particular the record's new last log
`openInc ..`.

Native check (`cookie_seat_fact.rs`, 300,000 runs,
210,698 seated confirmations): on every final row the table holds no group,
no retry end, no pending mark and no FIN packet, and SND.UNA = SND.NXT =
SND.MAX.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- The final row's flight table is the one `accept_syn` cleared, and nothing
is outstanding. -/
theorem seated_final_flight
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c')) :
    c'.flight = TcpEffect.flightCleared ({ row with now := eff } : conn.Conn Bf Rn).flight ∧
      c'.send.una = c'.send.max := by
  obtain ⟨c2, g⟩ := seated_go run op bits hbytes hrun
  have cleared : (TcpEffect.cookieSynAckSent seatedRow sent eff).flight =
      TcpEffect.flightCleared ({ row with now := eff } : conn.Conn Bf Rn).flight := by
    obtain ⟨start, -, -, heq⟩ := run.closed
    rw [heq]
    exact run.acceptedFacts.flight
  obtain ⟨⟨ackF, pendingF, ackRun⟩, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFlight.synRecv_go_flight_post g.state g.wf g.recv.hlo
      g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack g.goVerdict
      g.recv.hrfin g.recv.hnoKept hbytes g.go hrun
  have same := TcpLayerTopHandshakeSynRecvGoFlight.acknowledge_idle
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (TcpEffect.cookieSynAckSent seatedRow sent eff).flight ackF (by rw [cleared])
  have tracked : c'.flight = (TcpEffect.cookieSynAckSent seatedRow sent eff).flight :=
    (Prod.mk.inj (TcpLayerArrive.ok_inj (ackRun.symm.trans same))).2
  exact ⟨tracked.trans cleared, g.una_max.1⟩

/-- **The final row's path retry** against the record's log after the seated
confirmation (see the module comment). -/
theorem seated_final_rowRetry
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    (init : List (Inc Msg)) (ym : RecvMore) (es : List (Entry Msg)) :
    TcpLayerPathRetry.RowRetry (runsLaw laws) c' (init ++ [openInc inc p a r rm s sm y ym es]) := by
  obtain ⟨cleared, closed⟩ := seated_final_flight run op bits hbytes hrun
  exact TcpLayerPathRetry.RowRetry.snoc fun _ =>
    TcpLayerPathRetry.RowPathRetry.of_cleared closed cleared

#print axioms seated_final_flight
#print axioms seated_final_rowRetry

end TcpLayerCookieRecords
