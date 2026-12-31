import TcpLayer.Lemmas.Handshake.Cookie.Final.ProcRowOk
import TcpLayer.Lemmas.Handshake.Cookie.Rows.Records
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Choice

/-!
# What the composed seated step knows of the final row and record

RFC 4987 §3.6: one `take_general` seats the connection a cookie <ACK>
confirms on a LISTEN row and gives the seated SYN-RECEIVED row the <ACK>,
which leaves it ESTABLISHED. `SeatCtx` collects what the composed step knows
when it reads the final row `c'` against the record's final log:

* `run`, `op`: the seat (`TcpLayerCookieSeatedPremises.Run`) and the record's
  side (`Opening`: the listener's log, the confirmation, the rebuilt <SYN>
  and <SYN,ACK>, the pair and the agreement);
* `named`, `localPort`: the record of the slot, the listener's port;
* `ack`: the <ACK>'s arrival on the seated row `c` (`SeatAck`): the run of
  `arrive_open_general_with` to `c'` and the record's decision on the <ACK>,
  as `TcpLayerCookieFinal.seated_final_procRowOk` reads them.

`cvOf c'` is the first congestion record the <ACK> logs (the final row's
congestion state) and `openOf` the record's final log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

variable {M Bf Rn Rw Ow : Type}

/-- The first congestion record of the <ACK>: the final row's congestion state. -/
def cvOf {B E : Type} (c' : conn.Conn B E) : CongestionVars :=
  ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩

/-- The <ACK>'s arrival on the seated row `c`: the run to the final row `c'`
and the record's decision on the <ACK> `y`. -/
structure SeatAck (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (c c' : conn.Conn Bf Rn) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (reply : arrive.Reply) (y : Rx) : Prop where
  bits : TcpEffect.confirmBits sg.flags = arrive.ACK
  fit : sg.at.val + sg.text.val ≤ bytes.length
  run : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce = ok (reply, c')
  data : ∀ i, i < sg.text.val →
    y.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val
  verdict : y.d.verdict = rxVerd c y.seg
  rcvNxt : y.d.rcvNxt = UInt32.ofNat c.recv.next.val
  rcvWnd : y.d.rcvWnd = c.recv.edge.val - c.recv.next.val
  queued : y.d.queued = TcpLayerTopDataRunsMem.boardSeqs
    (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList
  tsVal : y.d.tsVal = rxTsVal c y.seg
  invalidate : y.d.invalidate = rxInv c y.seg
  inWindow : y.d.inWindow = rxInWin c y.seg
  ceHonored : y.d.ceHonored = false
  throttled : y.d.throttled = rxReplyPaced c y.seg .process

/-- What the composed step knows of the seat, the record and the <ACK>'s
arrival on the seated row `cookieSynAckSent seatedRow sent`. -/
structure SeatCtx (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s0 : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (at_ : Usize) (row : conn.Conn Bf Rn) (eff : U64) (sg : arrive.Seg) (ends : conn.Ends)
    (peerMss : U16) (peerIsn : U32) (accepted : conn.Conn Bf Rn) (free : U64) (seatedRow : conn.Conn Bf Rn)
    (sent : U64) (nm : Nat) (inc : Inc Msg) (net : Network) (tag : Cookie.Tag) (localMss : Nat)
    (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx)
    (bytes : Slice U8) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (ce : Bool) (reply : arrive.Reply) (c' : conn.Conn Bf Rn) : Prop where
  run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
    (TcpEffect.cookieAckOwed accepted free) seatedRow sent
  op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y
  named : slotRecordId at_ row = nm
  localPort : ends.local_port = row.ends.local_port
  ack : SeatAck mem laws (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg bytes sack sackLen ce
    reply y
  clock : eff.val < seq.FAR.val

/-- The record's final log: the listener's log, the rebuilt pair, the <ACK>
`y` and its reactions (the urgent report the run queued, if any, and the first
congestion record). -/
def openOf {B E : Type} (c c' : conn.Conn B E) (sg : arrive.Seg) (inc : Inc Msg) (p : Pair Address)
    (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore) :
    Inc Msg :=
  openInc inc p a r rm s sm y ym
    (TcpLayerCookieHost2.cookieEs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (cvOf c'))

end TcpLayerCookieCompose
