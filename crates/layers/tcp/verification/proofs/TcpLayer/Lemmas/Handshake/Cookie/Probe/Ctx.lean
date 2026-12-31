import TcpLayer.Lemmas.Handshake.Cookie.Probe.Opening
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Run
import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Data.General.Classify

/-!
# What the composed probe step knows of the final row and record

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: one `take_general` seats the
connection a window probe's cookie stands for on a LISTEN row and gives the
seated SYN-RECEIVED row the probe, which it does not process: the row only
owes the <ACK>. `ProbeCtx` collects what the composed step knows when it
reads the final row `c'` against the record's final log `probeOf`:

* `run`, `op`: the seat and the record's side (`ProbeOpening`);
* `named`, `localPort`: the record of the slot, the listener's port;
* `ack`: the probe's arrival on the seated row (`ProbeAck`): the run of
  `arrive_open_general_with` to `c'`, the row changed only in what it owes,
  the <ACK> owed, and the record's decision on the probe.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralClassify (NonProcRow)

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- The probe's arrival on the seated row `c`: the run to the final row
`c'`, which changed only in what it owes and owes the <ACK>, and the record's
decision on the probe `y`. -/
structure ProbeAck (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (c c' : conn.Conn Bf Rn) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (y : Rx) : Prop where
  bits : TcpEffect.confirmBits sg.flags = arrive.ACK
  fit : sg.at.val + sg.text.val ≤ bytes.length
  run : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce = ok (.None, c')
  nonProc : NonProcRow c c'
  owes : c'.owes = true
  ackOwed : c'.ack_owed = true
  rowEq : c' = { c with
    owes := true,
    incarnation.ack_owed := true,
    incarnation.recv_cold.invalid_ack_at :=
      if y.seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at }
  data : ∀ i, i < sg.text.val →
    y.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val
  verdict : y.d.verdict = rxVerd c y.seg
  inWindow : y.d.inWindow = rxInWin c y.seg
  rcvNxt : y.d.rcvNxt = rxRcvNxt c
  rcvWnd : y.d.rcvWnd = rxRcvWnd c
  queued : y.d.queued = []
  ceHonored : y.d.ceHonored = false
  throttled : y.d.throttled = false

/-- What the composed step knows of the seat, the record and the probe's
arrival on the seated row `cookieSynAckSent seatedRow sent`. -/
structure ProbeCtx (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : Aeneas.Std.U32)
    (s0 : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (at_ : Usize) (row : conn.Conn Bf Rn) (eff : U64) (sg : arrive.Seg) (ends : conn.Ends)
    (peerMss : U16) (peerIsn : U32) (accepted : conn.Conn Bf Rn) (free : U64) (seatedRow : conn.Conn Bf Rn)
    (sent : U64) (nm : Nat) (inc : Inc Msg) (net : Network) (tag : Cookie.Tag) (localMss : Nat)
    (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx)
    (bytes : Slice U8) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (ce : Bool) (c' : conn.Conn Bf Rn) : Prop where
  run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
    (TcpEffect.cookieAckOwed accepted free) seatedRow sent
  op : ProbeOpening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm
    s sm y
  named : slotRecordId at_ row = nm
  localPort : ends.local_port = row.ends.local_port
  ack : ProbeAck mem laws (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg bytes sack sackLen ce y
  clock : eff.val < seq.FAR.val

/-- The record's final log: the listener's log, the rebuilt pair, then the
probe, with no reaction entries. -/
def probeOf (inc : Inc Msg) (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx)
    (sm : SendMore) (y : Rx) (ym : RecvMore) : Inc Msg :=
  openInc inc p a r rm s sm y ym []

end TcpLayerCookieProbe
