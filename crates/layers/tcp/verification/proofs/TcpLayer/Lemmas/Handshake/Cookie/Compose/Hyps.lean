import TcpLayer.Lemmas.Handshake.Cookie.Compose.Ctx

/-!
# The named statements the composed seated step takes

The seated cookie step (`CookieSeatStep`) is composed from the proved parts
and from statements about the final row and record that other files state or
prove. Each is stated here once, over every context the step builds
(`SeatCtx`), so that the lemma that proves it discharges it in one place:

* `SeatPendingHyp`: the final record's pending obligations
  (`TcpLayerCookieShape.SeatNoPending`), the clause
  stated at the record's cookie flag; proved
  (`TcpLayerCookiePending.seatPendingHyp`, `Pending/Seat.lean`);
* `SeatRecordsHyp`, `SeatRetryHyp`: the final row's records against the
  final record (`RowRecords`, `RowRetry`), given its `ProcRowOk` and open
  fields; proved (`seatRecordsHyp`, `seatRetryHyp`, `Records/Seat.lean`,
  by `seated_final_records`);
* `SeatFieldsHyp`: the final row's open fields
  (`SynRecvGoOpenFields`: owed replies, RTO, congestion, Cubic and ECN state
  against the final log), given the seated log's endpoint trace; proved
  (`seatFieldsHyp`, `Compose/Fields.lean`: the SYN-RECEIVED go step's
  `synRecv_go_open_fields` on the seated row);
* `SeatValidHyp`: the protocol log of the cookie open, the rebuilt <SYN>,
  the rebuilt <SYN,ACK> and the <ACK>, meets the RFC 9293 event rules
  (`ValidTraceUntimed`), `TcpLayerCookieHost.cookie_open_valid`'s
  conclusion, for the entries the step chooses (`synRx`, `synAckTx`,
  `ackRx`), given what IP handed up with the <ACK>.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- The final record's pending obligations, over every composed context. -/
def SeatPendingHyp : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply} {c' : conn.Conn Bf Rn} (ym : RecvMore),
    SeatCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
      seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' →
    SeatNoPending (openOf (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg inc p a r rm s sm y ym)

/-- The final row's records against the final record, over every composed
context. -/
def SeatRecordsHyp : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply} {c' : conn.Conn Bf Rn} (ym : RecvMore),
    SeatCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
      seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' →
    ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {at' : Usize}
      {l2 : List (CallsEv Msg)} {nm2 : Nat} {sizes : RowPlaces},
    TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places nm) sizes key cookieKey deviceMtu s' l' at' c'
      (openOf (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg inc p a r rm s sm y ym) →
    TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws) l2 nm2 c'
      (TcpLayerTopDataGeneralGoLog.procInc (seatInc inc p a r rm s sm)
        (.received y ym :: TcpLayerCookieHost2.cookieEs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport
          (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg) (cvOf c'))) →
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) c'
      (openOf (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg inc p a r rm s sm y ym)

/-- The final row's retry records against the record's logs, over every
composed context (`init` the record's logs before the listener's). -/
def SeatRetryHyp : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply} {c' : conn.Conn Bf Rn} (ym : RecvMore) (init : List (Inc Msg)),
    SeatCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
      seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' →
    cs nm = init ++ [inc] →
    ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {at' : Usize}
      {l2 : List (CallsEv Msg)} {nm2 : Nat} {sizes : RowPlaces},
    TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places nm) sizes key cookieKey deviceMtu s' l' at' c'
      (openOf (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg inc p a r rm s sm y ym) →
    TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws) l2 nm2 c'
      (TcpLayerTopDataGeneralGoLog.procInc (seatInc inc p a r rm s sm)
        (.received y ym :: TcpLayerCookieHost2.cookieEs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport
          (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg) (cvOf c'))) →
    TcpLayerPathRetry.RowRetry (runsLaw laws) c'
      (init ++ [openOf (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg inc p a r rm s sm y ym])

/-- The final row's open fields against the final log, over every composed
context. -/
def SeatFieldsHyp : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply} {c' : conn.Conn Bf Rn} (ym : RecvMore),
    SeatCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
      seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' →
    EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
      (seatInc inc p a r rm s sm).agreed (entries (seatInc inc p a r rm s sm).log)
      (seatInc inc p a r rm s sm).start.isReopened (fun _ => []) false true →
    TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws)
      (seatCalls l nm p r rm s sm ++ TcpLayerTopDataGeneralProcEvs.procEv nm p y ym ::
        cookieRest nm y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport
          (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg) (cvOf c'))
      nm c'
      (TcpLayerTopDataGeneralGoLog.procInc (seatInc inc p a r rm s sm)
        (.received y ym :: TcpLayerCookieHost2.cookieEs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport
          (TcpEffect.cookieSynAckSent seatedRow sent eff) c' sg) (cvOf c')))

/-- The protocol log of the cookie open meets the event rules, for the
entries the composed step chooses: the rebuilt <SYN> and <SYN,ACK> at the
call's time (`synRx`, `synAckTx`, with the seated row's receive MSS; the
<SYN> arriving as the <ACK> did) and the <ACK> (`ackRx` on the seated row),
given what IP handed up with the <ACK>'s octets `si` (`x` the segment they
decode to). -/
def SeatValidHyp : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {p : Pair Address}
    {si : SegmentIn} {x : Segment} {q : List UInt32} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply} {c' : conn.Conn Bf Rn},
    SeatCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
      seatedRow sent nm inc net tag
      (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val p
      (seatAgreed peerMss.val)
      (synRx eff.val net si x (UInt32.ofBitVec peerIsn.bv) peerMss.val) si.ip
      (synAckTx eff.val net x (UInt32.ofBitVec peerIsn.bv) (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val)
      (seatSm net (entries inc.log))
      (ackRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x q)
      bytes sack sackLen ce reply c' →
    Received net si.bytes (.accept x) →
    si.ip.localAddress = net.localAddress → si.ip.ipOptions = [] →
    si.facts.returnRoute = none → si.facts.broadcastDestination = false →
    si.facts.sourceValid = true → si.facts.sourceUnspecified = false →
    net.localGroup = false →
    ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 (seatAgreed peerMss.val)
      [.received (synRx eff.val net si x (UInt32.ofBitVec peerIsn.bv) peerMss.val),
       .sent (synAckTx eff.val net x (UInt32.ofBitVec peerIsn.bv)
         (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val),
       .received (ackRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x q)]

end TcpLayerCookieCompose
