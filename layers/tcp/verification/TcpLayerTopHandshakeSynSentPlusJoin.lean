import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopHandshakeSynSentEstReact
import TcpLayerTopHandshakeSynSentCrossingCompose

/-! # The SYN-SENT arrival over the carried relation, due tick included

`TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus` runs the due SYN-SENT tick
over `TcpTopInvPlus` and hands the ticked host's `TcpTopInvPlus` to its two post-tick
continuations. Here they are the split's own: `process_after_tick` (a ticked quiet row
with the reset ring in use) and `takenEmpty_of_process` (with it empty), and the quiet
split itself is `arrive_synSent_process`. The SYN-SENT row facts the leaves read
(`SynSentFactsOk`, `CrossingSynSentExtra`) are the row records' (`synSentFactsOk_of_records`,
`crossingSynSentExtra_of_records`), so the remainder needs no `SynSentAfterTickOk`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopTimersChosen (effNow)
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentPlusJoin

/-- The crossing `<SYN>`'s row clauses, from the row records. -/
theorem crossingRowOk_of_records : TcpLayerTopHandshakeSynSentCrossingArrive.CrossingRowOk :=
  TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
    TcpLayerTopHandshakeSynSentCrossingCompose.crossingSynSentExtra_of_records

/-- **`SynSentRemainder` over the carried relation.** The unsent arm (named), the due
arm through `synSentRemainder_of_plus` with the post-tick continuations
`process_after_tick` and `takenEmpty_of_process`, and the quiet split
<<<<<<< HEAD
`arrive_synSent_process`. Named inputs: `unsent`, the tick record inputs, `noFast`
(`SynSentDuePlusInputs`), `pathRoom`, `react`, `text` and `stampsOff` (the ticked
SYN-SENT row's Timestamps off, `SynSentStampsOff`). -/
=======
`arrive_synSent_process`. Named inputs: `unsent`, the tick record inputs
(`SynSentDuePlusInputs`), `pathRoom`, `react` and `text`. -/
>>>>>>> rebuild/claude-tcp-16-handshake-leaves
theorem synSentRemainder_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
<<<<<<< HEAD
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (noFast : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      row.congestion.recovery ≠ .Fast)
=======
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now))
>>>>>>> rebuild/claude-tcp-16-handshake-leaves
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk)
    (stampsOff : SynSentStampsOff mem laws config key) :
    SynSentRemainder mem laws config key s l h now :=
  TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus H prepare unsent
    { tickInputs := tickInputs
<<<<<<< HEAD
      noFast := noFast
      prepareAfter := prepareAfter
=======
      prepareAfter := fun Ha pos => prepareAfter Ha.toRel pos
>>>>>>> rebuild/claude-tcp-16-handshake-leaves
      processOwedPos := fun proto dg src dst net bytes decoded sy slot current _ Ha clock
          addresses network datagram decode unicast syns admitted find selected state _ sent quiet
          process =>
        TcpLayerTopHandshakeSynSentProcess.process_after_tick prepareAfter pathRoom
          crossingRowOk_of_records TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
          react text proto dg src dst net bytes decoded sy slot current Ha clock addresses
          network datagram decode unicast syns admitted find selected state sent quiet process
      processTakenEmptyQueue := fun proto dg src dst net bytes decoded sy slot current empty Ha
          clock addresses network datagram decode unicast syns admitted find selected state
          currentNow sent quiet process =>
        TcpLayerTopHandshakeSynSentCompose.takenEmpty_of_process pathRoom crossingRowOk_of_records
          TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react text proto dg src dst
          net bytes decoded sy slot current empty Ha clock addresses network datagram decode
          unicast syns admitted find selected state currentNow sent quiet process }
    stampsOff
    (fun _ _ _ _ _ _ _ _ _ _ addresses network datagram decode unicast syns admitted find selected
        state sent quiet process =>
      TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process H prepare pathRoom
        crossingRowOk_of_records TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
        react text addresses network datagram decode unicast syns admitted find selected state sent
        quiet process)

/-- **The connected SYN-SENT arrival over the carried relation**
(`ConnectedHandshakeArrival ... .SynSent` unfolded, as in
`TcpLayerTopAssemblyDischarges.connected_synSent_live`): `connected_synSent_of_remainder`
with `synSentRemainder_plus`, `prepare` and `prepareAfter` from `prepareTotal`. -/
theorem connected_synSent_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
<<<<<<< HEAD
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (noFast : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      row.congestion.recovery ≠ .Fast)
=======
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now))
>>>>>>> rebuild/claude-tcp-16-handshake-leaves
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk)
    (stampsOff : SynSentStampsOff mem laws config key) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun {after _} hPlus hpos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (effNow s now) hPlus.toRel hpos (prepareTotal (effNow s now) hPlus)
  exact connected_synSent_of_remainder H.toRel prepare
<<<<<<< HEAD
    (synSentRemainder_plus H prepare prepareAfter unsent tickInputs noFast pathRoom react text
      stampsOff)
    stampsOff
=======
    (synSentRemainder_plus H prepare prepareAfter unsent tickInputs pathRoom react text)
>>>>>>> rebuild/claude-tcp-16-handshake-leaves

end TcpLayerTopHandshakeSynSentPlusJoin

#print axioms TcpLayerTopHandshakeSynSentPlusJoin.crossingRowOk_of_records
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.synSentRemainder_plus
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus
