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
`arrive_synSent_process`. Named inputs: `unsent`, the tick record inputs
(`SynSentDuePlusInputs`), `pathRoom`, `react`, `text` and `stampsOff` (the ticked
SYN-SENT row's Timestamps off, `SynSentStampsOff`). -/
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
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk) :
    SynSentRemainder mem laws config key s l h now :=
  TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus H prepare unsent
    { tickInputs := tickInputs
      prepareAfter := prepareAfter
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
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (text : TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk) :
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
  have stampsOff (slot : Usize) (row : conn.Conn Bf Rn)
      (selected : SlotSome mem s slot row) (state : row.state = .SynSent) :
      row.agreed.stamps = .Off := by
    obtain ⟨_, _, rows, _, _⟩ := H.witness
    have four : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, last, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows.rows selected four
    exact ((rows.reads selected last).syn_sent state).stamps_off
  refine connected_synSent_of_remainder_stamps H.toRel prepare
    (synSentRemainder_plus H prepare prepareAfter ?_ tickInputs pathRoom react text)
    (fun slot row selected state _ => stampsOff slot row selected state)
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns admitted find selected state notSent
  let remaining := unsent proto dg src dst net bytes decoded sy slot row addresses network datagram
    decode unicast syns admitted find selected state notSent
  by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR
  · exact remaining
  have takeQuiet (outcome : RxAction) (supported : outcome = .replyRst ∨ outcome = .dropSilent)
      (guard : SynSentQuietOutcome laws s row decoded.fields.flags decoded.fields.acknowledgment outcome) :
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, admitted, find, selected, rfl⟩
    refine arrive_synSent_quiet_nonProcess_of_stampsOff H.toRel target
      state (.inr supported) due ?_ (stampsOff slot row selected state)
    intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
    have sameDatagram : dg' = dg := by cases transport; rfl
    subst dg'
    rw [addresses] at addresses'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
    rw [network] at network'
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
    rw [datagram] at datagram'
    obtain rfl := TcpLayerArrive.ok_inj datagram'
    rw [decode] at decode'
    have sameDecode : decoded = decoded' := by cases TcpLayerArrive.ok_inj decode'; rfl
    subst decoded'
    exact guard
  have invalidAck (ack : U64) : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases below : ack.val ≤ row.send.iss.val
    · exact Or.inl (decide_eq_true below)
    · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
  by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
  · exact takeQuiet .dropSilent (.inr rfl)
      ⟨.inr rst, fun _ ack _ => (invalidAck ack).trans rst.symm⟩
  have noRst := Bool.eq_false_iff.mpr rst
  by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
  · by_cases full : s.owed_len.val = ((owedLaw laws).view s.owed).length
    · have owe := prepare (by rw [full]; exact H.toRel.clock_inv.owed_cap_pos)
      exact TcpLayerTopHandshakeSynSentCompose.synSent_unsent_quiet_ack_arriveObl H.toRel owe full
        addresses network datagram decode unicast syns admitted find selected state notSent due noRst ack
    · have room := lt_of_le_of_ne H.toRel.clock_inv.owed_len_le full
      exact takeQuiet .replyRst (.inl rfl) ⟨⟨ack, noRst, fun n _ => invalidAck n⟩, room⟩
  by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
  · exact remaining
  · exact takeQuiet .dropSilent (.inr rfl)
      ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩

end TcpLayerTopHandshakeSynSentPlusJoin

#print axioms TcpLayerTopHandshakeSynSentPlusJoin.crossingRowOk_of_records
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.synSentRemainder_plus
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus
