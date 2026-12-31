import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRow
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Reset.TcpTopInvPlusOfObsEq
import TcpLayer.Lemmas.Flow.WithFlowsPlus
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Inv.FreeToAnswer

/-! # The second no-row exit over the carried relation, read through the flow table

`finish_after_tick_no_row_plus` for the open-data sites, whose run from the
take on `after` at the device MTU to its `arrive` gives the arrival's host up to its flow
table (`TcpObsEq` of the host the take left). At any cookie key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver
open TcpLayerTopDataGeneralDefs (TcpObsEq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The carried relation of a host read through the flow table. -/
private theorem plus_of_obs {sf next : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (obs : TcpObsEq mem { sf with flows := next.flows } next)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu next l h) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu sf l h := by
  simpa using TcpLayerFlow.tcpTopInvPlus_with_flows
    (TcpLayerTopRowsInvPlusPrepare.tcpTopInvPlus_of_obsEq obs H) sf.flows

/-- The second no-row exit over the carried relation, the arrival's host
given up to its flow table. -/
theorem finish_after_tick_no_row_plus_obs {s after : Tcp M Bf Rn Rw Ow}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns} {traffic : U8}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy) (mark : dg.traffic_class = traffic)
    (keepsSyn : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      clock.val clock.val)
    (resume : ∀ r next, TcpEffect.takeGeneral mem after net bytes sy traffic clock deviceMtu = ok (r, next) →
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := next.flows } next)
    (untaken : after.owed_len.val = ((owedLaw laws).view after.owed).length →
      OwesReply mem s now ∧
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (free : FreeToAnswer mem after (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, nb, due, records⟩ := prior.witness_records
  have at' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
    rw [← clockBefore]; exact priorAt
  have on' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← clockBefore]; exact priorOnTime
  rcases after_tick_no_row_with clock proto dg addresses network data decode syns mark keepsSyn
      unicast unmatched clockAfter prior.toRel reads rows nb due with
    ⟨r, next, suffix, run, same, atTime, onTime⟩ | ⟨full, next, run, same⟩
  · obtain ⟨sf, arrived, obs⟩ := resume r next run
    have plus := TcpTopInvPlus.of_step same.1 (recordsStep_of_rowsSame same.2.1 same.2.2.1
      same.2.2.2.1 same.2.2.2.2.1 same.2.2.2.2.2.1 same.2.2.2.2.2.2) records
    have rowsKept : TcpLayerTopJoin.RowsKept mem after sf fun _ => True :=
      TcpLayerTopJoin.RowsRel.of_reads (fun _ => .refl) (obs.2.1.trans same.2.1) fun j =>
        .inl ((obs.2.2 j).trans (same.2.2.1 j))
    have retired : TcpLayerTopJoin.RetiresWaits mem after sf (events ++ suffix) :=
      .of_stable (.of_reads (fun _ _ => rfl) (obs.2.1.trans same.2.1)
        fun j => .inl ((obs.2.2 j).trans (same.2.2.1 j)))
    refine ⟨.Done, sf, arrived, trivial, .inl ⟨events ++ suffix,
      ⟨by simpa only [answer, ← List.append_assoc] using plus_of_obs obs plus,
        ⟨rowsKept, by simpa only [List.drop_left] using retired⟩⟩, ?_, ?_,
      (fun held => by cases held), (fun _ up => by cases up)⟩⟩
    · rw [← clockBefore]
      intro e member t time
      rcases List.mem_append.mp member with early | late
      · exact priorAt e early t time
      · exact atTime e late t time
    · rw [← clockBefore]
      intro recoverable
      simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · obtain ⟨prepare, control⟩ := untaken full
    obtain ⟨sf, arrived, obs⟩ := resume .Untaken next run
    have plus := TcpTopInvPlus.of_step same.1 (recordsStep_of_rowsSame same.2.1 same.2.2.1
      same.2.2.2.1 same.2.2.2.2.1 same.2.2.2.2.2.1 same.2.2.2.2.2.2) records
    have rowsKept : TcpLayerTopJoin.RowsKept mem after sf fun _ => True :=
      TcpLayerTopJoin.RowsRel.of_reads (fun _ => .refl) (obs.2.1.trans same.2.1) fun j =>
        .inl ((obs.2.2 j).trans (same.2.2.1 j))
    have retired : TcpLayerTopJoin.RetiresWaits mem after sf events :=
      .of_stable (.of_reads (fun _ _ => rfl) (obs.2.1.trans same.2.1)
        fun j => .inl ((obs.2.2 j).trans (same.2.2.1 j)))
    exact ⟨.Done, sf, arrived, trivial,
      .inr ⟨rfl, prepare, control, events, ⟨plus_of_obs obs plus,
        ⟨rowsKept, by simpa only [List.drop_left] using retired⟩⟩, at', on'⟩⟩

#print axioms finish_after_tick_no_row_plus_obs

end TcpLayerTopRowsInvPlusArrive
