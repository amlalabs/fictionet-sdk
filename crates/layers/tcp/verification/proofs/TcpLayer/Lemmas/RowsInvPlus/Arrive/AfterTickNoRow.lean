import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRowWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Inv.FreeToAnswer

/-! # The second no-row exit, as the arrival's obligation, at any cookie key

The sites where the tick closed the row the first lookup found and the second
lookup on the host `after` found nothing hold the relation at `after` with the
log `l ++ events` the tick left, the tick's events timed at the call's clock,
and the native run from the take on `after` at the device MTU
(`TcpEffect.takeGeneral … deviceMtu`, which `take_general_after_tick_no_match_eq`
equates with the call's take for a segment that is not a reset or finds room
for one) to its `arrive` (`resume`). They call one lemma per level, on
`after_tick_no_row_with`:

* `finish_after_tick_no_row`: `ArriveObl` (the relation at `after`);
* `finish_after_tick_no_row_plus`: `ArriveOblPlus` (the carried relation);
* `finish_after_tick_no_row_records`: `ArriveOblRecords` at the witness of
  `s`, from a records step to `after`.

An `Untaken` answer (the owed ring full) leaves the record offered: the site
gives `OwesPrepare` and the control-only reading of the record at `l`
(`untaken`), as for any offered arrival.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The events of the tick and of the step after it, timed at the call's clock. -/
private theorem after_tick_timing {l events suffix : List (CallsEv Msg)} {now clock : U64}
    (clockBefore : clock.val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      clock.val clock.val)
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events)
      suffix clock.val clock.val) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    form.At (form.clock l now) (events ++ suffix) ∧
      OnTime form l (events ++ suffix) (form.clock l now) (form.clock l now) := by
  intro form
  rw [← clockBefore]
  refine ⟨fun e member t time => ?_, fun recoverable => ?_⟩
  · rcases List.mem_append.mp member with early | late
    · exact priorAt e early t time
    · exact atTime e late t time
  · simpa only [List.append_assoc] using onTime (priorOnTime recoverable)

/-- The second no-row exit, at the relation: `ArriveObl` of the call from the
relation at the host `after` the tick left. -/
theorem finish_after_tick_no_row {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)}
    {h : List LayerEv}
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
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      clock.val clock.val)
    (resume : ∀ r next, TcpEffect.takeGeneral mem after net bytes sy traffic clock deviceMtu = ok (r, next) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (untaken : after.owed_len.val = ((owedLaw laws).view after.owed).length →
      OwesReply mem s now ∧
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (free : FreeToAnswer mem after (.Upward (.Transport proto dg)) := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, nb, due⟩ := prior.witness
  rcases after_tick_no_row_with clock proto dg addresses network data decode syns mark keepsSyn
      unicast unmatched clockAfter prior reads rows nb due with
    ⟨r, next, suffix, run, same, atTime, onTime⟩ | ⟨full, next, run, same⟩
  · obtain ⟨at', on'⟩ := after_tick_timing clockBefore priorAt priorOnTime atTime onTime
    exact ⟨.Done, next, resume r next run, trivial, .inl ⟨events ++ suffix,
      by simpa only [answer, ← List.append_assoc] using same.1, at', on',
      (fun held => by cases held), (fun _ up => by cases up)⟩⟩
  · obtain ⟨prepare, control⟩ := untaken full
    have at' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
      rw [← clockBefore]; exact priorAt
    have on' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
      rw [← clockBefore]; exact priorOnTime
    exact ⟨.Done, next, resume .Untaken next run, trivial,
      .inr ⟨rfl, prepare, control, events, same.1, at', on'⟩⟩

/-- The second no-row exit, over the carried relation. -/
theorem finish_after_tick_no_row_plus {s after : Tcp M Bf Rn Rw Ow}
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
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (untaken : after.owed_len.val = ((owedLaw laws).view after.owed).length →
      OwesReply mem s now ∧
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (free : FreeToAnswer mem after (.Upward (.Transport proto dg)) := by assumption) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, nb, due, records⟩ := prior.witness_records
  rcases after_tick_no_row_with clock proto dg addresses network data decode syns mark keepsSyn
      unicast unmatched clockAfter prior.toRel reads rows nb due with
    ⟨r, next, suffix, run, same, atTime, onTime⟩ | ⟨full, next, run, same⟩
  · obtain ⟨at', on'⟩ := after_tick_timing clockBefore priorAt priorOnTime atTime onTime
    have plus := TcpTopInvPlus.of_step same.1 (recordsStep_of_rowsSame same.2.1 same.2.2.1
      same.2.2.2.1 same.2.2.2.2.1 same.2.2.2.2.2.1 same.2.2.2.2.2.2) records
    exact ⟨.Done, next, resume r next run, trivial, .inl ⟨events ++ suffix,
      by simpa only [answer, ← List.append_assoc] using plus, at', on',
      (fun held => by cases held), (fun _ up => by cases up)⟩⟩
  · obtain ⟨prepare, control⟩ := untaken full
    have at' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
      rw [← clockBefore]; exact priorAt
    have on' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
      rw [← clockBefore]; exact priorOnTime
    have plus := TcpTopInvPlus.of_step same.1 (recordsStep_of_rowsSame same.2.1 same.2.2.1
      same.2.2.2.1 same.2.2.2.2.1 same.2.2.2.2.2.1 same.2.2.2.2.2.2) records
    exact ⟨.Done, next, resume .Untaken next run, trivial,
      .inr ⟨rfl, prepare, control, events, plus, at', on'⟩⟩

/-- The second no-row exit at the witness `cs` of the call's host `s`, from a
records step from `s` and `cs` to the host `after` the tick left. -/
theorem finish_after_tick_no_row_records {s after : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l events : List (CallsEv Msg)} {h : List LayerEv}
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
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (step : RecordsStep mem laws config key cookieKey deviceMtu s cs after (l ++ events))
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      clock.val clock.val)
    (resume : ∀ r next, TcpEffect.takeGeneral mem after net bytes sy traffic clock deviceMtu = ok (r, next) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (untaken : after.owed_len.val = ((owedLaw laws).view after.owed).length →
      OwesReply mem s now ∧
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (free : FreeToAnswer mem after (.Upward (.Transport proto dg)) := by assumption) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs', reads, rows, nb, due, records⟩ := step
  have stepOf : ∀ {next : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv},
      RowsSameAt mem laws config key cookieKey deviceMtu after cs' next l' h' →
      TcpTopRel mem laws config key cookieKey deviceMtu next l' h' ∧
        RecordsStep mem laws config key cookieKey deviceMtu s cs next l' := by
    intro next l' h' same
    obtain ⟨rel, count, rowsEq, reads', rows', nb', due'⟩ := same
    exact ⟨rel, cs', reads', rows', nb', due',
      fun hold => recordsInv_of_rows (records hold) count rowsEq⟩
  rcases after_tick_no_row_with clock proto dg addresses network data decode syns mark keepsSyn
      unicast unmatched clockAfter prior reads rows nb due with
    ⟨r, next, suffix, run, same, atTime, onTime⟩ | ⟨full, next, run, same⟩
  · obtain ⟨at', on'⟩ := after_tick_timing clockBefore priorAt priorOnTime atTime onTime
    exact ⟨.Done, next, resume r next run, trivial, .inl ⟨events ++ suffix,
      by simpa only [answer, ← List.append_assoc] using stepOf same, at', on',
      (fun held => by cases held), (fun _ up => by cases up)⟩⟩
  · obtain ⟨prepare, control⟩ := untaken full
    have at' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
      rw [← clockBefore]; exact priorAt
    have on' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
      rw [← clockBefore]; exact priorOnTime
    exact ⟨.Done, next, resume .Untaken next run, trivial,
      .inr ⟨rfl, prepare, control, events, stepOf same, at', on'⟩⟩

#print axioms finish_after_tick_no_row
#print axioms finish_after_tick_no_row_plus
#print axioms finish_after_tick_no_row_records

end TcpLayerTopRowsInvPlusArrive
