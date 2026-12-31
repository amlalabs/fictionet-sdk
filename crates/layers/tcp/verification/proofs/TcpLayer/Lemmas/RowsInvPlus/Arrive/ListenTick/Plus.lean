import TcpLayer.Top.Join.WaitersReturn
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenTick.Records
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import Endpoints
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenSynAcceptPlusOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.Tag

/-! # A listener left by the arrival's tick takes the segment, carried

The arrival's tick on `s0` returned the row at `slot` to `LISTEN` beside any other
listener on its port (`htick`, `ListenerTakes`). `listen_tick_plus` is
`listen_tick_records` at the witness of the carried relation on the ticked host `after`:
each state the arrival reaches is a records step from that witness, so its records follow
(`TcpTopInvPlus.of_step`). The result retains the prefix where the ticked
row was in LISTEN, before an arriving SYN can give the same record a TCB.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopRowsInvPlus
open TcpLayerTopArriveOver (ArriveOblOver)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveListenTick

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **The listener at `slot` after the arrival's tick, carried.** -/
theorem listen_tick_plus
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {traffic : U8}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hprepare : 0 < s.owed_len.val → OwesReply mem s now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (mark : dg.traffic_class = traffic)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hcontrol : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hs0_clk_eq : s0.clock = eff)
    (sameLen : after.owed_len = s.owed_len)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (htakes_after : TcpLayerTopHandshakeSpecs.ListenerTakes mem after current net
      decoded.fields.source_port decoded.fields.destination_port)
    (hslot_after : SlotSome mem after slot current)
    (hlistens : current.state = .Listen)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s0 eff (.Upward (.Transport proto dg)) := by assumption) :
    ArriveOblOver mem config key cookieKey deviceMtu
      (fun next log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu next log crossings ∧
        ∃ suffix csCut, log = l ++ events ++ suffix ∧
          HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog (l ++ events)) csCut (tcpCookieTags cookieKey) ∧
          (recordAt csCut (toHostLog (l ++ events)) (slotRecordId slot current)).tcbs = [] ∧
          (∀ nm, TcpLayerTopJoin.ReturnedToListen nm events →
            TcpLayerTopJoin.ReturnedToListen nm (log.drop l.length)) ∧
          ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j)
      s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads0, rows0, nb0, due0, records0⟩ := hPlus_after.witness_records
  have empty := congrArg (·.tcbs)
    (TcpLayerTopHandshakeArriveDispatch.recordAt_listen reads0 rows0 hslot_after hlistens)
  refine ArriveOblOver.mono (fun _ _ _ related => ?_)
    (listen_tick_records (v6ev := v6ev) hprepare haddr hnet hbytes hdec hseg hsy mark hign hign_seg hunicast hcontrol
      hs0_clk_eq sameLen hfind_s0 htick htakes_after hslot_after hlistens hafter_clk heff_clk
      hPlus_after.toRel reads0 rows0 nb0 due0 hAt hOT hpublic)
  obtain ⟨rel, records, ⟨suffix, split⟩, outside⟩ := related
  refine ⟨TcpTopInvPlus.of_step rel records records0, suffix, cs, split, reads0, empty, ?_, outside⟩
  intro nm returned
  simpa only [split, List.append_assoc, List.drop_left] using
    (returned.of_left (es := suffix))

end TcpLayerTopRowsInvPlusArriveListenTick
