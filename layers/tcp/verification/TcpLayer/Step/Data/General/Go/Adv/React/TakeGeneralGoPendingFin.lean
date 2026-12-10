import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Go.Host.Take.TakeGeneralGoRow
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvReact

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataGeneralGo

section SliceStep

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopFrame (Fld)

variable {M Bf Rn Rw Ow : Type}

/-- The native quiet take writes the pending FIN back to the selected slot.
The processed receive then extends the host relation and the timed log. -/
theorem take_general_go_pending_fin {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {below : Bl} {at_ : Usize} {c final : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc logged : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (relation : TcpTopRel mem laws config key cookieKey s l h)
    (hostReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey s cs l) (notBefore : NotBeforeInv mem laws s cs l)
    (due : DueInv mem laws s cs l) (slot : SlotSome mem s at_ c)
    (record : cs (slotRecordId at_ c) = init ++ [inc])
    (rowMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (established : c.state = .Established)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (synGate : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (effectiveClock : c.now.val = max (callTime now) s.clock.val)
    (quiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (far : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    (rowRun : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer c sg) c.now = ok (.None, final))
    (pending : TcpLayerArrive.KeptFin final)
    (read : tcpReading.below (downs h) (.record below) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := procEv (slotRecordId at_ c) inc.pair x m :: rest
    ∃ s', Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s') ∧
      SlotSome mem s' at_ final ∧ TcpLayerArrive.KeptFin final ∧ s.clock.val ≤ s'.clock.val ∧
      (ProcOut mem laws config key cookieKey s' cs l t at_ c final init inc x m rest logged none →
        TcpTopRel mem laws config key cookieKey s' (l ++ es) (h ++ [.below below]) ∧
        r.At t es ∧ OnTime r l es t t) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro r t es
  obtain ⟨rows', take, count, selected, other⟩ :=
    TcpLayerTopDataGeneralGoHost.take_general_write_open_row mem laws s net bytes sy ce now
      decode segment synGate find slot established effectiveClock quiet far rowRun
  let s' : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now, rows := rows',
    reports_owed := s.reports_owed || c.reports.pending || final.reports.pending,
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  have selectedSlot : SlotSome mem s' at_ final := by
    obtain ⟨n, beforeCount, index, _⟩ := slot
    exact ⟨n, by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' = ok n
                 rw [count]; exact beforeCount, index, selected⟩
  have advice : s'.advice_owed = s.advice_owed := by
    change (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed
    cases queued : s.advice_owed
    · rw [relation.host_queue.advice_owed_sound queued at_ c slot]; rfl
    · rfl
  refine ⟨s', take, selectedSlot, pending, ?_, ?_⟩
  · change s.clock.val ≤ c.now.val
    rw [effectiveClock]
    exact Nat.le_max_right _ _
  · intro processed
    exact arrive_process_step_rel_of_out (s' := s')
      (hss := Or.inl (by rw [established]; intro h0; cases h0)) relation hostReads rows notBefore due slot
      (by rw [established]; trivial) record rowMatch read processed effectiveClock
      rfl rfl rfl rfl rfl rfl advice rfl rfl count other selected

#print axioms take_general_go_pending_fin

end SliceStep
end TcpLayerTopDataGeneralGoAdvReact
