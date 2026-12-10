import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Recv.CallReceive
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Send.CallSend
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopFrame TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoHost (takeSeg)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock)
open TcpLayerSackInv (boardOf)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs

set_option autoImplicit false

namespace TcpLayerTopDataPhase

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- A consumed general take yields the public arrival on either native
transport route. The folded route preserves the general result's row
observations, including the relation after its event suffix. -/
theorem arrive_selected_of_general_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective,
      let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
         effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
      TcpTopRel mem laws config key cookieKey base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb ha hn hd _
  exact step proto dg src dst net bytes sy ce base effective hb ha hn hd

/-- The selected-row transport bridge for open Phase 2 data. -/
theorem arrive_data_of_general_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (rel : TcpTopRel mem laws config key cookieKey s l h) (phase : IsPhase2Arrival mem s b)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
      let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
         effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
      TcpTopRel mem laws config key cookieKey base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row false → IsOpenDataState row.state →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨at_, row, target, state⟩ := phase
  refine arrive_selected_of_general_step rel target ?_
  intro proto dg src dst net bytes sy ce base effective _ _ _ transport addresses network
    datagram syns marked route baseRel clock target
  exact step proto dg src dst net bytes sy ce base effective at_ row transport addresses network
    datagram syns marked route baseRel clock target state

/-- Assemble the data phase from its arrival proof and the native host calls. -/
theorem phase_two_data
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (arrive : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key cookieKey s l h →
      IsPhase2Arrival mem s b → ArriveObl mem laws config key cookieKey s l h now b)
    [noCookie : NoCookieKey cookieKey] :
    Phase2Data mem laws config key cookieKey where
  arrive_data := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (arrive
  call_send := TcpLayerTopDataSend.call_send
  call_receive := TcpLayerTopDataRecv.call_receive)

/-- A quiet same-ACK receive on the native CE-marked transport route.
The same-ACK observer premises are those of the native host step. -/
theorem arrive_data_quiet_same_ack_marked
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (phase : IsPhase2Arrival mem s b)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    (transport : b = .Upward (.Transport proto dg))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (networkOf : network_of src dst = ok (some netR))
    (octets : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (marked : ce_of netR dg = ok true)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ offers, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes true offers =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hingress : Lookup.discardsIngress arv = false)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the arrival starts no fast retransmit; its reaction is `quietReaction`
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    -- an ECN-Echo cut answers a congestion signal: ECN was set up on the log
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    -- the quiet branch: no SACK entry into fast recovery, and the round count kept
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcwL : c.congestion.cwnd.val ≤ 1073725440)
    (hsentKept : c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))))
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hlatch : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg)) ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast)
    -- the fields of the processed row not proved here, one by one
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hclock : eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val)
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val : Rat))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  refine arrive_data_of_general_step hrel phase ?_
  intro proto' dg' src' dst' net' bytes' sy' ce base effective _ _ r t prelude transport'
    addresses' networkOf' octets' syns' marked' route _ _ _ _
  have same : dg = dg' := by
    have eq := transport.symm.trans transport'
    cases eq
    rfl
  subst dg'
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
  rw [networkOf] at networkOf'
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj networkOf')
  rw [octets] at octets'
  obtain rfl := TcpLayerArrive.ok_inj octets'
  rw [syns] at syns'
  obtain rfl := TcpLayerArrive.ok_inj syns'
  rw [marked] at marked'
  obtain rfl := TcpLayerArrive.ok_inj marked'
  change base = s ∧ effective = now at route
  obtain ⟨rfl, rfl⟩ := route
  obtain ⟨rows', take, _, related, atTime, onTime, _⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.take_general_go_same_ack_quiet
      hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet hfar hroute hgo hrun
      hcs_nm hmatch0 env harv hingress hdisc hce hrst hsyn hack hrfin hnoKept hfin hverd hurg
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
      hce_back hnet m hlocal hret samp hsamp hfits hfresh (fun _ => hquietc) hmay hrecKept hcwL hsentKept hstep
      hx hinc' hl' hb hlatch hoff hclock halive hretrans hrtimer_armed contained
  exact ⟨at_, _, _, take, by simpa only [prelude, ↓reduceIte, List.append_nil] using related,
    atTime, by simpa only [prelude, ↓reduceIte, List.append_nil, t, r] using onTime⟩

#print axioms arrive_data_quiet_same_ack_marked

#print axioms arrive_data_of_general_step
#print axioms phase_two_data

#print axioms arrive_selected_of_general_step

end TcpLayerTopDataPhase
