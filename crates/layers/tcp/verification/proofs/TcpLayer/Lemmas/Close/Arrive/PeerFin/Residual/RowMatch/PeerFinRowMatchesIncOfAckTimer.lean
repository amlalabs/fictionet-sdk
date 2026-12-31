import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer.Arm

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}


/-- `peerFin_rowMatchesInc_arm` from the old row's unacknowledged count kept or raised by one and
the delayed-ACK timer kept or armed over unacknowledged segments. -/
theorem peerFin_rowMatchesInc {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h_ev)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (htimer_ack' : c'.state ≠ .TimeWait →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_ack' : c'.state = .TimeWait → c'.timers.ack = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait)
    -- the congestion closures of the log with the arrival and its reaction
    (hsc : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m :: es))
    -- the arrival is accepted or carries a FIN: the pacing does not read it
    (hbare : TcpLayerGoReply.emptyOutside c arv.segment = false)
    -- Snd.Wind.Shift is zero while window scaling is off
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l) := by awaits_rest) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  apply peerFin_rowMatchesInc_arm (cookieKey := cookieKey) (deviceMtu := deviceMtu) (hawaits := hawaits) (shiftOff := hoff) (hunack_le := hunack'.2)
    (hack_arm := peerFin_ackArm_of_tw htw_ack' fun htw hne => by
      rcases htimer_ack' htw with hsame | hpos
      · rw [hsame] at hne
        exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
      · exact hpos) <;> assumption

/-- `peerFin_rowMatchesInc_arm` when an armed delayed-ACK timer after the step is either
the one before it or backed by unacknowledged segments (including on entry to TIME-WAIT). -/
theorem peerFin_rowMatchesInc_of_ackTimer {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l r : List (CallsEv Msg)} {h_ev : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h_ev)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hcompat : CrossingAckCompatible inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp))
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt optUrg optCong emitCwndRed) rs)
    -- Processed row shape facts
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (hrfin' : c'.recv.fin = true)
    (hnow' : c'.now = c.now) (hfin' : c'.send.fin = c.send.fin)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna_ge : c.send.una.val ≤ c'.send.una.val)
    (hagr' : c'.agreed = c.agreed) (hends' : c'.ends = c.ends)
    (hset' : c'.settings = c.settings)
    (hhas' : c'.has_rx_ack_window = true) (hlastw' : c'.last_rx_ack_window = sg.window)
    (hnag' : c'.nagle = c.nagle) (hop' : c'.opened = c.opened)
    (htos' : c'.tos = c.tos) (hhop' : c'.hop_limit = c.hop_limit)
    (hkam' : c'.keep_alive_ms = c.keep_alive_ms) (hutm' : c'.user_timeout_ms = c.user_timeout_ms)
    (hunack' : c.recv.unacknowledged.val ≤ c'.recv.unacknowledged.val ∧
      c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)
    (hack_timer' : c'.timers.ack ≠ seq.FAR →
      c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val)
    (htw_rt' : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR)
    (htw_kao' : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (htw_um' : c'.state = .TimeWait → c'.send.una = c'.send.max)
    (hclosing_fin : c'.state = .Closing → c'.send.fin ≠ .None)
    (hprobe_syn : c'.send.una = c'.send.iss → c'.probe_answered = .No)
    -- Slice-specific pre-discharged fields
    (hsnd : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hstate_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state)
    (hrecv_fields : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let inc' := procInc inc (Entry.received x m :: es)
      Fld.rcv_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.recv_early_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.early_above_next.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc' ∧
      Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c' inc')
    -- the receive tail moves RCV.NXT forward only and keeps the right edge
    (hrecv_move : c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.edge = c.recv.edge)
    (hts_sync : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (openF : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      PeerFinOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hsingle : c.send.iss.val < c.send.una.val → c'.cc.cubic.epoch_active = true →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      ((burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs).filter Entry.isCongestion).length ≤ 1)
    (hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait)
    -- the congestion closures of the log with the arrival and its reaction
    (hsc : let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log ++ Entry.received x m :: es))
    -- the arrival is accepted or carries a FIN: the pacing does not read it
    (hbare : TcpLayerGoReply.emptyOutside c arv.segment = false)
    -- Snd.Wind.Shift is zero while window scaling is off
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l) := by awaits_rest) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  apply peerFin_rowMatchesInc_arm (cookieKey := cookieKey) (deviceMtu := deviceMtu) (hawaits := hawaits) (shiftOff := hoff) (hunack_le := hunack'.2)
    (hack_arm := fun hne => by
      rcases hack_timer' hne with hsame | hpos
      · rw [hsame] at hne
        exact Nat.lt_of_lt_of_le (hmatch0.ack_timer_unacked hft hnss hne) hunack'.1
      · exact hpos) <;> assumption

end Infrastructure

#print axioms peerFin_rowMatchesInc

end TcpLayerTopCloseArrivePeerFinResidual
