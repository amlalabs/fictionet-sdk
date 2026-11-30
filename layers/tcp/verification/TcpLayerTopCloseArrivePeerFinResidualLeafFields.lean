import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualPin

/-! # TcpLayerTopCloseArrivePeerFinResidual: the PeerFinGoLeafResidual fields the slices leave open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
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
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

/-! ## Section 4: Minimal `PeerFinGoLeafResidual` & Drop-in Assembly -/

section LeafResidual

/-- A row with keep-alive and user timeout off has no unanswered probes: the slot
invariant reads `idle = Off` as both off, and the row reads keep the probe count at
zero with keep-alive off (`RowReads.ka_off_probes`). -/
theorem peerFin_hpr_off {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (four : HasFourTuple c.state) (hrec : RowRecords (runsLaw laws) c inc) :
    c.idle = .Off → c.probes_unanswered = 0#u8 := by
  intro hid
  have wf0 := slotWf_of_rowsInv hRows hslot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o_iff, -⟩ := wf0
  exact hrec.2.1.ka_off_probes four (o_iff.mp hid).1

/-- **Minimal leaf residual for `PeerFinGoInputsResidual`**: replaces the monolithic 34-outer +
59-`RowMatchesInc` `ProcRowOk` obligations on `closeWait_dup`, `est_bare_adv`, `est_bare_same_ack`,
and `bare_in_order_fw` (`FinWait2 → TimeWait`, `Established` old-ACK) with only the narrow
unproved leaf fields (`hpr_off` comes from `peerFin_hpr_off` over the `RowRecords` premise):
- `closeWait_dup_leaf` (accepted, or the zero-window allowance): only `AdvReactionOk` and
  `ReactionStep` — `cong_sync` comes from `peerFin_cong_sync_pinned`, `hzwp` comes from `proc_zwp`, `owed_sync` is
  100% unconditional, `AdvReactionOk` + `rto/last/karn/urgent` are discharged on non-advancing,
  `rto/last/karn/urgent` on advancing, and `retrans_sync` and `retrans_timer_ge_lastSend` on both;
- `est_bare_adv_leaf`: only `AdvReactionOk` and `ReactionStep` — `cong_sync`
  (`peerFin_cong_sync_pinned`), `ecn_sync`, `rto_sync`, `karn_sync`, `urgent_sync`,
  `retrans_sync`, `last_send_rto`, `retrans_timer_ge_lastSend` and `hzwp` are discharged;
- `est_bare_same_ack_leaf` & `est_bare_old_ack_leaf`: only `cong_sync`, `ecn_sync`,
  `ReactionStep`, at the fixed witnesses (no congestion record; `entryReaction` on a SACK
  entry, `quietReaction` otherwise) — the reactions, `hzwp`, `AdvReactionOk` (on
  `optCong = none, emitCwndRed = false`), `rto_sync`, `last_send_rto`, `karn_sync`,
  `urgent_sync`, `retrans_sync` and `retrans_timer_ge_lastSend` are 100% discharged;
- `finWait2_bare_leaf`: only `ReactionStep`, at the fixed witnesses
  (no congestion record, `quietReaction` after the receive) — `cong_sync`, `ecn_sync`, the reactions,
  `c.send.una = c.send.max`, `AdvReactionOk`, `rto_sync`, `last_send_rto`, `karn_sync`,
  `urgent_sync`, `retrans_sync`, `retrans_timer_ge_lastSend`, `time_wait_exact`, `tw_una_max`,
  `tw_probe_clear`, `tw_retransmit_clear` are ALL discharged (57/59 `RowMatchesInc` fields!);
- `finWait1_bare_leaf`: bare in-order `<FIN>` on `FinWait1` past our SYN, through
  `peerFin_finWait1_procRowOk`: only the reaction (`cong_sync` from `peerFin_cong_sync_pinned`, the
  zero-window probe reading at `Closing` from `proc_zwp`);
- `finWait1_bare`: bare in-order `<FIN>` on `FinWait1` at `SND.UNA = ISS`: `AdvReactionOk` only
  (the reaction list is empty: the ACK of our SYN takes no SACK entry, `peerFin_fw1_iss_ack`;
  `ProcRowOk` is `peerFin_finWait1_procRowOk`'s, `cong_sync` through `synRecv_go_cong_sync`);
- `other_fin`: remaining non-bare / non-`CloseWait`-dup peer-`<FIN>` `.Go` sub-cases. -/
structure PeerFinGoLeafResidual : Prop where
  /-- Leaf fields for `CloseWait` duplicate `<FIN>`, accepted or let through by the zero-window
  allowance (`rxVerd = .outsideWindow`, RFC 9293 section 3.10.7.4 first check), discharged through
  `peerFin_closeWait_dup_procRowOk`. The CE mark is honored only in window (`rxInWin`, RFC 3168
  section 6.1.5); `ecn_sync` on an advancing ACK, in and outside a SACK entry, is proved there for both
  verdicts from the fixed witnesses, `karn_sync` on an advancing ACK from the ACK stage's Karn
  marker (`arrive_ack_with_karn_kept` on CLOSE-WAIT), and `retrans_sync` and
  `retrans_timer_ge_lastSend` from the ACK stage (`same_ack_retrans_walk` on an ACK of nothing
  new); `cong_sync` in `peerFinGoInputsResidual_of_leaf` from `peerFin_cong_sync_pinned`. -/
  closeWait_dup_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .CloseWait → c.recv.fin = true →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      (rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow) →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs
  /-- Leaf fields for `Established → CloseWait` advancing-ACK bare in-order `<FIN>` (discharged
  through `peerFin_est_bare_adv_procRowOk`: 34 outer + 55/59 `RowMatchesInc` already proved;
  `ecn_sync`, in and outside a SACK entry, is proved there from the fixed witnesses, and
  `rto_sync` and `karn_sync` from the ACK stage's sample and Karn marker; `cong_sync` in
  `peerFinGoInputsResidual_of_leaf` from `peerFin_cong_sync_pinned`). -/
  est_bare_adv_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .Established → c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      arv.returnRoute = none →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed
  /-- Leaf field for `Established → CloseWait` non-advancing bare in-order `<FIN>` (covers BOTH
  `est_bare_same_ack` and `est_bare_old_ack`, discharged through `peerFin_est_bare_nonAdv_procRowOk`):
  the reaction step only; `Fld.cong_sync` is proved there (`peerFin_est_bare_nonAdv_cong_sync`). -/
  est_bare_nonAdv_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .Established → c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack → ¬ c.send.una.val < ack.val →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs := pinReaction c c2 c' ack sg c.now.val
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none none false) rs
  /-- Leaf field for `FinWait2 → TimeWait` bare in-order `<FIN>`: the reaction step only
  (`peerFin_finWait2_procRowOk` proves the rest, `ecn_sync` included). -/
  finWait2_bare_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .FinWait2 → c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack → ack.val ≤ c.send.max.val →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
      let rs : List (Entry Msg) :=
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none none false) rs
  /-- Leaf fields for the bare in-order `<FIN>` on `FinWait1` past our SYN (`ISS < SND.UNA`),
  discharged through `peerFin_finWait1_procRowOk`: the reaction (`cong_sync` in
  `peerFinGoInputsResidual_of_leaf` from `peerFin_cong_sync_pinned`). -/
  finWait1_bare_leaf :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .FinWait1 → c.send.iss.val < c.send.una.val →
      c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs
  /-- Bare in-order `<FIN>` on `FinWait1` with our SYN unacknowledged (`SND.UNA = ISS`, a row left
  by a CLOSE in SYN-RECEIVED). Past our SYN the case is `finWait1_bare_leaf`. The reaction step
  and `ProcRowOk` are proved in `peerFinGoInputsResidual_of_leaf` (`peerFin_finWait1_procRowOk`):
  the reaction list is empty. -/
  finWait1_bare :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → c.state = .FinWait1 → c.send.una = c.send.iss →
      c.recv.fin = false →
      ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
      s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
      s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
      s'.key = s.key → s'.turn = s.turn →
      s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
      s'.advice_owed = s.advice_owed →
      s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed
  /-- Remaining non-bare / non-`CloseWait`-dup peer-`<FIN>` `.Go` sub-cases. The urgent
  report is the run's (`urgentReport c c' sg`); the reports it leaves (kept, or `UrgentSet`),
  both urgent clauses (`go_urgent_report_log`: the log after the receive is synchronized),
  the reactions at `now` of the pinned reaction list (`pin_facts`) and the decision's queue
  (`ReceiveQueueOk`, `TcpLayerTopCloseArrivePeerFinQueue.peerFin_other_queue`) are proved in
  `peerFinGoInputsResidual_of_leaf`. -/
  other_fin :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c → IsOpenDataState c.state →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      ¬ (c.state = .CloseWait ∧ c.recv.fin = true) →
      ¬ ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
          c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ c.recv.next < c.recv.edge ∧
          rxVerd c arv.segment = .accept ∧ arv.segment.header.flags.urg = false ∧
          sg.text = 0#usize ∧ seq.lift_seq c.recv.next sg.seq = ok c.recv.next ∧
          established inc.agreed
            (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
              (sampOf c sg.stamps ack tv))]) = true) →
      s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
      s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
      s'.key = s.key → s'.turn = s.turn →
      s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
      s'.advice_owed = s.advice_owed →
      s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
      let q : List UInt32 :=
        TcpLayerTopDataRunsMem.boardSeqs
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
        let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt optUrg optCong emitCwndRed ∧
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws config key s' l' at_ c' inc'

end LeafResidual

#print axioms peerFin_hpr_off

end TcpLayerTopCloseArrivePeerFinResidual
