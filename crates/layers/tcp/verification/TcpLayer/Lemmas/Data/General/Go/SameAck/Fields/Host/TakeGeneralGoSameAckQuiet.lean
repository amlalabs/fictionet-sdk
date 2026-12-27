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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceTailOwes
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.SameAckKarnThird
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Owed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.TakeGeneralGoSliceReact
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Close
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.PacedSlice

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerArrive (ok_inj bind_ok_inv)

section Host

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame

open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)

open TcpLayerTopDataGeneralGo

open TcpLayerTopDataGeneralGoTextRecv

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

open TcpLayerTopDataGeneralGoHost

open TcpLayerTopDataGeneralGoSameAckReact

/-! # TcpLayerTopDataGeneralGoSameAckFields: the same-ACK host step with the reaction the run records -/

/-! ## The same-ACK host step with the reaction the run records -/

theorem same_ack_cubic_sync_quiet
    {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {u : Option Nat} {t : Nat} {reduced : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (issued : c.send.iss.val < c.send.una.val)
    (seg : SegRel sg x.seg)
    (noAdvance : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (congestion : c'.congestion = c2.congestion) (cc : c'.cc = c2.cc)
    (settings : TcpLayerTopDataGeneralGo.receiveSettings c' = TcpLayerTopDataGeneralGo.receiveSettings c)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = c.send.una)
    (establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true) :
    Fld.cubic_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced)) := by
  have four : HasFourTuple c.state := by
    rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases state with h | h | h | h | h | h <;> rw [h] <;> exact nofun
  obtain ⟨_, lifted, old, _⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env seg noAdvance
  have kept (active : c'.cc.cubic.epoch_active = true) :
      c'.cc.cubic = c.cc.cubic ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.recovery = c.congestion.recovery := by
    rw [cc] at active
    rw [cc, congestion]
    exact TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched state issued run
      lifted old active
  have noNew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
      (by rw [env.snd_una]; exact noAdvance)]
    exact TcpProtoSpec.SendStream.lt32_self _
  let suffix :=
    TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced
  have allReact : ∀ e ∈ suffix, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e member
    rcases List.mem_append.mp member with report | reaction
    · cases u
      · cases report
      · simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at report
        exact quietEntry_react (Or.inr ⟨_, _, report⟩)
    · exact quietReact_react (quietReaction_quiet c c' _ _ e reaction)
  have hestFull : established (procInc inc (Entry.received x m :: suffix)).agreed
      (procInc inc (Entry.received x m :: suffix)).proto = true := by
    change established inc.agreed (proj (entries (procInc inc _).log)) = true
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    change established inc.agreed (proj (entries inc.log ++ ([Entry.received x m] ++ suffix))) = true
    rw [← List.append_assoc]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ allReact
    rw [TcpProtoSpec.SendStream.proj_append]
    exact establishedRx
  exact TcpLayerTopDataGeneralGoSameAckCong.rowCubicSync_quiet_ack u matched four notTimeWait
    noNew hestFull (congrArg (fun r => r.2.1) settings) iss una kept

theorem same_ack_cubic_sync_loss
    {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc inc' : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (issued : c.send.iss.val < c.send.una.val)
    (seg : SegRel sg x.seg)
    (noAdvance : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (cc : c'.cc = c2.cc) (fast : c2.congestion.recovery = .Fast) :
    Fld.cubic_sync.holds deviceMtu lwB lwE l' nm' c' inc' := by
  intro _ _ active
  rw [cc] at active
  obtain ⟨_, lifted, old, _⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env seg noAdvance
  obtain ⟨epoch, _, recovery⟩ := TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch
    env matched state issued run lifted old active
  rw [epoch] at active
  have prior := (matched.cubic_sync
    (by rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial)
    (by rcases state with h | h | h | h | h | h <;> rw [h] <;> exact nofun) active).2.2.1
  rw [fast] at recovery
  exact (prior recovery.symm).elim

/-- A property of every field but the eight `take_general_go_slice_react`
names follows from those eight. -/
theorem open_fields {P : Fld → Prop} (haor : P .ack_owed_read) (h1 : P .cong_sync) (h2 : P .ecn_sync) (h3 : P .owed_sync)
    (h4 : P .alive_sync) (h5 : P .ack_allowance_sync) (h6 : P .retrans_sync) (h7 : P .karn_sync)
    (h8 : P .retrans_timer_ge_lastSend) (hcubic : P .cubic_sync) (hsato : P .syn_ack_ts_offer) (hsc : P .stream_closed) :
    ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync → f ≠ .edge_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_reopen_log → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .device_mss_sync → f ≠ .v6_device → f ≠ .smss_le_send_mss → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync → f ≠ .last_send_rto →
      f ≠ .kept_fin_backed → f ≠ .early_fin_below_edge → f ≠ .tw_retransmit_clear → f ≠ .settings_reads → f ≠ .crossing_offers →
      f ≠ .syn_recv_crossing_offer → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest → f ≠ .orphan_release → f ≠ .passive_binding_sync → f ≠ .release_orphaned →
      f ≠ .ka_owed_rxs_due →
      f ≠ .invalid_ack_sync →
      P f := by
  intro f
  cases f <;> intros <;> first | assumption | contradiction

open TcpLayerTopDataGeneralGoSameAck

theorem quietReaction_time {B E : Type} (c c' : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced, e.time = t := by
  intro e he
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at he
  split at he
  · cases he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · cases reduced
    · cases he
    · simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at he
      rw [he]; rfl

variable {M Bf Rn Rw Ow : Type}

/-- The same-ACK host step (`take_general_go_slice_react`) on an arrival that
starts no fast retransmit (`hquietc`), against the record's log
with `quietReaction` after the receive (no entry when cwnd, ssthresh and
`reduced_until` are kept, else the congestion record of the row's values and
`cwndReduced` on a `handle_ece` cut, `eceCut`). Proved here: `cong_sync`
(`TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice`, with its
premise `hlatch`), `karn_sync` (`TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet`,
with `hstamps`: the run keeps the timestamp agreement),
`retrans_timer_ge_lastSend` and `ack_allowance_sync` (carried over the
reaction), `ecn_sync` (`same_ack_ecn_sync_quiet`, with `hoff`),
`owed_sync` (`same_ack_owed_sync_slice`).
Named: `hstep` (the reaction's endpoint rules; producer
`TcpLayerTopDataGeneralGoReactCong.same_ack_record_step`, or
`reactionStep_nil` when the reaction is empty), `halive`,
`hretrans`, `hrtimer_armed`. -/
theorem take_general_go_same_ack_quiet
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    -- the take path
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ce offers =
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
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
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
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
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
        sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the arrival starts no fast retransmit; its reaction is `quietReaction`
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    -- an ECN-Echo cut answers a congestion signal: ECN was set up on the log
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    -- the quiet branch: no SACK entry into fast recovery, and the round count kept
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcwL : c.congestion.cwnd.val ≤ 1073725440)
    (hsentKept : c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu config.receive_bytes key (TcpSegmentRfc.netOf netR)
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
    (_hclock : eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val)
    (halive : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val : Rat))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ =
        ok (some (TcpEffect.waitedRow c')) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est'⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept) hfin (Or.inl hverd) hnoadv
      (fun h _ => hce_back h) hbytes hdata samp hsamp
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes sameUna
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have paced := TcpLayerGoPaced.paced_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
    (x := x) (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; rfl) m (es := []) (fun _ h => by cases h)
  -- `retrans_timer_ge_lastSend` and `ack_allowance_sync` against the arrival alone, carried
  -- over the reaction (`react_frame`, `react_kept`)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer (fun _ => hrtimer_armed)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_ack_allowance_sync (x := x) hmatch0 hft (by rw [hest]; intro h; cases h)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl (by rw [hx]; rfl)
      hunack
      (by have h := paced.withheld; rwa [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at h)
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    rw [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hx]
    exact t_est
  have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg)))
    (fun e he => Or.inl (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m])
      ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := none) (bufLaw laws)
      (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
      oldSynAcked rfl hnoadv (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩) hrecKept (Or.inl hsentKept) (decide (eceCut c sg)) hlatch
  have hcubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    obtain ⟨view, _, _, _, _, _, _⟩ :=
      go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
        timerWf.early_runs recvRoom recvLe (by omega)
        hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
    simp only [ackView, Prod.mk.injEq] at view
    exact same_ack_cubic_sync_quiet (u := none) env hmatch0 (Or.inl hest) oldSynAcked
      (by rw [hx]; exact hseg) (by rw [hx]; exact hnoadv) hgo view.2.2.2.2.1 view.2.2.2.2.2.1
      sameSettings sameIss sameUna (by rw [hx]; exact t_est)
  have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hnoadv (fun h _ ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
      ⟨sameUna, sameMax⟩ (by rw [t_agr])
      (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have h1 := hest1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at h1
    simpa [proj, procInc] using h1
  have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_ecn_sync_quiet (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hnoadv oldSynAcked rfl rfl rfl hestL1 hoff
      (fun ack hf => hquietc ack ⟨hf.1, hf.2.1, hf.2.2.1⟩) hmay hrecKept hcwL
  have howed : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hnoadv rfl rfl rfl (fun e he => quietReact_react (quietReaction_quiet c c' _ _ e he))
  have keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := by
    subst hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, retained, -⟩ :=
      same_ack_ecn_row
        (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
        (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
        timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
        (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hnoadv
    exact retained
  -- the congestion closures (`stream_closed`): an arrival with no ECN-Echo cut, and the quiet
  -- record, which lowers cwnd only as the SACK recovery window in fast recovery
  -- (`same_ack_quiet_drop_sack`), the recovery's deflation (`deflation_of_sack`)
  have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    show StreamClosed deviceMtu (network inc.pair) inc.agreed (entries (procInc inc (Entry.received x m ::
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg)))).log)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    have hne : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
    have hestL : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
        decide_eq_true oldSynAcked]
      rfl
    by_cases hcut : eceCut c sg
    · -- the cut: the record within the cut (`same_ack_cut_cong`) and `.cwndReduced`, the cut
      -- moving `reduced_until` (`same_ack_ecn_row`)
      obtain ⟨cutView, _, _, _, _, _, _⟩ :=
        go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
          timerWf.early_runs recvRoom recvLe (by omega)
          hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
      simp only [ackView, Prod.mk.injEq] at cutView
      have hc'c2 : c'.congestion = c2.congestion := cutView.2.2.2.2.1
      obtain ⟨_, lifted, unadv, -⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.same_ack_cut_cong (runsLaw laws)
        env.sacked (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong env.state hgo lifted
        unadv hcut
      rw [← hc'c2] at bm bcw bss
      have hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until := by
        subst hx
        obtain ⟨-, -, -, -, -, -, hcutE, -⟩ :=
          same_ack_ecn_row
            (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
              (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
            (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
            (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hnoadv
        have h1 := (hcutE hcut).2.1
        have hg := hcut.2
        unfold TcpLayerTopDataGeneralGoSameAckFields.eceGuard at hg
        simp only [not_or, Nat.not_lt, Nat.not_le] at hg
        intro he
        rw [he] at h1
        omega
      have hrs : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
          (decide (eceCut c sg)) = [Entry.congestion c.now.val
            ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
            Entry.wire (.cwndReduced c.now.val)] := by
        rw [decide_eq_true hcut, TcpLayerTopEceCutReaction.quietReaction_of_ru_ne hru]
        rfl
      rw [hrs]
      exact TcpLayerTopStreamClosedRxCut.sc_rx_pair_cut hmatch0 hft hne hestL oldSynAcked
        env.una_le_max env.flight_le (t1 := 0) none bm bcw bss
    · have hxs : x.seg = arv.segment := by rw [hx]; rfl
      refine hmatch0.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hne)
        (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg oldSynAcked hcut
          hxs _) ?_
      rw [decide_eq_false hcut]
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      split
      · exact TcpLayerTopStreamClosedClose.esClosed_quiet (fun _ he => nomatch he)
      · rw [TcpLayerTopDataProcBurst.optCwnd_false]
        refine TcpLayerTopStreamClosedClose.esClosed_one (pre := []) (fun _ he => nomatch he)
          (fun _ he => nomatch he) ?_
        obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := hmatch0.cong_sync hft hestL
        obtain ⟨view, _, _, _, _, _, _⟩ :=
          go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
        simp only [ackView, Prod.mk.injEq] at view
        by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
        · obtain ⟨hrec, hsack⟩ := TcpLayerTopDataGeneralGoSameAckFields.same_ack_quiet_drop_sack
            (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 (by rw [hxs]; exact hseg) hgo
            (Or.inl hest) (fun h => by rw [hest] at h; cases h) (by rw [hxs]; exact hnoadv)
            (fun ha hf => hquietc (by rw [← hxs]; exact ha) ⟨hf.1, hf.2.1, hf.2.2.1⟩) hrecKept hcwL
            hcut (by rw [view.2.2.2.2.1] at hlt; exact hlt)
          exact Or.inr (Or.inr (Or.inl (TcpLayerTopStreamClosedClose.deflation_of_sack
            (fun _ he => nomatch he) hsack hrec)))
        · refine Or.inr (Or.inl fun pc hpc => ?_)
          rw [TcpLayerTopStreamClosedClose.congestionNow_rx_pre (pre := []) (fun _ he => nomatch he), h0] at hpc
          cases hpc
          show c0.cwnd ≤ c'.congestion.cwnd.val
          omega
  exact take_general_go_slice_react
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hingress hdisc hce hrst hsyn hack hrfin hnoKept hfin0 hverd hurg
    hnoadv hce_back hnet m hlocal hret samp hsamp hfits hfresh _ (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) (fun e he => quietReaction_time c c' c.now.val (decide (eceCut c sg)) e he) hstep hx hinc' hl' hb
    keepHold (open_fields (hsc := hsc) (by
      rw [hinc']
      exact (TcpLayerGoPaced.paced_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
        (x := x) (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; rfl)
        (by rw [hx]; rfl) m (fun e he => quietReact_react (quietReaction_quiet c c' _ _ e he))).ack_owed_read
          _ _ hmatch0.ack_owed_read) hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
      intro _ hu _ _ _ _
      exfalso
      have h1 := congrArg UScalar.val hu
      have h2 := congrArg UScalar.val sameUna
      have h3 := congrArg UScalar.val sameIss
      omega)) contained
    (fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega)
        hseg hrst hsyn hack hgo hrun (Or.inl hest)
        (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
        (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hnoadv (fun h _ h' => hquietc h ⟨h'.1, h'.2.1, h'.2.2.1⟩)
      rw [hka, act] at cleared
      cases cleared)

#print axioms take_general_go_same_ack_quiet

end Host
end TcpLayerTopDataGeneralGoSameAckFields
