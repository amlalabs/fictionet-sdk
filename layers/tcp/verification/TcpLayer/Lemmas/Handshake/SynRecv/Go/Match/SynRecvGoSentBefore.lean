import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Entered
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Observers
import TcpLayer.Lemmas.Frame.ButKarn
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoMatch

section Keep

variable {B E : Type}

/-! ## What the processed row keeps -/

/-- The parts of the processed SYN-RECEIVED row that are the old row's, its
state, its send sequence numbers, and the ACK window the ACK stage records. -/
structure SynRecvGoKeep (c c' : conn.Conn B E) (sg : arrive.Seg) (hasFin : Bool) : Prop where
  state : (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) ∨
    (hasFin = true ∧ (c'.state = .CloseWait ∨ c'.state = .Closing))
  recv_fin : c'.recv.fin = true ↔ c'.state = .CloseWait ∨ c'.state = .Closing
  /-- FIN-WAIT-1, FIN-WAIT-2 and CLOSING follow a CLOSE that queued our FIN. -/
  fin_of_close : c'.state ≠ .Established → c'.state ≠ .CloseWait → c.send.fin ≠ .None
  /-- FIN-WAIT-2 only when the ACK covers a FIN we sent. -/
  fw2_sent : c'.state = .FinWait2 → ∃ at' : U64, c.send.fin = .Sent at'
  /-- CLOSE-WAIT only from ESTABLISHED, which holds no FIN of ours. -/
  cw_none : c'.state = .CloseWait → c.send.fin = .None
  iss : c'.send.iss = c.send.iss
  max : c'.send.max = c.send.max
  una_gt : c.send.una.val < c'.send.una.val
  una_le : c'.send.una.val ≤ c'.send.max.val
  fin : c'.send.fin = c.send.fin
  isn : c'.incarnation.isn = c.incarnation.isn
  now : c'.now = c.now
  ends : c'.ends = c.ends
  /-- An old SYN,ACK without the ECN setup pair turns ECN off. -/
  settled : c'.agreed = TcpLayerOldSyn.agreedAfter sg c.agreed
  nagle : c'.nagle = c.nagle
  idle : c'.idle = c.idle
  opened : c'.opened = c.opened
  keep_alive_ms : c'.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : c'.user_timeout_ms = c.user_timeout_ms
  generation : c'.generation = c.generation
  tos : c'.tos = c.tos
  hop_limit : c'.hop_limit = c.hop_limit
  settings : c'.settings = c.settings
  orphaned : c'.orphaned = c.orphaned
  ended : c.incarnation.ended = none → c'.incarnation.ended = none
  has_rx_ack_window : c'.has_rx_ack_window = true
  last_rx_ack_window : c'.last_rx_ack_window = sg.window
  /-- No negative-advice reply is raised or cleared by the ACK. -/
  negative_advice_owed : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed
  repair : c'.congestion.repair = c.congestion.repair
  /-- The SMSS is kept: neither the ACK stage nor the receive tail writes it
  (`accept_ack_sync_mss_kept`). -/
  mss : c'.congestion.mss = c.congestion.mss
  /-- The probe mark is kept (`accept_ack` and the receive tail do not touch it). -/
  probe_seen : c'.retrans.probe_seen = c.retrans.probe_seen
  /-- The recorded persist probe is kept (`arrive_ack_with_go_probe_at`; the receive tail does
  not touch it). -/
  probe_at : c'.retrans.probe_at = c.retrans.probe_at
  /-- A peer FIN taken owes its ACK (`arrive_text_open_frame`). -/
  fin_ack : c'.recv.fin = true → c'.ack_owed = true
  /-- A peer FIN taken in FIN-WAIT-1 empties the held runs on entering CLOSING
  (`arrive_text_open_frame`). -/
  closing_early : c'.state = .Closing → c'.early.len = 0#usize

/-- Of the agreement only the ECN setting may change. -/
theorem SynRecvGoKeep.agreed {c c' : conn.Conn B E} {sg : arrive.Seg} {b : Bool}
    (k : SynRecvGoKeep c c' sg b) : c'.agreed = { c.agreed with ecn := c'.agreed.ecn } := by
  rw [k.settled]
  exact TcpLayerOldSyn.agreedAfter_ecn sg c.agreed

/-- The states the processed SYN-RECEIVED row can be in, with or without <FIN>:
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 (`SynRecvGoKeep.state`), or, after a taken
peer FIN, CLOSE-WAIT or CLOSING. -/
theorem SynRecvGoKeep.live_state {c c' : conn.Conn B E} {sg : arrive.Seg} {b : Bool}
    (k : SynRecvGoKeep c c' sg b) :
    c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2 ∨
      c'.state = .CloseWait ∨ c'.state = .Closing := by
  rcases k.state with (h | h | h) | ⟨-, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Keep

section Log

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoLog (procInc_entries go_log)

/-! ## The log-observer fields -/

/-- After the arrival the log is established: the ACK set the acknowledged-SYN
latch (`hsnd'`, the processed row's `snd_sync`). -/
theorem synRecv_go_established {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds deviceMtu lwB lwE l nm c' (procInc inc (Entry.received x m :: es))) :
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hiu : c.send.iss.val = c.send.una.val := (congrArg UScalar.val hui).symm
  have hacked : c'.send.iss.val < c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss
    exact ⟨by omega, k.una_le⟩
  have hws := cwndOnly_proj hes
  have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have h := (hsnd' hft' (Nat.lt_of_lt_of_le hacked.1 hacked.2)).2.2.2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h.trans (decide_eq_true hacked.1)
  have known := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph
  unfold established
  rw [TcpLayerOldSyn.peerSyn_snoc known, known, hsa']
  rfl

#print axioms synRecv_go_established

/-- **`no_pending_obl` of the processed SYN-RECEIVED row**, from the step's
endpoint trace: no endpoint obligation is pending after the arrival and its
reactions (`TcpLayerTopHandshakeSynRecvGoStep.go_trace_synRecv`, second
conjunct, with the reactions of `ReactionStep`). -/
theorem synRecv_go_no_pending_obl {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (h : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    Fld.no_pending_obl.holds deviceMtu lwB lwE l nm row (procInc inc (Entry.received x m :: es)) := by
  dsimp only [Fld.holds]
  rw [procInc_entries]
  exact (by exact_flag h)

#print axioms synRecv_go_no_pending_obl

/-- The fields of `RowMatchesInc` of the processed SYN-RECEIVED row that
`synRecv_go_log_fields` proves. -/
structure SynRecvGoLogFields (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  in_names : Fld.in_names.holds deviceMtu lwB lwE l nm row inc
  pair_eq : Fld.pair_eq.holds deviceMtu lwB lwE l nm row inc
  receive_mss_ok : Fld.receive_mss_ok.holds deviceMtu lwB lwE l nm row inc
  device_mss_sync : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc
  v6_device : Fld.v6_device.holds deviceMtu lwB lwE l nm row inc
  sent_le_now : Fld.sent_le_now.holds deviceMtu lwB lwE l nm row inc
  fin_sent_iff : Fld.fin_sent_iff.holds deviceMtu lwB lwE l nm row inc
  no_abort_call : Fld.no_abort_call.holds deviceMtu lwB lwE l nm row inc
  fin_called_iff : Fld.fin_called_iff.holds deviceMtu lwB lwE l nm row inc
  settings_sync : Fld.settings_sync.holds deviceMtu lwB lwE l nm row inc
  path_room : Fld.path_room.holds deviceMtu lwB lwE l nm row inc
  our_syns_ws : Fld.our_syns_ws.holds deviceMtu lwB lwE l nm row inc
  syn_unacked_syn_acks : Fld.syn_unacked_syn_acks.holds deviceMtu lwB lwE l nm row inc
  not_ended : Fld.not_ended.holds deviceMtu lwB lwE l nm row inc
  not_awaiting_rst : Fld.not_awaiting_rst.holds deviceMtu lwB lwE l nm row inc
  not_pending_abort : Fld.not_pending_abort.holds deviceMtu lwB lwE l nm row inc
  no_owed_rst : Fld.no_owed_rst.holds deviceMtu lwB lwE l nm row inc
  listening_eq : Fld.listening_eq.holds deviceMtu lwB lwE l nm row inc
  phase_eq : Fld.phase_eq.holds deviceMtu lwB lwE l nm row inc
  live_sync : Fld.live_sync.holds deviceMtu lwB lwE l nm row inc
  state_sync : Fld.state_sync.holds deviceMtu lwB lwE l nm row inc
  agreed_scaling_sync : Fld.agreed_scaling_sync.holds deviceMtu lwB lwE l nm row inc
  agreed_sack_sync : Fld.agreed_sack_sync.holds deviceMtu lwB lwE l nm row inc
  repair_sack_sync : Fld.repair_sack_sync.holds deviceMtu lwB lwE l nm row inc
  agreed_sync : Fld.agreed_sync.holds deviceMtu lwB lwE l nm row inc
  rx_ack_window_sync : Fld.rx_ack_window_sync.holds deviceMtu lwB lwE l nm row inc
  fin_in_closing : Fld.fin_in_closing.holds deviceMtu lwB lwE l nm row inc
  listen_sync : Fld.listen_sync.holds deviceMtu lwB lwE l nm row inc
  syn_sent_syns : Fld.syn_sent_syns.holds deviceMtu lwB lwE l nm row inc
  syn_recv_passive : Fld.syn_recv_passive.holds deviceMtu lwB lwE l nm row inc
  syn_recv_reopened : Fld.syn_recv_reopened.holds deviceMtu lwB lwE l nm row inc
  syn_recv_not_resumed : Fld.syn_recv_not_resumed.holds deviceMtu lwB lwE l nm row inc
  syn_recv_listen_carried : Fld.syn_recv_listen_carried.holds deviceMtu lwB lwE l nm row inc
  unsent_syn_no_syns : Fld.unsent_syn_no_syns.holds deviceMtu lwB lwE l nm row inc
  syn_unacked_no_text : Fld.syn_unacked_no_text.holds deviceMtu lwB lwE l nm row inc
  syn_unacked_fin_sent : Fld.syn_unacked_fin_sent.holds deviceMtu lwB lwE l nm row inc
  syn_ack_peer_sync : Fld.syn_ack_peer_sync.holds deviceMtu lwB lwE l nm row inc
  ecn_setup_syn_ack : Fld.ecn_setup_syn_ack.holds deviceMtu lwB lwE l nm row inc
  syn_probe_unanswered : Fld.syn_probe_unanswered.holds deviceMtu lwB lwE l nm row inc
  tw_una_max : Fld.tw_una_max.holds deviceMtu lwB lwE l nm row inc
  tw_retransmit_clear : Fld.tw_retransmit_clear.holds deviceMtu lwB lwE l nm row inc
  crossing_offers : Fld.crossing_offers.holds deviceMtu lwB lwE l nm row inc
  syn_ack_ts_stamps : Fld.syn_ack_ts_stamps.holds deviceMtu lwB lwE l nm row inc
  syn_sent_edge : Fld.syn_sent_edge.holds deviceMtu lwB lwE l nm row inc
  syn_ack_ts_offer : Fld.syn_ack_ts_offer.holds deviceMtu lwB lwE l nm row inc

/-- **`settings_reads` of the processed SYN-RECEIVED row**: the row keeps its
settings (`SynRecvGoKeep.settings`) and the arrival and its reactions make no
SET call (`TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc`). -/
theorem synRecv_go_settings_reads {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.settings_reads.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hset : ∀ e ∈ es, e.setting = false := by
    intro e he
    rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  exact TcpLayerTopDataGeneralGoProcAlive.settings_reads_proc (l := l) (nm := nm)
    hm.settings_reads hset k.settings

#print axioms synRecv_go_settings_reads

/-- **The replies owed after the arrival are owed before it**: the acceptable
segment, or one whose reply the pacing withheld, processed in SYN-RECEIVED demands no new reply and settles what is owed
in place (`settleOwed` maps each owed reply to one), and the reaction's
`cwndReduced` events owe nothing (`owedReplies_cwnd`). -/
theorem synRecv_go_owed_ne {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hact : x.d.action = .process)
    (hacc : x.d.verdict = .accept ∨ x.replyWithheld = true)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hne : owedReplies (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto ≠ []) :
    owedReplies inc.agreed inc.proto ≠ [] := by
  have hws := cwndOnly_proj hes
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) := by
    unfold owedReplies
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
      (inc.proto, .received x) = settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto)
    unfold TcpProtoSpec.owedStep demandedReply
    rcases hacc with hacc | hacc <;> simp [hact, hph, hacc]
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
    proto_procInc inc x m es,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed1] at hne
  intro h0
  apply hne
  unfold settleOwed
  rw [h0]
  split <;> simp

#print axioms synRecv_go_owed_ne

/-- **An ACK owed stays owed** past a processed arrival that demands no reply of its
own: the settlement maps each owed reply to one, and an ACK to itself. -/
theorem synRecv_go_owed_ack_kept {inc : Inc Msg} {x : Rx} {ws : List Event}
    (hph : phase inc.agreed inc.proto = .synReceived) (hact : x.d.action = .process)
    (hacc : x.d.verdict = .accept ∨ x.replyWithheld = true)
    (hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly ws)
    (owed : (owedReplies inc.agreed inc.proto).any Reply.isAck = true) :
    (owedReplies inc.agreed (inc.proto ++ [.received x] ++ ws)).any Reply.isAck = true := by
  have step : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) := by
    unfold owedReplies
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
      (inc.proto, .received x) = settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto)
    unfold TcpProtoSpec.owedStep demandedReply
    rcases hacc with hacc | hacc <;> simp [hact, hph, hacc]
  rw [TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, step]
  obtain ⟨r, mem, isAck⟩ := List.any_eq_true.mp owed
  have notSyn : r ≠ .synAck := by rintro rfl; cases isAck
  refine List.any_eq_true.mpr ⟨r, ?_, isAck⟩
  unfold settleOwed
  split
  · split
    · exact List.mem_filter.mpr ⟨mem, by simpa using notSyn⟩
    · exact List.mem_map.mpr ⟨r, mem, by cases r <;> first | rfl | exact absurd rfl notSyn⟩
  · exact mem

/-- A SYN,ACK already sent and alone owed is owed no more after the segment without a reply that
acknowledges our SYN (`settleOwed`: after a SYN,ACK has gone, the acknowledgment of our SYN
ends its retransmission; RFC 9293 section 3.10.7.4). A row holding its SYN,ACK retry
(`SynAckHeld`) owes nothing once established. -/
theorem synRecv_go_owed_nil_of_sent {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hact : x.d.action = .process)
    (hacc : x.d.verdict = .accept ∨ x.replyWithheld = true)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hest : established inc.agreed (inc.proto ++ [.received x]) = true)
    (sent : (ourSyns inc.proto).any (·.isSynAck) = true)
    (alone : owedReplies inc.agreed inc.proto = [.synAck]) :
    owedReplies (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = [] := by
  have hws := cwndOnly_proj hes
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) := by
    unfold owedReplies
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
      (inc.proto, .received x) = settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto)
    unfold TcpProtoSpec.owedStep demandedReply
    rcases hacc with hacc | hacc <;> simp [hact, hph, hacc]
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
    proto_procInc inc x m es,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed1, alone]
  simp [settleOwed, entersEstablished, hph, hest, sent]

#print axioms synRecv_go_owed_nil_of_sent

end Log

section Recv

variable {B E : Type}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)
open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc)
open TcpLayerTopDataRunsMem (boardSeqs)

/-! ## Nothing outstanding after the ACK

A SYN-RECEIVED row has sent at most its SYN,ACK (`RowReads.synrecv_max`:
SND.MAX <= ISS + 1). The acceptable ACK moves SND.UNA past ISS and not past
SND.MAX, so after it SND.UNA = SND.MAX = ISS + 1: nothing is outstanding. -/

/-- **SND.UNA = SND.MAX = ISS + 1 on the processed row**, from the old row's
SND.MAX <= ISS + 1 (`hsynmax`, `RowReads.synrecv_max`). -/
theorem synRecv_go_una_max {c c' : conn.Conn B E} {sg : arrive.Seg} {b : Bool} (k : SynRecvGoKeep c c' sg b)
    (hui : c.send.una = c.send.iss) (hsynmax : c.send.max.val ≤ c.send.iss.val + 1) :
    c'.send.una = c'.send.max ∧ c'.send.una.val = c.send.iss.val + 1 ∧
      c.send.max.val = c.send.iss.val + 1 := by
  have hgt := k.una_gt
  have hle := k.una_le
  have hkm := congrArg UScalar.val k.max
  have hiu := congrArg UScalar.val hui
  refine ⟨UScalar.eq_of_val_eq (by omega), by omega, by omega⟩

/-- **`retrans_sync` of the processed SYN-RECEIVED row**: nothing is outstanding. -/
theorem synRecv_go_retrans_sync {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg} {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l nm c' inc' :=
  TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_sync (synRecv_go_una_max k hui hsynmax).1

/-- **`retrans_timer_ge_lastSend` of the processed SYN-RECEIVED row**: nothing is
outstanding. -/
theorem synRecv_go_retrans_timer_ge_lastSend
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg} {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l nm c' inc' :=
  TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_timer_ge_lastSend
    (synRecv_go_una_max k hui hsynmax).1

/-- **`last_send_rto` of the processed SYN-RECEIVED row**: the log's SND.UNA is its
SND.NXT (`hsnd'`, the processed row's `snd_sync`, with SND.UNA = SND.MAX), so no
sequence position is outstanding (`outstanding_of_una_eq_nxt`). -/
theorem synRecv_go_last_send_rto {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg} {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    (hsnd' : Fld.snd_sync.holds deviceMtu lwB lwE l nm c' inc') :
    Fld.last_send_rto.holds deviceMtu lwB lwE l nm c' inc' := by
  obtain ⟨heq, hu1, -⟩ := synRecv_go_una_max k hui hsynmax
  have hki := congrArg UScalar.val k.iss
  dsimp only [Fld.holds]
  intro hft' _ y t0 r0 hout
  obtain ⟨-, sUna, sNxt, -⟩ := hsnd' hft' (by rw [← heq]; omega)
  rw [TcpLayerTopHandshakeSynSentEstLog.outstanding_of_una_eq_nxt
    (by rw [sUna, sNxt, heq])] at hout
  exact absurd hout Bool.false_ne_true

/-- **`karn_sync` of the processed SYN-RECEIVED row**: SND.UNA = SND.MAX after the ACK
(`synRecv_go_una_max`), so the second clause has no octet to read, and the marker is off:
one active after the ACK was active before and not covered (`hkarn`, from
`TcpLayerTopCloseArriveAckSyncSpec.accept_ack_advancing_karn_spec` through
`synRecv_go_tail_rows`), but the old row's marker ends at most at SND.MAX = ISS + 1
(`hkarn0`: `RowMatchesInc.karnSeqLe` of a matched row; `RowReads.synrecv_max`), which the
ACK covers. -/
theorem synRecv_go_karn_sync {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    {sg : arrive.Seg}
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hui : c.send.una = c.send.iss)
    (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    (hkarn0 : c.karn.active = true → c.karn.seq.val ≤ c.send.max.val)
    (hkarn : c'.karn.active = true → c.karn.active = true ∧ c'.send.una.val < c.karn.seq.val) :
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c' inc' := by
  obtain ⟨heq, hu1, hmax1⟩ := synRecv_go_una_max k hui hsynmax
  have hoff : c'.karn.active = false := by
    cases h : c'.karn.active
    · rfl
    · obtain ⟨act0, hlt⟩ := hkarn h
      have hle := hkarn0 act0
      omega
  have hmu := congrArg UScalar.val heq
  dsimp only [Fld.holds]
  intro _
  refine ⟨fun h => ?_, fun _ _ => ?_⟩
  · rw [hoff] at h; cases h
  · intro i s n _ _ _ _ _ y hy1 hy2 _
    omega

#print axioms synRecv_go_karn_sync

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc) in
/-- **`sent_before` of the processed SYN-RECEIVED row** against the record's new
last log. After the ACK the text starts at ISS + 1 = SND.MAX
(`synRecv_go_una_max`), so no position of the send buffer was sent: the
arrival and its `cwndReduced` reactions keep `sentBefore` on the new range
(`TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range`, on the send
stream of the endpoint trace `htr`); within half the sequence space of the old
SND.UNA the old row's `sent_before` reads it, beyond it nothing was sent
(`TcpLayerTopDataProcSnd.sentBefore_false_beyond_half`). `hlen` is the send
buffer kept (the ACK covers only our SYN: `synRecv_go_send_len`). -/
theorem synRecv_go_sent_before {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hui : c.send.una = c.send.iss) (hsynmax : c.send.max.val ≤ c.send.iss.val + 1)
    {b : Bool} (k : SynRecvGoKeep c c' sg b) (hes : ∀ e ∈ es, ReactEntry e)
    (hlen : c'.send_buffer.len.val = c.send_buffer.len.val)
    (hsnd' : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es))) :
    Fld.sent_before.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  obtain ⟨heq, hu1, hmax1⟩ := synRecv_go_una_max k hui hsynmax
  have hki := congrArg UScalar.val k.iss
  have hkm := congrArg UScalar.val k.max
  have hiu := congrArg UScalar.val hui
  have hiss_max : c.send.iss.val < c.send.max.val := by omega
  have hss := hm.snd_sync hft hiss_max
  dsimp only at hss
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.events_ok with
    ⟨missing, -, -⟩ | ⟨s0, U, -, stream, -⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at hss
    cases hss.1
  have hws := cwndOnly_proj hes
  dsimp only [Fld.holds]
  intro hft' y hlo hhi
  have hs' := hsnd' hft' (by rw [hkm, hki]; exact hiss_max)
  have hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have h := hs'.2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h
  have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
      sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).sent_before (UInt32.ofNat y)) _ _ hws
  have hts' : textStart c' = c.send.iss.val + 1 := by unfold textStart; omega
  have hts : textStart c = c.send.iss.val + 1 := by unfold textStart; omega
  rw [hts'] at hlo hhi
  have hhi2 := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
  have hhi1 := Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _)
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
    hcw, TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range inc.agreed inc.proto x
      _ s0 _ U stream c.send.una.val c'.send.una.val hss.2.1 hnew (by omega) (by omega) y
      (by omega) hhi2, decide_eq_false (show ¬ y < c'.send.max.val by omega)]
  by_cases old : y < c.send.una.val + 2147483648
  · rw [hm.sent_before hft y (by rw [hts]; exact hlo)
      (Nat.lt_min.mpr ⟨by rw [hts]; omega, old⟩)]
    exact decide_eq_false (by omega)
  · exact TcpLayerTopDataProcSnd.sentBefore_false_beyond_half (p := inc.proto) (y := y) stream
      hss.2.1 (by omega) (by omega)

#print axioms synRecv_go_una_max
#print axioms synRecv_go_retrans_sync
#print axioms synRecv_go_retrans_timer_ge_lastSend
#print axioms synRecv_go_last_send_rto
#print axioms synRecv_go_sent_before

end Recv

section Named

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## The match of the processed row -/

/-- The fields of `RowMatchesInc` of the processed SYN-RECEIVED row that are
still named: the owed replies, the RTO (`TcpLayerTopHandshakeSynRecvGoRtt.synRecv_go_rto_sync`
proves it for a reaction whose first entry is the run's own RTT sample), and the
congestion and ECN fields. -/
structure SynRecvGoOpenFields (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  owed_sync : Fld.owed_sync.holds deviceMtu lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds deviceMtu lwB lwE l nm row inc
  cong_sync : Fld.cong_sync.holds deviceMtu lwB lwE l nm row inc
  cubic_sync : Fld.cubic_sync.holds deviceMtu lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds deviceMtu lwB lwE l nm row inc
  /-- the RTO estimate of the processed row (`ProcOut.rto_est`) -/
  rto_est : TcpLayerTopRowRecovery.RtoEst row inc

end Named

section Match

variable {B E : Type}

open TcpLayerTopFrame (Part rowMatchesInc_step)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- Every row part: the processed SYN-RECEIVED row is checked field by field. -/
def synRecvGoChanged : List Part :=
  [.state, .ends, .bound, .now, .opened, .reopenFromTw, .agreed, .offerTs, .ecnEnabled, .ecnState,
    .sendIss, .sendUna, .sendNext, .sendMax, .sendWindow, .sendTaken, .sendEdge, .sendWl, .sendMaxWindow, .sendFin,
    .sendBuffer, .recvNext, .recvEdge, .recvIrs, .recvFin, .recvBuffer, .recvEarly, .recvUrgent,
    .recvUnack, .recvColdUrgent, .recvColdTs, .recvColdFin, .sendColdTs, .sendColdLoss,
    .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed, .nagle, .ccAlgorithm,
    .retransLimits, .retransState, .userTimeoutMs, .keepAliveMs, .reportsEnabled, .tos, .hopLimit,
    .congestion, .cubic, .timersAck, .timersRetransmit, .probesUnanswered, .idle, .lastHeard,
    .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn, .settingsRead,
    .crossing, .resend, .recvColdLast, .recvColdInvalidAck]

end Match

section Proc

variable {M B E Rw Ow : Type}

open TcpLayerTopDataGeneralProcRow (ProcRowOk)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- A burst logs at most one congestion record (`burstEs`). -/
theorem burstEs_one_cong (t : Nat) (r u : Option Nat) (oc : Option CongestionVars) (red : Bool) :
    ∀ i t1 c1, (TcpLayerTopDataGeneralGoAdvReact.burstEs t r u oc red ++ [])[i]? =
        some (.congestion t1 c1) →
      ∀ e ∈ (TcpLayerTopDataGeneralGoAdvReact.burstEs t r u oc red ++ []).take i,
        ∀ t' c', e ≠ .congestion t' c' := by
  intro i t1 c1 hi e he t' c' heq
  subst heq
  cases r <;> cases u <;> cases oc <;> cases red <;>
    simp only [TcpLayerTopDataGeneralGoAdvReact.burstEs, TcpLayerTopDataProcBurst.optEntry,
      TcpLayerTopDataProcBurst.optCwnd, List.append_nil, List.nil_append, List.cons_append,
      Bool.false_eq_true, ↓reduceIte] at hi he <;>
    (rcases i with _ | _ | _ | _ | i) <;> simp at hi he

end Proc
end TcpLayerTopHandshakeSynRecvGoMatch
