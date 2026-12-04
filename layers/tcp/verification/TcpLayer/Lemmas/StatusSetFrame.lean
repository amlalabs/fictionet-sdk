import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry

/-! # A STATUS or setting call through the frame (`TcpLayerTopStatusSetFrame`)

A STATUS call or a setting (`IsStatusOrSetting`) is no protocol event and no send; it changes
only the setting reads of the log. `statusSet_log_kept`: it keeps every group of `statusSetKept`.
The row step it makes (`RowStepOk`) changes only the parts in `statusSetChanged`
(`statusSet_parts_same`). The match of the row after it comes from the frame
(`TcpLayerTopFrame.rowMatchesInc_frame_extendLast`); the step proves the fields that read the
calls and setting observers, the congestion, ECN, Karn and LISTEN observers, or a changed part. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace (IsStatusOrSetting)
open TcpLayerTopFrame (Obs Part)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStatusSetFrame

open TcpLayerTopHandshakeStatusSet

/-- The groups of log observers a STATUS or setting call keeps. -/
def statusSetKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .syns, .stateFlags, .snd, .streams,
   .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance, .ackSince,
   .probeLatch, .newest, .closures, .cubicCa]

/-- A STATUS or setting call of the record keeps every group of `statusSetKept`, given the
obligations of the extended log. -/
theorem statusSet_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) (t : Nat)
    {uc : UserCall} (huc : IsStatusOrSetting uc)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t uc]) inc.start.isReopened) :
    ∀ o ∈ statusSetKept, o.Kept nm l inc
      (l ++ [.host (.conn nm ⟨none, none, .entry (.user t uc)⟩)]) [Ev.entry (.user t uc)] := by
  have hnc : uc ≠ .close := ne_close_of_isStatusOrSetting huc
  have htr : entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.user t uc)]).log =
      entries inc.log ++ [.user t uc] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [.user t uc]) = proj (entries inc.log) :=
    TcpLayerTopHandshakeUserTrace.proj_snoc_user _ t uc hnc
  have hproto : (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.user t uc)]).proto =
      inc.proto := by
    show proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.user t uc)]).log) =
      inc.proto
    rw [htr, hproj]; rfl
  have habort : Entry.abortCall (Entry.user t uc : Entry Msg) = false := by
    cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hquiet : TcpLayerTopRowRecovery.Quiet (Entry.user t uc : Entry Msg) :=
    ⟨Or.inl (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl),
      fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  intro o ho
  cases o
  case ackSince =>
    exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
      rw [show entries [Ev.entry (Entry.user t uc : Entry Msg)] = [.user t uc] from rfl,
        List.mem_singleton] at he
      subst he; rfl)
  all_goals first
    | exact False.elim ((by decide : _ ∉ statusSetKept) ho)
    | simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto,
        TcpLayerTopFrame.appendOwn_pair]
  case probeLatch => exact id
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact fun _ member => List.mem_append_left _ member
  case awaits =>
    rw [toHostLog_append]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm ⟨none, none, .entry (.user t uc)⟩ (toHostLog l)
      (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
  case live =>
    refine ⟨id, id, id, fun h => ?_, fun h => ?_⟩
    · rw [List.any_append]; simp [h, habort]
    · rw [connectionLive_snoc_status_or_setting _ _ _ t uc huc]; exact h
  case obl => exact fun _ => obligations
  case bytesSent => exact fun _ => trivial
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    exact ⟨sendStream_snoc_status_or_setting _ t uc huc, written_snoc_status_or_setting _ t uc huc,
      sentNew_snoc_status_or_setting _ _ t uc, receivedStream_snoc_status_or_setting _ t uc huc,
      urgentEndOffset_snoc_status_or_setting _ t uc huc⟩
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case rto => exact ⟨rtoAfter_snoc_user _ _ _ t uc hnc, fun y => lastSend_snoc_user _ _ _ y t uc⟩
  case stall =>
    refine ⟨by rw [hproj], fun y hout => ⟨stalledSince_snoc_user _ _ y t uc hnc hout, ?_, ?_⟩⟩
    · exact rtoProbeSince_snoc_keep _ _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (probeTransmissions_snoc_user _ _ y t uc hnc hout)
    · exact fun k hk => TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
        (fun _ he => by rw [List.mem_singleton] at he; subst he; exact hquiet) hk
  case pfx => exact ⟨_, rfl⟩
  case pathRoom => exact id
  case closures =>
    exact fun h => h.append_eq rfl rfl (fun e he => by
      rw [List.mem_singleton] at he; subst he; trivial)
  case cubicCa =>
    rw [cubicCaBounds_snoc_quiet _ _ (.user t uc) (fun _ _ eq => by cases eq)
      (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]

/-- The row parts a STATUS or setting call can change (`RowStepOk`): the settings and what
reads them, the SYN timestamp offer, the ECN enablement, the CUBIC state, the keep-alive and
idle clocks, and the R1-advised flag (in `retransState`). -/
def statusSetChanged : List Part :=
  [.offerTs, .ecnEnabled, .nagle, .ccAlgorithm, .retransLimits, .userTimeoutMs, .keepAliveMs,
   .reportsEnabled, .tos, .hopLimit, .cubic, .idle, .lastHeard, .keepAliveFrom, .keepAliveOwed,
   .probesUnanswered, .outstandingSince, .settingsRead, .retransState]

/-- A STATUS or setting call keeps every row part outside `statusSetChanged`. -/
theorem statusSet_parts_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {t : Nat}
    (hstep : RowStepOk row row' t) (hnow_ge : row.now.val ≤ row'.now.val) :
    ∀ p, p ∉ statusSetChanged → p.Same row row' := by
  have hpres := hstep.preserves
  have c0 : row'.send_cold.crossing = row.send_cold.crossing := congrArg (·.crossing) hpres.send_cold
  have c1 : row'.send_cold.ts_bytes = row.send_cold.ts_bytes := congrArg (·.ts_bytes) hpres.send_cold
  have c2 : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at :=
    congrArg (·.ts_bytes_at) hpres.send_cold
  have c3 : row'.send_cold.loss_flight = row.send_cold.loss_flight :=
    congrArg (·.loss_flight) hpres.send_cold
  have c4 : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget :=
    congrArg (·.ep_seg_budget) hpres.send_cold
  have c5 : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent :=
    congrArg (·.ep_seg_sent) hpres.send_cold
  have c6 : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq :=
    congrArg (·.ep_last_seq) hpres.send_cold
  have c7 : (row'.send_cold.ep_min_until, row'.send_cold.ep_round_until) =
      (row.send_cold.ep_min_until, row.send_cold.ep_round_until) :=
    congrArg (fun s => (s.ep_min_until, s.ep_round_until)) hpres.send_cold
  have c8 : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start :=
    congrArg (·.prev_loss_start) hpres.send_cold
  have c9 : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end :=
    congrArg (·.prev_loss_end) hpres.send_cold
  have c10 : row'.send_cold.urgent = row.send_cold.urgent := congrArg (·.urgent) hpres.send_cold
  have c11 : row'.send_cold.urgent_active = row.send_cold.urgent_active :=
    congrArg (·.urgent_active) hpres.send_cold
  intro p hp
  cases p <;> first
    | exact False.elim (hp (by decide))
    | exact hnow_ge
    | exact hpres.resend
    | exact hstep.karn_eq
    | exact ⟨hstep.has_rx_ack, hstep.last_rx_ack⟩
    | exact ⟨hstep.ecn_ece, hstep.ecn_cwr, hstep.ecn_red, hstep.ecn_th⟩
    | (simp only [Part.Same, hpres.state, hpres.ends, hpres.bound, hpres.agreed, hpres.send,
        hpres.timer_ack, hpres.recv, hpres.recv_cold, hpres.opened, hpres.congestion,
        hstep.probe_ans_eq, hpres.reopen, hpres.ack_owed, hpres.last_ack_sent, hpres.send_buffer,
        hpres.recv_buffer, hpres.timer_retx, hpres.rtt, hpres.retrans_probe_at, hpres.early,
        hpres.ts_recent, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, and_self])

end TcpLayerTopStatusSetFrame
