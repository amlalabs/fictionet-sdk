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
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesKept
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # An ICMP error entry keeps the log observers (`TcpLayerTopHandshakeArriveIcmpKept`)

An `.icmp t err` entry is no protocol event (`proj_snoc_icmp`), no user call and no send.
`icmp_log_kept`: it keeps every group of `icmpKept`, so the match of the row an ICMP error leaves
comes from the frame (`TcpLayerTopFrame.rowMatchesInc_frame_extendLast`), and the step proves
only the fields that read the congestion, ECN, Karn and LISTEN observers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Obs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeArriveIcmp

/-- The groups of log observers an ICMP error entry keeps. -/
def icmpKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd,
   .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance,
   .settingsRead, .ackSince, .windowProbes, .newest, .closures, .cubicCa]

/-- An ICMP error entry of the record keeps every group of `icmpKept`, given the obligations of
the extended log. -/
theorem icmp_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) (t : Nat)
    (err : IcmpError Msg)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.icmp t err]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ∀ o ∈ icmpKept, o.Kept deviceMtu nm l inc
      (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t err)⟩)])
      [Ev.entry (.icmp t err)] := by
  have htr : entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.icmp t err)]).log =
      entries inc.log ++ [.icmp t err] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [.icmp t err]) = proj (entries inc.log) :=
    proj_snoc_icmp (entries inc.log) t err
  have hproto : (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.icmp t err)]).proto =
      inc.proto := by
    show proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.icmp t err)]).log) =
      inc.proto
    rw [htr, hproj]; rfl
  intro o ho
  cases o
  case ackSince =>
    exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
      rw [show entries [Ev.entry (Entry.icmp t err : Entry Msg)] = [.icmp t err] from rfl,
        List.mem_singleton] at he
      subst he; simp [AckSend])
  all_goals first
    | exact False.elim ((by decide : _ ∉ icmpKept) ho)
    | simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto,
        TcpLayerTopFrame.appendOwn_pair]
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact fun _ member => List.mem_append_left _ member
  case awaits =>
    rw [toHostLog_append]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
      ⟨some inc.pair, none, .entry (.icmp t err)⟩ (toHostLog l) rfl
  case live =>
    refine ⟨id, id, id, fun h => ?_, fun h => ?_⟩
    · rw [any_abortCall_snoc_icmp]; exact h
    · rw [connectionLive_snoc_icmp]; exact h
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact fun _ => trivial
  case calls =>
    refine ⟨listening_snoc_icmp _ t err, ?_, any_closeCall_snoc_icmp _ t err, ?_⟩
    · rw [TcpLayerTopFrame.appendOwn_log]; exact listens_snoc_icmp _ t err
    · simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, lastCall_snoc_icmp, and_self]
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, htr, lastCall_snoc_icmp]
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    exact ⟨sendStream_snoc_icmp _ t err, written_snoc_icmp _ t err, sentNew_snoc_icmp _ _ t err,
      receivedStream_snoc_icmp _ t err, urgentEndOffset_snoc_icmp _ t err⟩
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h, fun _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive =>
    have none : TcpLayerTopLogKeepAlive.NoSegment (Entry.icmp t err : Entry Msg) := ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    simp [TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ none,
      TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _ _ _ none]
  case windowProbes =>
    exact TcpLayerTopFrame.windowProbes_keptTo_of_silent [.icmp t err] rfl htr
      (List.forall_mem_singleton.mpr ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩)
  case rto => exact ⟨rtoAfter_snoc_icmp _ _ _ t err,
      TcpLayerRtoWhole.wholeRto_same (rtoAfter_snoc_icmp _ _ _ t err) (by simp [Entry.isRtt]), fun y => lastSend_snoc_icmp _ _ _ t err y⟩
  case stall =>
    refine ⟨by rw [hproj], fun y hout => ⟨stalledSince_snoc_icmp _ _ t err y hout, ?_, ?_⟩⟩
    · exact rtoProbeSince_snoc_keep _ _ _ _ (fun _ _ => nofun) (fun _ _ => nofun) (fun _ _ _ => nofun)
        (fun _ _ => nofun) (probeTransmissions_snoc_icmp _ _ t err y hout)
    · exact fun k hk => TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
        (fun _ he => by
          rw [List.mem_singleton] at he
          subst he
          exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩) hk
  case pfx => exact ⟨_, rfl⟩
  case pathRoom => exact id
  case settingsRead =>
    apply settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) [.icmp t err]
    simp [Entry.setting]
  case closures =>
    exact fun h => h.append_eq rfl rfl (fun e he => by
      rw [List.mem_singleton] at he; subst he; trivial)
  case cubicCa =>
    rw [cubicCaBounds_snoc_quiet _ _ (.icmp t err) (fun _ _ eq => by cases eq)
      (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]

end TcpLayerTopHandshakeArriveIcmp
