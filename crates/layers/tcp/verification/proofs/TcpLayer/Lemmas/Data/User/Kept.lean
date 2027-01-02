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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Frame.WindowProbesKept
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # A SEND or RECEIVE call keeps the log observers (`TcpLayerTopDataUserKept`)

A SEND or RECEIVE call, taken or refused (`IsDataUserEntry`), is no protocol event, no setting
and no send. `dataUser_log_kept`: it keeps every group of `dataUserKept`, so the match of the row
it leaves comes from the frame (`TcpLayerTopFrame.rowMatchesInc_frame_extendLast`); the step
proves only the fields that read the streams, the congestion, ECN and Karn observers, the LISTEN
observers, or a row part it changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRfc TcpLayerTopDataUserHelpers
open TcpLayerTopFrame (Obs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataUserKept

/-- The groups of log observers a SEND or RECEIVE call keeps. -/
def dataUserKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd,
   .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance,
   .settingsRead, .ackSince, .windowProbes, .newest, .closures, .cubicCa, .invalidAckAt]

/-- A SEND or RECEIVE call of the record keeps every group of `dataUserKept`, given the
obligations of the extended log. -/
theorem dataUser_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) {e : Entry Msg}
    (he : IsDataUserEntry e)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [e]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ∀ o ∈ dataUserKept, o.Kept deviceMtu nm l inc (l ++ [.host (.conn nm ⟨none, none, .entry e⟩)])
      [Ev.entry e] := by
  have htr : entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry e]).log =
      entries inc.log ++ [e] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [e]) = proj (entries inc.log) :=
    proj_snoc_dataUser (entries inc.log) he
  have hproto : (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry e]).proto = inc.proto := by
    show proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry e]).log) = inc.proto
    rw [htr, hproj]; rfl
  have hmeta := dataUser_preserves_meta tcpEndpointConfig inc.agreed inc.log inc.start.isReopened he
  dsimp only at hmeta
  rw [entries_snoc_entry] at hmeta
  obtain ⟨-, hnagle, hreports, hdiffserv, httl, hpassive, hlistening, hlistens, hlive, hclose,
    habort⟩ := hmeta
  obtain ⟨hcubic, hr2, huser, hkeep, -⟩ :=
    dataUser_preserves_extra tcpEndpointConfig inc.agreed (entries inc.log) he
  have hrr := retrans_rto_snoc_dataUser tcpEndpointConfig.rto inc.agreed (entries inc.log) he
  have hnr : ∀ x m, e ≠ .received x m := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      intro _ _ h <;> cases h
  have hnc : ∀ t c, e ≠ .congestion t c := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      intro _ _ h <;> cases h
  have hnt : ∀ t, e ≠ .timerExpired t := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      intro _ h <;> cases h
  have notSent : ∀ x m, e ≠ .sent x m := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      intro _ _ h <;> cases h
  have hset : e.setting = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hack : AckSend e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  intro o ho
  cases o
  case ackSince =>
    exact TcpLayerTopFrame.Obs.ackSince_kept (fun e' he' => by
      rw [show entries [Ev.entry e] = [e] from rfl, List.mem_singleton] at he'
      subst he'; exact hack)
  all_goals first
    | exact False.elim ((by decide : _ ∉ dataUserKept) ho)
    | simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto,
        TcpLayerTopFrame.appendOwn_pair]
  case newest => exact fun _ h => h
  case invalidAckAt => exact fun _ _ => trivial
  case names =>
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact fun _ member => List.mem_append_left _ member
  case awaits =>
    rw [toHostLog_append]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm ⟨none, none, .entry e⟩ (toHostLog l)
      (by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
  case live =>
    refine ⟨id, id, id, fun h => ?_, fun h => ?_⟩
    · rw [habort]; exact h
    · rw [hlive]; exact h
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact fun _ => trivial
  case calls =>
    rw [TcpLayerTopFrame.appendOwn_log]
    exact ⟨hlistening, hlistens, hclose, hnagle, hcubic, hr2, huser, hkeep, hreports, hdiffserv,
      httl, hpassive⟩
  case released =>
    rw [TcpLayerTopFrame.appendOwn_log]
    exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (by
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        intro _ h <;> cases h)
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h, fun _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive =>
    exact ⟨TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ ⟨notSent, hnr⟩,
      TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _ _ _ ⟨notSent, hnr⟩, trivial⟩
  case windowProbes =>
    exact TcpLayerTopFrame.windowProbes_kept_snoc
      (by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
      (by rw [hproj]; rfl) hreports
  case rto => exact ⟨hrr.2.2.2.1, TcpLayerRtoWhole.wholeRto_same hrr.2.2.2.1 (by
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        simp [Entry.isRtt]), hrr.2.2.2.2⟩
  case stall =>
    refine ⟨by rw [hproj], fun y hout => ⟨hrr.1 y hout, hrr.2.1 y hout, fun k hk => ?_⟩⟩
    exact TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
      (fun _ h => by
        rw [List.mem_singleton] at h
        subst h
        exact TcpLayerTopRowsInvPlusSteps.quiet_of_dataUser he) hk
  case pfx => exact ⟨_, rfl⟩
  case pathRoom => exact id
  case settingsRead =>
    apply settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) [e]
    simp [hset]
  case closures =>
    exact fun h => h.append_eq rfl rfl (fun e' he' => by
      rw [List.mem_singleton] at he'; subst he'; exact TcpLayerTopStreamClosed.quiet_of_dataUser he)
  case cubicCa =>
    rw [cubicCaBounds_snoc_quiet _ _ e hnr hnc hnt]

end TcpLayerTopDataUserKept
