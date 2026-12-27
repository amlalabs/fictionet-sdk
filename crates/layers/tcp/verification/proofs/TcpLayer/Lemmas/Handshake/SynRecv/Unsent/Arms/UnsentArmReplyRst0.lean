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
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Match
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Rfc
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Lemmas.Frame.V6Device
import TcpLayer.Lemmas.Timers.Waited

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (NonProcRow owing)
open TcpLayerTopHandshakeSynRecvClassifyEnv (refusedRow)
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentArms

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-! # A SYN-RECEIVED row before its SYN,ACK has gone: facts the arrival arms share

The receiver decides on the row read with Timestamps off (`offRow`), since
Timestamps are not in force before the SYN,ACK.

* `tsSync_unsent`: after a received segment the timestamp state still matches
  the row's timestamp fields (only its last-segment time moved,
  `tsState_snoc_unsent`).
* `challengeArrivalOk_off`: a challenge ACK the decision withholds is one the
  row withheld.
* `owe_with_ts_full`: a full reset ring drops the reset and stays as it was.
-/

/-! ## Shared facts -/

/-- After a received segment on a SYN-RECEIVED log with no SYN of ours, the
timestamp state matches the row's timestamp fields, for any clock at or past
the row's. -/
theorem tsSync_unsent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hsr : row.state = .SynReceived)
    (hsyns : ourSyns inc.proto = []) (x : Rx) (n : Nat) (hn : row.now.val ≤ n)
    (hon : row.agreed.stamps = conn.Stamps.On) :
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < n - row.recv_cold.ts_recent_at.val) ∧
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  intro tc htc
  rw [tsState_snoc_unsent _ _ _ (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) hsyns]
    at htc
  cases h0 : tsState inc.agreed inc.proto with
  | none => rw [h0] at htc; cases htc
  | some tc0 =>
    rw [h0] at htc
    obtain rfl := Option.some.inj htc
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hm.ts_sync hft hon).2.2.2.2.2.2 tc0 h0
    exact ⟨a1, a2, a3, fun hv => by have := a4 hv; omega, a5, a6⟩

/-- The withheld challenge flag of the decision read with Timestamps off is
justified by the native result on the row and the current challenge window. -/
theorem challengeArrivalOk_off {B E M : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (bytes : Bytes) (arrival : Arrival) (act : RxAction)
    (queued : List UInt32) (throttled : Bool)
    (localConfig : LocalConfig) (endpoint : EndpointConfig) (agreed : Agreed) (trace : List (Entry M))
    (limit : row.settings.challenge_limit.val = challengeLimitNow endpoint trace)
    (interval : row.settings.challenge_interval_ms.val = challengeIntervalNow endpoint trace)
    (count : row.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince localConfig agreed trace row.incarnation.challenge.window_ms.val)
    (pace : throttled = true → TcpEffect.invalidAckWithinPace row = true →
      invalidAckPaced localConfig agreed (proj trace) row.now.val = true)
    (withheld : throttled = true → ∃ challenged,
      conn.Conn.owe_challenge_ack iR iM eR eM row = ok challenged ∧
      challenged.incarnation.ack_owed = false) :
    ChallengeArrivalOk localConfig endpoint agreed trace
      (openRxWithThrottle (offRow row) row.now.val bytes arrival act false queued none throttled) := by
  by_cases hth : throttled = true
  · apply TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok (c := row) rfl limit interval count
      (pace hth) rfl
    intro suppressed
    obtain ⟨challenged, run, noAck⟩ := withheld suppressed
    obtain ⟨actual, read, sent, challenge, frame, _, _, _, available, _⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM row
    rw [run] at read
    obtain rfl := Result.ok_injective read
    rw [frame] at noAck
    have notSent : sent = false := by
      cases sent with
      | false => rfl
      | true => cases noAck
    exact available.symm.trans notSent
  · have hthf : throttled = false := Bool.eq_false_iff.mpr hth
    simp [ChallengeArrivalOk, openRxWithThrottle, openRx, hthf, TcpLayerTopDataGeneralRx.rxReplyPaced]

variable {M Bf Rn Rw Ow : Type}

/-! ## SEG.ACK = 0 before the SYN,ACK: `<SEQ=0><CTL=RST>` -/

/-- `owe_with_ts` on a full reset ring writes back the ring as it was. -/
theorem owe_with_ts_full {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (hfull : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (quiet : reply ≠ .Advise := by nofun) :
    ∃ o, Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok { s with owed := o } ∧
      (owedLaw laws).view o = (owedLaw laws).view s.owed := by
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hge : Slice.len ((owedLaw laws).view s.owed) ≤ s.owed_len := by
    rw [hfull]
  cases reply with
  | None => exact ⟨s.owed, (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
      (.none rfl), rfl⟩
  | Advise => exact absurd rfl quiet
  | Reset sq => exact ⟨_, (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
      (.reset (r := (false, _)) rfl (.full hmut hge)), hback _ rfl⟩
  | ResetAck ak => exact ⟨_, (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
      (.resetAck (r := (false, _)) rfl (.full hmut hge)), hback _ rfl⟩

#print axioms tsSync_unsent
#print axioms challengeArrivalOk_off

end TcpLayerTopHandshakeSynRecvUnsentArms
