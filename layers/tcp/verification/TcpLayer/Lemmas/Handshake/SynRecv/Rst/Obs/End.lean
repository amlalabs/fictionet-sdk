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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # What a reset changes in the endpoint log, read by each observer

The endpoint-log (`List (Entry M)`) counterparts of
`TcpLayerTopHandshakeSynRecvRstObs`: appending `.sent x m` for a quiet reset
`x` leaves the connection settings, the user calls, the send and receive
streams, the congestion state, the RTO state and the retransmission
observers as they were (the last ones for positions still outstanding).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakeSynRecvRstObs TcpProtoSpec.HostForm
open TcpLayerTopTimersSendRfc (rxs_snoc_sent peerSyn_snoc_sent)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstObsEnd

variable {M : Type}

theorem proj_snoc_sent (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    proj (tr ++ [.sent x m]) = proj tr ++ [.sent x] := by
  unfold proj; rw [List.filterMap_append]; rfl

theorem entries_snoc_sent (l : List (Ev M)) (x : Tx) (m : SendMore) :
    entries (l ++ [.entry (.sent x m)]) = entries l ++ [.sent x m] := by
  exact TcpLayerTopDataRfc.entries_snoc_entry l (.sent x m)

section quiet

variable (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore) (hq : QuietRst x)
include hq

omit hq in
theorem ended_snoc_quiet (hnar : awaitingRstClose (proj tr) = false) :
    ended (proj (tr ++ [.sent x m])) = ended (proj tr) := by
  rw [proj_snoc_sent, TcpLayerTopTimersSendRfc.ended_snoc_sent, hnar, Bool.or_false]

omit hq in
theorem lastCall_snoc_sent {α : Type} (f : UserCall → Option α) :
    lastCall (tr ++ [.sent x m]) f = lastCall tr f :=
  lastCall_snoc_nonUser tr _ (fun _ _ h => by cases h) f

omit hq in
theorem listens_snoc_sent (l : List (Ev M)) : listens (l ++ [.entry (.sent x m)]) = listens l := by
  unfold listens; rw [entries_snoc_sent, lastCall_snoc_sent]

theorem settings_observers_snoc_quiet (cfg : EndpointConfig)
    (hnar : awaitingRstClose (proj tr) = false) :
    nagleOn cfg (tr ++ [.sent x m]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.sent x m]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.sent x m]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.sent x m]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.sent x m]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.sent x m]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.sent x m]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.sent x m]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.sent x m]) = openedPassively tr ∧
    listening (tr ++ [.sent x m]) = listening tr ∧
    (tr ++ [Entry.sent x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.sent x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [.sent x m]) f = lastCall tr f :=
    fun f => lastCall_snoc_sent tr x m f
  have settings (defaults : Settings) :
      Settings.read defaults (tr ++ [.sent x m]) = Settings.read defaults tr := by
    simp only [Settings.read, hlc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [nagleOn, settingsNow, hlc]
  · unfold cubicOn; rw [settings]
  · simp only [r2Now, settingsNow, hlc]
  · unfold userTimeoutNow; rw [settings]
  · simp only [keepAliveNow, settingsNow, hlc]
  · simp only [reportsOn, settingsNow, hlc]
  · simp only [diffservNow, settingsNow, hlc]
  · simp only [ttlNow, settingsNow, hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening
    rw [hlc, ended_snoc_quiet tr x m hnar, proj_snoc_sent, peerSyn_snoc_sent,
      ourSyns_snoc_quiet (proj tr) x hq]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

theorem connectionLive_snoc_quiet (reopened : Bool) (hnar : awaitingRstClose (proj tr) = false) :
    connectionLive a (tr ++ [.sent x m]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [ended_snoc_quiet tr x m hnar, proj_snoc_sent, phase_snoc_quiet a (proj tr) x hq,
    List.any_append]
  simp [Entry.openCall]

theorem stream_calls_snoc_quiet :
    sendStream (tr ++ [.sent x m]) = sendStream tr ∧
    written (tr ++ [.sent x m]) = written tr ∧
    sentNew a (tr ++ [.sent x m]) = sentNew a tr ∧
    receivedStream (tr ++ [.sent x m]) = receivedStream tr := by
  have hss : sendStream (tr ++ [.sent x m]) = sendStream tr := by
    unfold sendStream; simp [List.filterMap_append]
  refine ⟨hss, ?_, ?_, ?_⟩
  · unfold written; rw [hss]
  · unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]
    simp [newOctets, streamSend_quiet a x hq]
  · unfold receivedStream; simp [List.filterMap_append]

theorem cong_observers_snoc_quiet :
    congestionNow (tr ++ [.sent x m]) = congestionNow tr ∧
    dupAcks a (tr ++ [.sent x m]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.sent x m]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.sent x m]) = lossEpisode a tr ∧
    rtoRecoveryPoint a (tr ++ [.sent x m]) = rtoRecoveryPoint a tr ∧
    reducedThisWindow a (tr ++ [.sent x m]) = reducedThisWindow a tr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold congestionNow; simp
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [streamSend_quiet a x hq]
    cases (List.foldl _ (none, none) (prefixes tr)) with
    | mk o1 o2 => cases o1 <;> cases o2 <;> rfl
  · unfold rtoRecoveryPoint; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · unfold reducedThisWindow
    have hlo : lastReductionOffset a (tr ++ [.sent x m]) = lastReductionOffset a tr := by
      unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
    have hao : ackedStreamOffset a (proj (tr ++ [.sent x m])) = ackedStreamOffset a (proj tr) := by
      rw [proj_snoc_sent]; exact ackedStreamOffset_snoc_quiet a (proj tr) x hq
    rw [hlo, hao, (stream_calls_snoc_quiet a tr x m hq).2.2.1]

omit hq in
theorem lastReductionOffset_snoc_sent :
    lastReductionOffset a (tr ++ [.sent x m]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl

omit hq in
theorem urgentEndOffset_snoc_sent : urgentEndOffset (tr ++ [.sent x m]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem retrans_rto_snoc_quiet (p : RtoProfile) :
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      stalledSince a (tr ++ [Entry.sent x m]) y = stalledSince a tr y) ∧
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      probeTransmissions a (tr ++ [Entry.sent x m]) y = probeTransmissions a tr y) ∧
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      transmissions a (tr ++ [Entry.sent x m]) y = transmissions a tr y) ∧
    (∀ y k, outstanding (sndState a (proj tr)) y = true →
      sameStall a tr y k tr.length → sameStall a (tr ++ [Entry.sent x m]) y k (tr ++ [Entry.sent x m]).length) ∧
    rtoAfter p a (tr ++ [Entry.sent x m]) = rtoAfter p a tr ∧
    (∀ y, lastSend p a (tr ++ [Entry.sent x m]) y = lastSend p a tr y) := by
  have hss := streamSend_quiet a x hq
  have hsnd : sndState a (proj (tr ++ [Entry.sent x m])) = sndState a (proj tr) := by
    rw [proj_snoc_sent]; exact sndState_snoc_quiet a (proj tr) x hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hss]
  · intro y _
    unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hss]
  · intro y _
    unfold transmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hss]
  · intro y k hout ⟨hk, hmid, hrx⟩
    have hlen : (tr ++ [Entry.sent x m]).length = tr.length + 1 := by simp
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m0 hl1 hl2 hl => ?_⟩
    · have htake_end : sndState a (proj ((tr ++ [Entry.sent x m]).take (tr ++ [Entry.sent x m]).length)) =
          sndState a (proj tr) := by
        rw [List.take_length]; exact hsnd
      rw [htake_end]
      rcases Nat.lt_or_eq_of_le (show l ≤ tr.length + 1 by omega) with hlt | heq
      · have hle : l ≤ tr.length := by omega
        rw [List.take_append_of_le_length hle]
        have := hmid l hl1 hle
        rw [List.take_length] at this; exact this
      · rw [heq, ← hlen, List.take_length, hsnd]; exact ⟨hout, rfl⟩
    · intro hack hproc
      have hlt : l < tr.length := by
        by_contra hge
        have heq : l = tr.length := by omega
        subst heq; simp at hl
      rw [List.getElem?_append_left hlt] at hl
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_append_of_le_length (by omega)]
      exact hrx l r m0 hl1 hlt hl hack hproc
  · unfold rtoAfter
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold rtoStep; dsimp only
    rw [proj_snoc_sent, established_snoc_quiet a (proj tr) x hq]
    cases established a (proj tr) <;> simp
  · intro y
    unfold lastSend
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hss]

end quiet

end TcpLayerTopHandshakeSynRecvRstObsEnd
