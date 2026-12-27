import TcpLayer.Lemmas.Data.EcnRefused
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Input.Observers
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The ECN observers, window and ecn_sync after a size refusal's path reduction

The ICMP versions (`TcpLayerTopHandshakeArriveIcmpEnd.size_reduction_ecn_*`) take the
log suffix `.icmp`, `.pathMtuReduced`, then the congestion record. A size refusal
(`Layer::unsent` with `TooLarge`) logs IP's refusal `.sizeRefusal` in place of the
`.icmp`: the suffix is `.sizeRefusal`, `.pathMtuReduced` and the congestion record. `path_reduction_karn_sync` already takes any
send-free suffix and is used as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerSizeRefusal
open TcpLayerScoreboard (ok_inj)

/-- Path feedback is neither a new send nor a congestion signal. Even when it
shrinks the native congestion window, it leaves ECN's last reduction alone. -/
theorem size_reduction_ecn_observers {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat)
    (current : Option CongestionVars) :
    let after := tr ++ [.wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t)
    lastReductionOffset a after = lastReductionOffset a tr ∧
      sentNew a after = sentNew a tr ∧ ackedStreamOffset a (proj after) = ackedStreamOffset a (proj tr) ∧
      reducedThisWindow a after = reducedThisWindow a tr := by
  let event : Event := .pathMtuReduced t limit
  let path : Entry M := .wire event
  let feedback := tr ++ [path]
  have whole : tr ++ [path] = feedback := rfl
  have offset : lastReductionOffset a feedback = lastReductionOffset a tr := by
    unfold feedback
    rw [lro_snoc_other a _ path (show True from trivial)]
  have sent : sentNew a feedback = sentNew a tr := by
    unfold feedback
    rw [sentNew_snoc_other a _ path (by intro _ _ h; change Entry.wire _ = _ at h; cases h)]
  have projection : proj feedback = proj tr ++ [event] := by
    unfold feedback
    rw [TcpLayerTopDataRfc.proj_append]
    rfl
  have acked : ackedStreamOffset a (proj feedback) = ackedStreamOffset a (proj tr) := by
    rw [projection]
    unfold ackedStreamOffset
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [sndStep, event]
    have unchanged : lt32 (sndState a (proj tr)).una (sndState a (proj tr)).una = false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      simp [UInt32.sub_self]
    simp [unchanged]
  dsimp only
  change _ = _ ∧ _ = _ ∧ _ = _ ∧
    reducedThisWindow a ((tr ++ [path]) ++ current.toList.map (Entry.congestion t)) = _
  rw [whole]
  have suffixOffset :
      lastReductionOffset a (feedback ++ current.toList.map (Entry.congestion t)) =
        lastReductionOffset a tr := by
    cases current with
    | none => simpa using offset
    | some record =>
      change lastReductionOffset a (feedback ++ [.congestion t record]) = _
      have trigger := lastTrigger_of_getLast
        (tr := feedback) (e := path) (by simp [feedback]) (show path.isReaction = false from rfl)
      have signal : congestionSignal a feedback = false := by
        unfold congestionSignal
        rw [trigger]
      unfold lastReductionOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, signal, Bool.and_false, trigger, path, event]
      split <;> exact offset
  have suffixSent : sentNew a (feedback ++ current.toList.map (Entry.congestion t)) = sentNew a tr := by
    cases current with
    | none => simpa using sent
    | some record =>
      change sentNew a (feedback ++ [.congestion t record]) = _
      rw [sentNew_snoc_other a _ (.congestion t record) (by intro _ _ h; cases h)]
      exact sent
  have suffixAcked :
      ackedStreamOffset a (proj (feedback ++ current.toList.map (Entry.congestion t))) =
        ackedStreamOffset a (proj tr) := by
    cases current with
    | none => simpa using acked
    | some record =>
      change ackedStreamOffset a (proj (feedback ++ [.congestion t record])) = _
      rw [TcpLayerTopDataRfc.proj_append]
      change ackedStreamOffset a (proj feedback ++ []) = _
      rwa [List.append_nil]
  refine ⟨suffixOffset, suffixSent, suffixAcked, ?_⟩
  unfold reducedThisWindow
  rw [suffixOffset, suffixSent, suffixAcked]

/-- IP's refusal before the reduction changes none of the ECN observers. -/
theorem size_reduction_ecn_observers_input {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat)
    (current : Option CongestionVars) :
    let after := tr ++ [.sizeRefusal t limit] ++ [.wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t)
    lastReductionOffset a after = lastReductionOffset a tr ∧
      sentNew a after = sentNew a tr ∧ ackedStreamOffset a (proj after) = ackedStreamOffset a (proj tr) ∧
      reducedThisWindow a after = reducedThisWindow a tr := by
  obtain ⟨offset, sent, acked, reduced⟩ :=
    size_reduction_ecn_observers a (tr ++ [.sizeRefusal t limit]) t limit current
  have offset₀ : lastReductionOffset a (tr ++ [.sizeRefusal t limit]) = lastReductionOffset a tr :=
    lro_snoc_other a tr (.sizeRefusal t limit) trivial
  have sent₀ : sentNew a (tr ++ [.sizeRefusal t limit]) = sentNew a tr :=
    sentNew_snoc_other a tr (.sizeRefusal t limit) (fun _ _ h => by cases h)
  have acked₀ : ackedStreamOffset a (proj (tr ++ [.sizeRefusal t limit])) =
      ackedStreamOffset a (proj tr) := by
    rw [proj_snoc_input]
  have reduced₀ : reducedThisWindow a (tr ++ [.sizeRefusal t limit]) = reducedThisWindow a tr := by
    unfold reducedThisWindow
    rw [offset₀, sent₀, acked₀]
  exact ⟨offset.trans offset₀, sent.trans sent₀, acked.trans acked₀, reduced.trans reduced₀⟩

/-- The actual path suffix preserves the reduction bit, the window offsets
and the marker's cover (`MarkerCovers`) when the selected row keeps its state,
send positions, negotiated ECN and ECN state. -/
theorem size_reduction_ecn_window {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {current : Option CongestionVars}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row old)
    (four : HasFourTuple row.state)
    (log : entries next.log = entries old.log ++ [.sizeRefusal t limit] ++
      [.wire (.pathMtuReduced t limit)] ++ current.toList.map (Entry.congestion t))
    (agreement : next.agreed = old.agreed)
    (send : after.send = row.send) (ecn : after.ecn = row.ecn)
    (state : after.state = row.state) (negotiated : after.agreed.ecn = row.agreed.ecn) :
    ((after.send.una.val < after.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd after.send).val ≤ after.ecn.reduced_until.val) →
      reducedThisWindow next.agreed (entries next.log) = true) ∧
    ((after.send.una.val < after.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd after.send).val ≤ after.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset next.agreed (entries next.log) = some off ∧
        (after.send.una.val < after.ecn.reduced_until.val →
          sentNew next.agreed (entries next.log) ≤ off ∨
          ackedStreamOffset next.agreed next.proto +
            (after.ecn.reduced_until.val - after.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd after.send).val ≤ after.ecn.reduced_until.val →
          sentNew next.agreed (entries next.log) ≤ off)) ∧
    after.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling after.send ∧
    TcpLayerTopInv.MarkerCovers (after.agreed.ecn = .On ∨ after.state = .SynSent) next.agreed
      (entries next.log) (TcpLayerTier1.eceDataEnd after.send).val after.send.iss.val
      after.ecn.reduced_until.val := by
  obtain ⟨_, _, _, _, _, _, reduced, _, offsets⟩ := matched.ecn_sync four
  obtain ⟨readOffset, readSends, readAcks, readReduced⟩ :=
    size_reduction_ecn_observers_input old.agreed (entries old.log) t limit current
  refine ⟨?_, reductionWindow_keep offsets ?_ ?_ ?_ (by rw [send]) (by rw [send]) (by rw [ecn])
    (by rw [send]) (fun g => by rwa [state, negotiated] at g) (by rw [send])⟩
  · rw [send, ecn, agreement, log, readReduced]
    exact reduced
  · rwa [agreement, log]
  · rwa [agreement, log]
  · change ackedStreamOffset next.agreed (proj (entries next.log)) = _
    rwa [agreement, log]



/-- Path feedback keeps the negotiated ECN state, pending CWR, and the
original pacing deadlines, including an optional native congestion record. -/
theorem size_reduction_ecn_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {current : Option CongestionVars}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row old)
    (log : entries next.log = entries old.log ++ [.sizeRefusal t limit] ++
      [.wire (.pathMtuReduced t limit)] ++ current.toList.map (Entry.congestion t))
    (agreement : next.agreed = old.agreed)
    (state : after.state = row.state) (send : after.send = row.send) (ecn : after.ecn = row.ecn)
    (negotiated : after.agreed.ecn = row.agreed.ecn) (timers : after.timers = row.timers) :
    TcpLayerTopFrame.Fld.holds deviceMtu lwB lwE l' nm after next .ecn_sync := by
  change HasFourTuple after.state → _
  intro four
  have oldFour : HasFourTuple row.state := by rwa [state] at four
  obtain ⟨ect, mark, required, echo, cwr, pending, _, pacing, _, _⟩ := matched.ecn_sync oldFour
  obtain ⟨window, offsets, bound⟩ :=
    size_reduction_ecn_window matched oldFour log agreement send ecn state negotiated
  let event : Event := .pathMtuReduced t limit
  let suffix : List (Entry Msg) :=
    [.sizeRefusal t limit] ++ [.wire event] ++ current.toList.map (Entry.congestion t)
  have extended : entries next.log = entries old.log ++ suffix := by
    simpa only [suffix, event, List.append_assoc] using log
  have protocol : next.proto = old.proto ++ [event] := by
    change proj (entries next.log) = proj (entries old.log) ++ [event]
    rw [extended, TcpLayerTopDataRfc.proj_append]
    cases current <;> rfl
  have quiet : TcpProtoSpec.Progress.Quiet event := ⟨rfl, rfl⟩
  have tx : txs next.proto = txs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.txs_quiet quiet _
  have rx : rxs next.proto = rxs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.rxs_quiet quiet _
  have mayRead : ecnMayMark next.proto = ecnMayMark old.proto := by
    rw [protocol]
    exact TcpLayerEcnRefused.ecnMayMark_quiet quiet
  have mustRead : ecnRequired next.proto = ecnRequired old.proto := by
    rw [protocol]
    exact TcpLayerEcnRefused.ecnRequired_quiet quiet
  have cwrRead : cwrPending next.agreed next.proto = cwrPending old.agreed old.proto := by
    rw [agreement, protocol]
    unfold cwrPending
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have firstSyn : peerSyn next.proto = peerSyn old.proto := by
    unfold peerSyn; rw [rx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, window, ?_, offsets, bound⟩
  · simpa only [ectEver, tx, negotiated] using ect
  · simpa only [mayRead, negotiated] using mark
  · simpa only [mustRead, firstSyn, negotiated] using required
  · simpa only [eceOn, rx, ecn, state, negotiated] using echo
  · simpa only [cwrRead, ecn] using cwr
  · simpa only [cwrRead, ectEver, tx, ecn] using pending
  · intro notTimeWait
    dsimp only
    intro i x m received process marked markable notReduced c currentRecord small noExpiry
    rw [state] at notTimeWait
    rw [agreement] at notReduced ⊢
    rw [extended] at markable notReduced currentRecord received noExpiry ⊢
    have earlier : i < (entries old.log).length := by
      by_contra outside
      rw [List.getElem?_append_right (by omega)] at received
      have member := List.mem_of_getElem? received
      cases current <;> simp [suffix] at member
    rw [List.getElem?_append_left earlier] at received
    rw [List.take_append_of_le_length (Nat.le_of_lt earlier)] at markable notReduced currentRecord
    have oldNoExpiry : ∀ j, i < j → j < (entries old.log).length → ∀ entry,
        (entries old.log)[j]? = some entry →
        (entry.ecnHoldExpiry? = none) := by
      intro j afterReceive within entry found
      exact noExpiry j afterReceive (by rw [List.length_append]; omega) entry
        (by rwa [List.getElem?_append_left within])
    have unchanged :
        rtoAtReaction tcpEndpointConfig.rto old.agreed (entries old.log ++ suffix) i =
          rtoAtReaction tcpEndpointConfig.rto old.agreed (entries old.log) i := by
      change rtoAtReaction tcpEndpointConfig.rto old.agreed
        (entries old.log ++
          (Entry.sizeRefusal t limit :: Entry.wire event ::
            current.toList.map (Entry.congestion t))) i = _
      exact TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ rfl earlier
    rw [unchanged, ecn, timers]
    exact pacing notTimeWait i x m received process marked markable notReduced c currentRecord small oldNoExpiry

end TcpLayerSizeRefusal
