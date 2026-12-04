import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Close.Pull.Step
import TcpLayer.Lemmas.Data.Reclaim
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Data.HostBurst
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
/-! # TcpLayerTopHandshakeArriveIcmpEnd: the ECN observers, window, ecn_sync and karn_sync after the path reduction -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

/-- Path feedback is neither a new send nor a congestion signal. Even when it
shrinks the native congestion window, it leaves ECN's last reduction alone. -/
theorem path_reduction_ecn_observers {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (error : IcmpError M)
    (current : Option CongestionVars) :
    let after := tr ++ [.icmp t error, .wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t)
    lastReductionOffset a after = lastReductionOffset a tr ∧
      sentNew a after = sentNew a tr ∧ ackedStreamOffset a (proj after) = ackedStreamOffset a (proj tr) ∧
      reducedThisWindow a after = reducedThisWindow a tr := by
  let event : Event := .pathMtuReduced t limit
  let path : Entry M := .wire event
  let feedback := (tr ++ [Entry.icmp t error]) ++ [path]
  have whole : tr ++ [.icmp t error, path] = feedback := by
    simp only [feedback, List.append_assoc, List.cons_append, List.nil_append]
  have offset : lastReductionOffset a feedback = lastReductionOffset a tr := by
    unfold feedback
    rw [lro_snoc_other a _ path (show True from trivial), lro_snoc_other a _ (.icmp t error) trivial]
  have sent : sentNew a feedback = sentNew a tr := by
    unfold feedback
    rw [sentNew_snoc_other a _ path (by intro _ _ h; change Entry.wire _ = _ at h; cases h),
      sentNew_snoc_other a _ (.icmp t error) (by intro _ _ h; cases h)]
  have projection : proj feedback = proj tr ++ [event] := by
    unfold feedback
    rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append]
    change (proj tr ++ []) ++ [event] = proj tr ++ [event]
    rw [List.append_nil]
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
    reducedThisWindow a ((tr ++ [.icmp t error, path]) ++ current.toList.map (Entry.congestion t)) = _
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

/-- The actual path suffix preserves the reduction bit, the window offsets
and the marker's cover (`MarkerCovers`) when the selected row keeps its state,
send positions, negotiated ECN and ECN state. -/
theorem path_reduction_ecn_window {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {error : IcmpError Msg} {current : Option CongestionVars}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (four : HasFourTuple row.state)
    (log : entries next.log = entries old.log ++ [.icmp t error, .wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t))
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
    path_reduction_ecn_observers old.agreed (entries old.log) t limit error current
  refine ⟨?_, reductionWindow_keep offsets ?_ ?_ ?_ (by rw [send]) (by rw [send]) (by rw [ecn])
    (by rw [send]) (fun g => by rwa [state, negotiated] at g) (by rw [send])⟩
  · rw [send, ecn, agreement, log, readReduced]
    exact reduced
  · rwa [agreement, log]
  · rwa [agreement, log]
  · change ackedStreamOffset next.agreed (proj (entries next.log)) = _
    rwa [agreement, log]

#print axioms path_reduction_ecn_observers

#print axioms path_reduction_ecn_window

/-- Path feedback keeps the negotiated ECN state, pending CWR, and the
original pacing deadlines, including an optional native congestion record. -/
theorem path_reduction_ecn_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {error : IcmpError Msg} {current : Option CongestionVars}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (log : entries next.log = entries old.log ++ [.icmp t error, .wire (.pathMtuReduced t limit)] ++
      current.toList.map (Entry.congestion t))
    (agreement : next.agreed = old.agreed)
    (state : after.state = row.state) (send : after.send = row.send) (ecn : after.ecn = row.ecn)
    (negotiated : after.agreed.ecn = row.agreed.ecn) (timers : after.timers = row.timers) :
    TcpLayerTopFrame.Fld.holds lwB lwE l' nm after next .ecn_sync := by
  change HasFourTuple after.state → _
  intro four
  have oldFour : HasFourTuple row.state := by rwa [state] at four
  obtain ⟨ect, mark, required, echo, cwr, pending, _, pacing, _, _⟩ := matched.ecn_sync oldFour
  obtain ⟨window, offsets, bound⟩ :=
    path_reduction_ecn_window matched oldFour log agreement send ecn state negotiated
  let event : Event := .pathMtuReduced t limit
  let suffix : List (Entry Msg) :=
    [.icmp t error, .wire event] ++ current.toList.map (Entry.congestion t)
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
  have syn : peerSyns next.proto = peerSyns old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.peerSyns_quiet quiet _
  have cwrRead : cwrPending next.agreed next.proto = cwrPending old.agreed old.proto := by
    rw [agreement, protocol]
    unfold cwrPending
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have firstSyn : peerSyn next.proto = peerSyn old.proto := by
    unfold peerSyn; rw [rx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, window, ?_, offsets, bound⟩
  · simpa only [ectEver, tx, negotiated] using ect
  · simpa only [ecnMayMark, tx, syn, negotiated] using mark
  · simpa only [ecnRequired, tx, syn, firstSyn, negotiated] using required
  · simpa only [eceOn, rx, ecn] using echo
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
        (entries old.log ++ Entry.icmp t error ::
          (Entry.wire event :: current.toList.map (Entry.congestion t))) i = _
      exact TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ rfl earlier
    rw [unchanged, ecn, timers]
    exact pacing notTimeWait i x m received process marked markable notReduced c currentRecord small oldNoExpiry

#print axioms path_reduction_ecn_sync

theorem path_reduction_karn_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {suffix : List (Entry Msg)}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (state : after.state = row.state) (karn : after.karn = row.karn)
    (una : after.send.una = row.send.una) (max : after.send.max = row.send.max)
    (stamps : after.agreed.stamps = row.agreed.stamps)
    (log : entries next.log = entries old.log ++ suffix) (agreement : next.agreed = old.agreed)
    (noSends : ∀ entry ∈ suffix, ∀ send more, entry ≠ .sent send more) :
    TcpLayerTopFrame.Fld.karn_sync.holds lwB lwE l' nm after next := by
  have sentOnceKept (prior tail : List (Entry Msg))
      (quiet : ∀ entry ∈ tail, ∀ send more, entry ≠ .sent send more)
      (i : Nat) (oldIndex : i < prior.length) (send : Tx) :
      sentOnce old.agreed (prior ++ tail) i send ↔
        sentOnce old.agreed prior i send := by
    induction tail generalizing prior with
    | nil => simp
    | cons entry tail ih =>
      have extended : i < (prior ++ [entry]).length := by simp; omega
      rw [show prior ++ entry :: tail = (prior ++ [entry]) ++ tail by simp]
      exact (ih _ (fun other member => quiet other (by simp [member])) extended).trans
        (TcpLayerTopRowRecovery.sentOnce_snoc_iff (quiet entry (by simp)) oldIndex)
  simp only [TcpLayerTopFrame.Fld.holds, state, karn, una, max, stamps, log, agreement]
  intro four
  obtain ⟨active, inactive, active3⟩ := matched.karn_sync four
  have once (i : Nat) (oldIndex : i < (entries old.log).length)
      (send : Tx) :=
    sentOnceKept (entries old.log) suffix noSends i oldIndex send
  refine ⟨?_, ?_,
    fun hk3a => active3 hk3a⟩
  · intro enabled
    obtain ⟨una, max, i, send, more, before, read, time, stream, single, occupies⟩ :=
      active enabled
    refine ⟨una, max, i, send, more, by simp; omega,
      by rwa [List.getElem?_append_left before], time,
      by rwa [List.take_append_of_le_length (Nat.le_of_lt before)],
      (once i before send).mpr single, occupies⟩
  · intro off disabled i send more inside read stream single y una max covers
    have before : i < (entries old.log).length := by
      by_contra outside
      rw [List.getElem?_append_right (Nat.le_of_not_gt outside)] at read
      exact noSends _ (List.mem_of_getElem? read) send more rfl
    rw [List.getElem?_append_left before] at read
    rw [List.take_append_of_le_length (Nat.le_of_lt before)] at stream
    rcases inactive off disabled i send more before read stream
        ((once i before send).mp single) y una max covers with
      ⟨k, time, sample, after, within, sampleRead⟩ |
      ⟨k, entry, after, within, cancelRead, cancels⟩
    · exact Or.inl ⟨k, time, sample, after, by simp; omega,
        by rwa [List.getElem?_append_left within]⟩
    · refine Or.inr ⟨k, entry, after, by simp; omega,
        by rwa [List.getElem?_append_left within], ?_⟩
      cases entry with
      | sent => rw [List.take_append_of_le_length (Nat.le_of_lt within)]; exact cancels
      | _ => exact cancels

end TcpLayerTopHandshakeArriveIcmpEnd
