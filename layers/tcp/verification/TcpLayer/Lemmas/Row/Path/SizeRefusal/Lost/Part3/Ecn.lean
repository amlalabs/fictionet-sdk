import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Ecn

/-! # The ECN observers and `ecn_sync` across the record after a lost segment

A size refusal taken as a lost segment logs the segment as `.sent` and then,
when a congestion state is in force, the congestion record. The record's
last trigger is the `.sent`, which is no congestion signal
(`congestionSignal`) and no ECN-Echo, so the record is no reduction of
`lastReductionOffset`; it sends no data and is no protocol event. The ICMP
and size refusal versions (`size_reduction_ecn_*`) take the record right
after the path event; these take it right after the `.sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A congestion record right after a `.sent` changes none of the ECN
observers. -/
theorem sent_record_ecn_observers {M : Type}
    (a : Agreed) (pre : List (Entry M)) (tx : Tx) (more : SendMore) (t : Nat)
    (current : CongestionVars) :
    let sent := pre ++ [.sent tx more]
    let after := sent ++ [.congestion t current]
    lastReductionOffset a after = lastReductionOffset a sent ∧
      sentNew a after = sentNew a sent ∧
      ackedStreamOffset a (proj after) = ackedStreamOffset a (proj sent) ∧
      reducedThisWindow a after = reducedThisWindow a sent := by
  intro sent after
  have trigger := lastTrigger_of_getLast
    (tr := sent) (e := .sent tx more) (by simp [sent]) rfl
  have signal : congestionSignal a sent = false := by
    unfold congestionSignal
    rw [trigger]
  have offset : lastReductionOffset a after = lastReductionOffset a sent := by
    change lastReductionOffset a (sent ++ [.congestion t current]) = _
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, signal, Bool.and_false, trigger, Bool.false_or]
    split <;> rfl
  have sentEq : sentNew a after = sentNew a sent :=
    sentNew_snoc_other a sent (.congestion t current) (by intro _ _ h; cases h)
  have acked : ackedStreamOffset a (proj after) = ackedStreamOffset a (proj sent) := by
    change ackedStreamOffset a (proj (sent ++ [.congestion t current])) = _
    rw [TcpLayerTopDataRfc.proj_append]
    change ackedStreamOffset a (proj sent ++ []) = _
    rw [List.append_nil]
  refine ⟨offset, sentEq, acked, ?_⟩
  unfold reducedThisWindow
  rw [offset, sentEq, acked]

/-- The row's `ecn_sync` clause carries over a congestion record appended
right after a `.sent`, the row unchanged. -/
theorem sent_record_ecn_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {mid next : Inc Msg}
    {pre : List (Entry Msg)} {tx : Tx} {more : SendMore} {t : Nat} {current : CongestionVars}
    (before : TcpLayerTopFrame.Fld.holds lwB lwE l nm row mid .ecn_sync)
    (midLog : entries mid.log = pre ++ [.sent tx more])
    (log : entries next.log = entries mid.log ++ [.congestion t current])
    (agreement : next.agreed = mid.agreed) :
    TcpLayerTopFrame.Fld.holds lwB lwE l' nm row next .ecn_sync := by
  change HasFourTuple row.state → _
  intro four
  obtain ⟨ect, mark, required, echo, cwr, pending, reduced, pacing, offsets, bound, marker⟩ :=
    before four
  have protocol : next.proto = mid.proto := by
    change proj (entries next.log) = proj (entries mid.log)
    rw [log, TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  obtain ⟨readOffset, readSends, readAcks, readReduced⟩ :=
    sent_record_ecn_observers mid.agreed pre tx more t current
  rw [← midLog] at readOffset readSends readAcks readReduced
  have readAcksProto : ackedStreamOffset next.agreed next.proto =
      ackedStreamOffset mid.agreed mid.proto := by
    rw [agreement, protocol]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bound, ?_⟩
  · rwa [protocol]
  · rwa [protocol]
  · rwa [protocol]
  · rwa [protocol]
  · rwa [agreement, protocol]
  · rwa [agreement, protocol]
  · rw [agreement, log, readReduced]
    exact reduced
  · intro notTimeWait
    dsimp only
    intro i x m received process marked markable notReduced c currentRecord small noExpiry
    rw [agreement] at notReduced ⊢
    rw [log] at markable notReduced currentRecord received noExpiry ⊢
    have earlier : i < (entries mid.log).length := by
      by_contra outside
      rw [List.getElem?_append_right (by omega)] at received
      have member := List.mem_of_getElem? received
      simp at member
    rw [List.getElem?_append_left earlier] at received
    rw [List.take_append_of_le_length (Nat.le_of_lt earlier)] at markable notReduced currentRecord
    have oldNoExpiry : ∀ j, i < j → j < (entries mid.log).length → ∀ entry,
        (entries mid.log)[j]? = some entry → (entry.ecnHoldExpiry? = none) := by
      intro j afterReceive within entry found
      exact noExpiry j afterReceive (by rw [List.length_append]; omega) entry
        (by rwa [List.getElem?_append_left within])
    have beforeSent : i < pre.length := by
      have found := received
      rw [midLog] at found
      by_contra outside
      rw [List.getElem?_append_right (by omega)] at found
      have member := List.mem_of_getElem? found
      simp at member
    have unchanged :
        rtoAtReaction tcpEndpointConfig.rto mid.agreed (entries mid.log ++ [.congestion t current]) i =
          rtoAtReaction tcpEndpointConfig.rto mid.agreed (entries mid.log) i := by
      rw [midLog, List.append_assoc, List.singleton_append,
        TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ _ rfl beforeSent,
        TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ [] rfl beforeSent]
    rw [unchanged]
    exact pacing notTimeWait i x m received process marked markable notReduced c currentRecord small
      oldNoExpiry
  · rw [readAcksProto, agreement, log, readOffset, readSends]
    exact offsets
  · intro guard off found
    rw [agreement, log, readOffset] at found
    rw [agreement, log, readSends]
    exact marker guard off found

end TcpLayerSizeRefusal
