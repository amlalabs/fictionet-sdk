import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Sack.DupAcks

/-! # When the log leaves Limited Transmit open (`LtOpen`)

The rule allows a Limited Transmit send (`limitedTransmitAllowed`), and no arrival that starts
fast recovery waits for its congestion record. The second part keeps the first: that record
would turn `inRecovery` on. -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- An entry that is no receipt and no timeout keeps the duplicate-ACK count. -/
theorem dupAcks_snoc_nonrx (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hr : ∀ x m, e ≠ .received x m) (ht : ∀ t, e ≠ .timerExpired t) :
    dupAcks a (tr ++ [e]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | _ => rfl

theorem newSackInfo_snoc_received (a : Agreed) (tr : List (Entry Msg)) (rx : Rx) (m : RecvMore) :
    newSackInfo a (tr ++ [.received rx m]) =
      if isDuplicateAck a (proj tr) rx || isSackDupAck a tr rx then isSackDupAck a tr rx
      else newSackInfo a tr := by
  unfold newSackInfo
  simp only [TcpLayerUser.prefixes_snoc, List.filter_append]
  cases duplicate : isDuplicateAck a (proj tr) rx <;> cases news : isSackDupAck a tr rx <;>
    simp [dupAckEntry, duplicate, news]

theorem newSackInfo_snoc_not_received (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : ∀ x m, e ≠ .received x m) : newSackInfo a (tr ++ [e]) = newSackInfo a tr := by
  unfold newSackInfo
  dsimp only
  rw [TcpLayerUser.prefixes_snoc, List.filter_append]
  cases e with
  | received x m => exact absurd rfl (h x m)
  | _ => simp [dupAckEntry]

/-- What `limitedTransmitAllowed` reads of a log. -/
theorem limitedTransmitAllowed_congr {a : Agreed} {tr tr' : List (Entry Msg)}
    (recovery : inRecovery a tr' = inRecovery a tr) (dups : dupAcks a tr' = dupAcks a tr)
    (sackDups : sackDupAcks a tr' = sackDupAcks a tr)
    (sack : sackAgreed (proj tr') = sackAgreed (proj tr))
    (news : newSackInfo a tr' = newSackInfo a tr) :
    limitedTransmitAllowed a tr' = limitedTransmitAllowed a tr := by
  simp only [limitedTransmitAllowed, recovery, dups, sackDups, sack, news]

/-- The rule allows a Limited Transmit send, and the last trigger starts no fast recovery. -/
def LtOpen (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  limitedTransmitAllowed a tr = true ∧ fastRetransmitRecord a tr = false

/-- An entry that is no arrival, no timeout and no loss detection, and keeps the SACK agreement,
keeps Limited Transmit open. -/
theorem LtOpen.snoc {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg} (h : LtOpen a tr)
    (rx : ∀ x m, e ≠ .received x m) (timer : ∀ t, e ≠ .timerExpired t)
    (loss : ∀ t y, e ≠ .lossDetected t y)
    (sack : sackAgreed (proj (tr ++ [e])) = sackAgreed (proj tr)) : LtOpen a (tr ++ [e]) := by
  have recovery : inRecovery a (tr ++ [e]) = inRecovery a tr := by
    unfold inRecovery
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | received x m => exact absurd rfl (rx x m)
    | timerExpired t => exact absurd rfl (timer t)
    | congestion t c => simp [h.2]
    | _ => rfl
  refine ⟨(limitedTransmitAllowed_congr recovery (dupAcks_snoc_nonrx a tr e rx timer)
    (TcpLayerTopRowSackDup.sackDupAcks_snoc_nonrx a tr e rx timer) sack
    (newSackInfo_snoc_not_received a tr e rx)).trans h.1, ?_⟩
  cases reaction : e.isReaction with
  | true => rw [fastRetransmitRecord_snoc_reaction a tr e reaction]; exact h.2
  | false =>
    unfold fastRetransmitRecord
    rw [lastTrigger_of_getLast List.getLast?_concat reaction]
    cases e with
    | received x m => exact absurd rfl (rx x m)
    | lossDetected t y => exact absurd rfl (loss t y)
    | _ => rfl

end TcpLayerTopRowRecovery
