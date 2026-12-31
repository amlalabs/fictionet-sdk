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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Recoverable.ConnLogs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeConnRstStep

/-! # Phase 1 (`Handshake`): a bad ACK and its queued reset, as a `TcpTopRel` step

RFC 9293 §3.10.7.3 (SYN-SENT, first check) and §3.10.7.4 (SYN-RECEIVED, fifth
check): "If the segment acknowledgment is not acceptable, form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it." `TcpEffect.takeGeneral` answers such a segment
on the row in slot `at_` by queueing the reset on the host (`owe_with_ts`); the
row keeps every field but `owes`.

`connRst_step_rel`: for a SYN-SENT or SYN-RECEIVED row whose arrival `x` has
`x.d.action = .replyRst`, after `CallsEv.connRstOwe t nm inc.pair x m tx more`
with `tx = replyRstTx net x.seg t stamp hold` (`connRst_step_rel_rstTx`: either
form, `rstTx`), `TcpTopRel` holds, the event is
at the call's clock (`At`) and no deadline is missed (`OnTime`).

Taken from the caller: the facts of the Rust step (the host's owed ring after
`owe_with_ts`, the owed item matching the reset, the row `{ row with owes :=
ow }` in slot `at_`), the arrival's checks (`RecvOk`, the dispatch, the
reading of the `.below` record), the reset's send-side facts (`hold`, its
local address and IP fields), and the state-specific `RowMatchesInc` of the row
against the record's log with the arrival and the reset (`hmatch'`): SYN-SENT
and SYN-RECEIVED keep different row fields in step with the log.
-/

/-- The record's last log after the bad ACK `x` and the reset `tx`. -/
def rstInc (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) : Inc Msg :=
  TcpLayerTopRecoverable.extendLast { inc with own := inc.own ++ [.entry (.received x m)] }
    (.entry (.sent tx more))

theorem rstInc_entries (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    entries (rstInc inc x m tx more).log = entries inc.log ++ [.received x m, .sent tx more] := by
  change entries (inc.carried ++ (inc.own ++ _ ++ _)) = entries (inc.carried ++ inc.own) ++ _
  rw [List.append_assoc, ← List.append_assoc, TcpLayerTopRecoverable.entries_append]
  rfl

/-- The log with the unprocessed arrival and the reset meets the ACK deadlines
the log before it met. -/
theorem ackDeadlines_snoc_rst {l l' : List (CallsEv Msg)} {nm t : Nat} {a : Agreed}
    {P : List Event} {x : Rx} {tx : Tx}
    (hsub : ∀ e ∈ l, e ∈ l') (hne : x.d.action ≠ .process) (hxt : x.t ≤ t) (htx : tx.t ≤ t)
    (hd0 : AckDeadlinesOkCalls l nm a P)
    (hfr0 : ∀ idx r, P[idx]? = some (.received r) → needsAck a (P.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < P.length ∧ P[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (P.take idx) r tx = true) ∨
      AckDeferredBelow l nm r) :
    AckDeadlinesOkCalls l' nm a (P ++ [Event.received x, Event.sent tx]) ∧
    ∀ idx r, (P ++ [Event.received x, Event.sent tx])[idx]? = some (.received r) →
      needsAck a ((P ++ [Event.received x, Event.sent tx]).take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx', idx < k ∧ k < (P ++ [Event.received x, Event.sent tx]).length ∧
        (P ++ [Event.received x, Event.sent tx])[k]? = some (.sent tx') ∧
        tx'.t < r.t + ackDelayMs ∧ acksRx a ((P ++ [Event.received x, Event.sent tx]).take idx) r tx' = true) ∨
      AckDeferredBelow l' nm r := by
  -- A `received` entry of the longer log that needs an ACK is one of `P`.
  have hold : ∀ idx r, (P ++ [Event.received x, Event.sent tx])[idx]? = some (.received r) →
      needsAck a ((P ++ [Event.received x, Event.sent tx]).take idx) r = true →
      idx < P.length ∧ P[idx]? = some (.received r) ∧ needsAck a (P.take idx) r = true := by
    intro idx r hidx hneeds
    by_cases hlt : idx < P.length
    · rw [List.getElem?_append_left hlt] at hidx
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds
      exact ⟨hlt, hidx, hneeds⟩
    · exfalso
      rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hidx
      have hlen : idx - P.length < 2 := by
        have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
      have hk : idx - P.length = 0 ∨ idx - P.length = 1 := by omega
      rcases hk with hk | hk
      · rw [hk] at hidx
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
        subst hidx
        unfold needsAck at hneeds
        rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
        cases hneeds
      · rw [hk] at hidx; simp at hidx
  have hget : ∀ k, k < P.length → (P ++ [Event.received x, Event.sent tx])[k]? = P[k]? :=
    fun k hk => List.getElem?_append_left hk
  have htake : ∀ k, k ≤ P.length → (P ++ [Event.received x, Event.sent tx]).take k = P.take k :=
    fun k hk => List.take_append_of_le_length hk
  -- An entry of the longer log past `P` is at `t`.
  have hlate : ∀ j e, P.length ≤ j → (P ++ [Event.received x, Event.sent tx])[j]? = some e → e.time ≤ t := by
    intro j e hj he
    rw [List.getElem?_append_right hj] at he
    have hlen : j - P.length < 2 := by
      have := (List.getElem?_eq_some_iff.mp he).1; simpa using this
    have hk : j - P.length = 0 ∨ j - P.length = 1 := by omega
    rcases hk with hk | hk
    · rw [hk] at he; simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he; exact hxt
    · rw [hk] at he; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at he
      subst he; exact htx
  refine ⟨?_, ?_⟩
  · intro i j r hij hi hneeds ⟨e, he, hle⟩
    obtain ⟨hil, hi', hneeds'⟩ := hold i r hi hneeds
    by_cases hjl : j < P.length
    · rw [hget j hjl] at he
      rcases hd0 i j r hij hi' hneeds' ⟨e, he, hle⟩ with ⟨k, tx', hik, hkj, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx', hik, hkj, by rw [hget k (Nat.lt_trans hkj hjl)]; exact hk, htk,
          by rw [htake i (Nat.le_of_lt hil)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
    · have het := hlate j e (Nat.le_of_not_lt hjl) he
      rcases hfr0 i r hi' hneeds' (Nat.le_trans hle het) with ⟨k, tx', hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx', hik, by omega, by rw [hget k hkl]; exact hk, htk,
          by rw [htake i (Nat.le_of_lt hil)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
  · intro idx r hidx hneeds hle_t
    obtain ⟨hil, hi', hneeds'⟩ := hold idx r hidx hneeds
    rcases hfr0 idx r hi' hneeds' hle_t with ⟨k, tx', hik, hkl, hk, htk, hacks⟩ | hdb
    · left
      exact ⟨k, tx', hik, by simp; omega, by rw [hget k hkl]; exact hk, htk,
        by rw [htake idx (Nat.le_of_lt hil)]; exact hacks⟩
    · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)

end TcpLayerTopHandshakeConnRstStep
