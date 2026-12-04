import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard

/-! # The fast-recovery budget gate's row clauses (`FastGate`)

The row clauses a send in fast recovery needs for the RFC 5681 section 4.3 round budget
(`hgate_of_fast_plan`), carried in `RowRecovery.fast_gate`:

* SND.NXT below SND.MAX only after a retransmission timeout pulled it back: then `recover`
  is SND.MAX - 1 (the timeout's `recover`; SND.MAX does not move until SND.NXT reaches it).
  So no loss entry happens there (both need SND.UNA past `recover`).
* Outside SYN-SENT, SACK agreed means repair by the scoreboard (`opened`).
* A Limited Transmit credit only with `COLD_LIMITED` set (`duplicate` sets both,
  `clear_limited_transmit` clears both): a loss entry that clears the credit through
  `clear_limited_transmit` leaves none.
* In fast recovery: SND.NXT = SND.MAX, no Limited Transmit credit, a round budget of at
  least one segment, a `Lost` resend only with budget left, a `First` resend only with
  budget left or after a partial ACK without SACK, and a partial ACK seen only after an
  ACK of new data in this episode (`SeenAck`, the term of `partialAckResend`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- An ACK of new data in the log inside the active loss episode: the any-range term of
`partialAckResend` read at the end of the log. -/
def SeenAck (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  (List.range tr.length).any (fun j =>
    match tr[j]? with
    | some (.received y _) =>
        acksNew a (proj (tr.take j)) y &&
          (lossEpisode a (tr.take j)).1.isSome &&
          lossEpisodeStart a (tr.take j) == lossEpisodeStart a tr
    | _ => false) = true

/-- The budget gate's row clauses. -/
def FastGate {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    (row.send.next ≠ row.send.max → row.congestion.recover.val + 1 = row.send.max.val) ∧
    (row.state ≠ .SynSent → row.agreed.sack = .On → row.congestion.repair = .Sack) ∧
    (row.send_cold.limited_credit ≠ 0#u8 → (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) ∧
    (row.congestion.recovery = .Fast →
      row.send.next = row.send.max ∧
      row.send_cold.limited_credit = 0#u8 ∧
      0 < row.send_cold.ep_seg_budget.val ∧
      (row.incarnation.resend = .Lost →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val) ∧
      (row.incarnation.resend = .First →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val ∨
        (row.congestion.repair = .Partial ∧ row.send_cold.ep_partial = .Seen)) ∧
      (row.send_cold.ep_partial = .Seen → established inc.agreed inc.proto = true →
        SeenAck inc.agreed (entries inc.log)))

/-! ## The log side -/

/-- The episode's opening is kept by an entry after which an episode is still active. -/
theorem lossEpisodeStart_snoc_of_some (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h0 : (lossEpisode a tr).1.isSome = true)
    (h1 : (lossEpisode a (tr ++ [e])).1.isSome = true) :
    lossEpisodeStart a (tr ++ [e]) = lossEpisodeStart a tr := by
  unfold lossEpisodeStart
  simp only [h0, h1, ↓reduceIte]
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append]
  have hne : (lossEpisode a tr).1 ≠ none := fun h => by rw [h] at h0; cases h0
  cases e <;> simp [hne]

/-- An entry that keeps the loss episode and is no loss detection keeps its opening. -/
theorem lossEpisodeStart_snoc_of_eq (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (ep : lossEpisode a (tr ++ [e]) = lossEpisode a tr)
    (notLoss : ∀ t y, e ≠ .lossDetected t y) :
    lossEpisodeStart a (tr ++ [e]) = lossEpisodeStart a tr := by
  unfold lossEpisodeStart
  rw [ep, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append]
  cases e with
  | lossDetected t y => exact absurd rfl (notLoss t y)
  | _ => simp

/-- An entry that keeps the active episode (its first component) and is no loss detection
keeps its opening. -/
theorem lossEpisodeStart_snoc_of_fst_eq (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (ep : (lossEpisode a (tr ++ [e])).1 = (lossEpisode a tr).1)
    (notLoss : ∀ t y, e ≠ .lossDetected t y) :
    lossEpisodeStart a (tr ++ [e]) = lossEpisodeStart a tr := by
  unfold lossEpisodeStart
  rw [ep, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.filter_append]
  cases e with
  | lossDetected t y => exact absurd rfl (notLoss t y)
  | _ => simp

/-- `SeenAck` over a longer log whose episode opening is the same. -/
theorem SeenAck.append {a : Agreed} {tr es : List (Entry Msg)} (h : SeenAck a tr)
    (start : lossEpisodeStart a (tr ++ es) = lossEpisodeStart a tr) :
    SeenAck a (tr ++ es) := by
  unfold SeenAck at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨j, hj, hv⟩ := h
  have hlt : j < tr.length := List.mem_range.mp hj
  refine ⟨j, List.mem_range.mpr (by rw [List.length_append]; omega), ?_⟩
  rw [List.getElem?_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt), start]
  exact hv

/-- `SeenAck` with the agreement replaced by one that agrees on the episode. -/
theorem SeenAck.of_eq {a a' : Agreed} {tr tr' : List (Entry Msg)} (h : SeenAck a tr)
    (log : tr' = tr) (agreed : a' = a) : SeenAck a' tr' := by
  subst log agreed; exact h

/-! ## Frames -/

theorem FastGate.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : FastGate row inc := fun f => absurd f h

/-- Not in fast recovery: the two clauses outside it. -/
theorem FastGate.of_not_fast {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (nxt : HasFourTuple row.state → row.send.next ≠ row.send.max →
      row.congestion.recover.val + 1 = row.send.max.val)
    (sack : HasFourTuple row.state → row.state ≠ .SynSent → row.agreed.sack = .On →
      row.congestion.repair = .Sack)
    (limited : HasFourTuple row.state → row.send_cold.limited_credit ≠ 0#u8 →
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0)
    (fast : row.congestion.recovery ≠ .Fast) : FastGate row inc :=
  fun f => ⟨nxt f, sack f, limited f, fun h => absurd h fast⟩

/-- **The frame.** Every row field the clauses read kept (or the fast clauses idle), the
log only grows while an episode stays open from its opening. -/
theorem FastGate.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (seen : row.congestion.recovery = .Fast → row.send_cold.ep_partial = .Seen →
      established inc'.agreed inc'.proto = true →
      established inc.agreed inc.proto = true ∧
      (SeenAck inc.agreed (entries inc.log) → SeenAck inc'.agreed (entries inc'.log)))
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' := by
  intro hf
  obtain ⟨n, s, lm, fa⟩ := h (four hf)
  refine ⟨fun hn => ?_, fun hs ho => ?_, fun hc => limited (lm (by rw [← credit]; exact hc)),
    fun hfa => ?_⟩
  · rw [next, smax] at hn; rw [recover, smax]; exact n hn
  · rw [repair]; exact s (fun e => hs (state.mpr e)) (by rw [← sackA]; exact ho)
  · rw [recovery] at hfa
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa hfa
    refine ⟨by rw [next, smax]; exact f1, by rw [credit]; exact f2, by rw [budget]; exact f3,
      fun hl => by rw [sent, budget]; exact f4 (by rw [← resend]; exact hl),
      fun hl => by rw [sent, budget, repair, epPartial]; exact f5 (by rw [← resend]; exact hl),
      fun hp he => ?_⟩
    rw [epPartial] at hp
    obtain ⟨he0, hs⟩ := seen hfa hp he
    exact hs (f6 hp he0)

/-- The frame for a step that keeps the row's clause fields and appends to the log entries
after which an episode, when open, stays open from the same opening. -/
theorem FastGate.of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (cold : row'.send_cold = row.send_cold)
    (agreed : inc'.agreed = inc.agreed) {es : List (Entry Msg)}
    (log : entries inc'.log = entries inc.log ++ es)
    (est : established inc'.agreed inc'.proto = true → established inc.agreed inc.proto = true)
    (start : row.congestion.recovery = .Fast → established inc.agreed inc.proto = true →
      lossEpisodeStart inc.agreed (entries inc.log ++ es) =
        lossEpisodeStart inc.agreed (entries inc.log))
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same four state next smax recovery recover repair sackA resend (by rw [cold]) (by rw [cold]) (by rw [cold])
    (by rw [cold]) (fun hfa _ he => ⟨est he, fun s => by
      rw [agreed, log]; exact s.append (start hfa (est he))⟩) limited

/-- The frame over one appended entry that keeps the loss episode, is no loss detection
and keeps `established`, the clause fields kept. -/
theorem FastGate.snoc_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (ep : lossEpisode inc.agreed (entries inc.log ++ [e]) = lossEpisode inc.agreed (entries inc.log))
    (notLoss : ∀ t y, e ≠ .lossDetected t y)
    (est : established inc'.agreed inc'.proto = true → established inc.agreed inc.proto = true)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same four state next smax recovery recover repair sackA resend credit budget sent epPartial
    (fun _ _ he => ⟨est he, fun s => by
      rw [agreed, log]; exact s.append (lossEpisodeStart_snoc_of_eq _ _ _ ep notLoss)⟩) limited

/-- The frame over one appended entry that keeps the active loss episode, is no loss
detection and keeps `established`, the clause fields kept. -/
theorem FastGate.snoc_fst {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (ep : (lossEpisode inc.agreed (entries inc.log ++ [e])).1 = (lossEpisode inc.agreed (entries inc.log)).1)
    (notLoss : ∀ t y, e ≠ .lossDetected t y)
    (est : established inc'.agreed inc'.proto = true → established inc.agreed inc.proto = true)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same four state next smax recovery recover repair sackA resend credit budget sent epPartial
    (fun _ _ he => ⟨est he, fun s => by
      rw [agreed, log]; exact s.append (lossEpisodeStart_snoc_of_fst_eq _ _ _ ep notLoss)⟩) limited

end TcpLayerTopRowRecovery
