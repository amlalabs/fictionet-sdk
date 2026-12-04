import TcpLayer.Lemmas.Data.General.Go.React
import TcpLayer.Lemmas.Row.Sack.Native
import TcpLayer.Lemmas.Row.Recovery
import TcpLayer.Lemmas.Cubic
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
/-! # TcpLayerTopDataGeneralGoReactCong: the congestion record after the same-ACK receive against the RFC rule -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
  TcpLayerTopDataRfcLossHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

/-! ## The congestion record after the same-ACK receive against the RFC rule -/

section SameAckStep

/-- `CongestionStepOk` for a congestion record right after a processed
arrival that acknowledges nothing new (and its optional urgent report): the
record lowers ssthresh at most to the previous one, and cwnd stays at most
the previous one, or grows by at most one SMSS on a duplicate ACK in fast
recovery or a loss episode. On the third duplicate ACK outside both, the
record must meet RFC 5681 section 3.2 step 2 (`hthird`). -/
theorem congestionStepOk_same_ack {a : Agreed} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {pc c : CongestionVars}
    (hpc : congestionNow trB = some pc) (hnew : acksNew a (proj trB) x = false)
    (hss : c.ssthresh ≤ pc.ssthresh)
    (hcw : c.cwnd ≤ pc.cwnd ∨
      (isDuplicateAck a (proj trB) x = true ∧
        (inRecovery a trB = true ∨ (lossEpisode a trB).1.isSome = true) ∧
        c.cwnd ≤ pc.cwnd + c.smss))
    (hthird : isDuplicateAck a (proj trB) x = true → entersFastRecovery a trB x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c.ssthresh ≤ lossThresholdFor (cubicOn trB) (flightSize a (proj trB) - limitedSent a trB)
          c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss) :
    let tr := trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    CongestionStepOk a tr (congestionNow tr) c := by
  dsimp only
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)), e.isReaction = true := by
    intro e he
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]; rfl
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      some pc := by
    have hsplit : trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
      simp
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hlt := TcpLayerTopDataProcTail.lastTrigger_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rfl hreact
  have hdrop := TcpLayerTopDataProcTail.drop_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  have htake := TcpLayerTopDataProcTail.take_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  have htake1 : (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).take
        (trB.length + 1) = trB ++ [Entry.received x m] := by
    rw [show trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by simp]
    rw [List.take_append_of_le_length (by simp), show trB.length + 1 = (trB ++ [Entry.received x m]).length by simp,
      List.take_length]
  have hnocong : (TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n))).any Entry.isCongestion = false := by
    cases optUrg <;> rfl
  unfold CongestionStepOk
  rw [hcn, hlt]
  simp only [hdrop, htake, htake1, hnocong, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hnew]
  refine ⟨Or.inl hss, ?_⟩
  by_cases hdup : isDuplicateAck a (proj trB) x = true
  · simp only [hdup, ↓reduceIte]
    by_cases h1 : dupAcks a (trB ++ [Entry.received x m]) ≤ 2 ∧ inRecovery a trB = false ∧
        (lossEpisode a trB).1 = none
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      rcases hcw with hcw | ⟨-, hrec, -⟩
      · exact hcw
      · exfalso
        rcases hrec with hrec | hrec
        · rw [h1.2.1] at hrec; cases hrec
        · rw [h1.2.2] at hrec; cases hrec
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases active : inRecovery a trB = true ∨ (lossEpisode a trB).1.isSome = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true active)]
        rcases hcw with hcw | ⟨-, -, hcw⟩
        · exact ⟨by omega, hss⟩
        · exact ⟨hcw, hss⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false active)]
        by_cases enters : entersFastRecovery a trB x = true
        · simp only [enters, ↓reduceIte]
          have priorCount : dupAcks a trB = 2 := by
            unfold entersFastRecovery at enters
            simp only [Bool.and_eq_true, decide_eq_true_eq] at enters
            exact enters.1.1.2
          have count : dupAcks a (trB ++ [Entry.received x m]) = 3 := by
            simp only [dupAcks_snoc_received, hnew, hdup, Bool.false_eq_true, ↓reduceIte, priorCount]
          have noRecovery : inRecovery a trB = false :=
            Bool.eq_false_iff.mpr (fun yes => active (Or.inl yes))
          have noLoss : (lossEpisode a trB).1 = none := by
            cases loss : (lossEpisode a trB).1 with
            | none => rfl
            | some episode => exact False.elim (active (Or.inr (by rw [loss]; rfl)))
          exact hthird hdup enters count noRecovery noLoss
        · simp only [Bool.eq_false_iff.mpr enters, Bool.false_eq_true, ↓reduceIte]
          rcases hcw with hcw | ⟨-, episode, -⟩
          · exact ⟨hcw, hss⟩
          · exact absurd episode active
  · simp only [Bool.eq_false_iff.mpr hdup, Bool.false_eq_true, ↓reduceIte]
    rcases hcw with hcw | ⟨hd, -, -⟩
    · exact ⟨hcw, hss⟩
    · exact absurd hd hdup

/-- A reaction burst before a later non-reaction entry ends where it ended. -/
private theorem reactionEnd_append_head {tr : List (Entry TcpLayerTopInv.Msg)}
    {head : Entry TcpLayerTopInv.Msg} {rs : List (Entry TcpLayerTopInv.Msg)} {i : Nat}
    (hi : i < tr.length) (hnr : head.isReaction = false) :
    reactionEnd (tr ++ head :: rs) i = reactionEnd tr i := by
  unfold reactionEnd
  have hdrop : (tr ++ head :: rs).drop (i + 1) = tr.drop (i + 1) ++ (head :: rs) :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop]
  suffices ∀ (xs : List (Entry TcpLayerTopInv.Msg)),
      (xs ++ head :: rs).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction by
    dsimp only
    rw [this]
  intro xs
  induction xs with
  | nil => simp [List.takeWhile, hnr]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases ha : a.isReaction <;> simp [ha, ih]

private theorem outstanding_lt32_una_false (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding inRange32 at hout
  simp only [Bool.and_eq_true, Option.any_eq_true] at hout
  have hf := hflt hout.1
  obtain ⟨d, hd, hdlt⟩ := hout.2
  have hy : y.toNat < 4294967296 := y.toBitVec.isLt
  have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
  simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
    SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
    and_self, ↓reduceIte, Option.some.injEq] at hd
  rw [TcpLayerArrive.lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

/-- After the receive of an arrival that leaves SND.UNA, no burst open at the
end of the log acknowledged an outstanding octet: the only entry whose burst
runs to the end is the arrival itself, and it moved nothing. -/
private theorem same_ack_no_acked {a : Agreed} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx}
    {m : RecvMore} {optUrg : Option Nat}
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648) :
    let tr := trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    ∀ j x0 m0, j < tr.length → tr[j]? = some (.received x0 m0) → reactionEnd tr j = tr.length →
      ∀ y, outstanding (sndState a (proj (tr.take j))) y = true →
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true → False := by
  dsimp only
  intro j x0 m0 hj hx hre y hout hlt
  have hlen : (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg
        (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n))).length =
      trB.length + 1 + (TcpLayerTopDataProcBurst.optEntry optUrg
        (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n))).length := by
    simp; omega
  rcases Nat.lt_trichotomy j trB.length with hlt' | heq | hgt
  · rw [reactionEnd_append_head hlt' rfl] at hre
    have := reactionEnd_le_length trB j hlt'
    omega
  · subst heq
    rw [TcpLayerTopDataProcTail.take_append_head_react] at hout
    have h1 : (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).take
          (trB.length + 1) = trB ++ [Entry.received x m] := by
      rw [show trB ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
          (trB ++ [Entry.received x m]) ++
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by simp]
      rw [List.take_append_of_le_length (by simp),
        show trB.length + 1 = (trB ++ [Entry.received x m]).length by simp, List.take_length]
    rw [h1, TcpLayerTopDataRfcRx.proj_snoc_received, hak] at hlt
    exact outstanding_lt32_una_false _ y hflt hout hlt
  · exfalso
    rw [List.getElem?_append_right (by omega)] at hx
    cases hd : j - trB.length with
    | zero => omega
    | succ k =>
      rw [hd, List.getElem?_cons_succ] at hx
      cases optUrg with
      | none => simp at hx
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry_some] at hx
        cases k with
        | zero => simp at hx
        | succ k => simp at hx

open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The `ReactionStep` of a `.congestion` record (and an optional
`cwndReduced`) after the receive of an arrival that leaves SND.UNA and its
optional urgent report: `congestion_burst_ok` with the bursts that end the
log shown to acknowledge nothing (`same_ack_no_acked`), so only the record's
own rule (`hstep`), its SMSS (`hsmss`), the loss-recovery growth bound
(`hgrow`) and the cause of `cwndReduced` (`hcwr`) remain. -/
theorem same_ack_congestion_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {c : CongestionVars} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hstep : CongestionStepOk a (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (congestionNow (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) c)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c.smss ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb key) net a tr)
    (hsmss_prev : ∀ pc, congestionNow trB = some pc → c.smss ≤ pc.smss)
    (hgrow : ∀ pc, congestionNow trB = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hcwr : reduced = true →
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧
      (lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false) ∧
      (timeWait a (proj tr) = false ∨ ∃ p x', proj tr = p ++ [.received x'] ∧ x.t = x'.t) ∧
      let tr1 := tr ++ [Entry.congestion x.t c]
      ∃ j < tr1.length,
        (∀ k, j < k → k < tr1.length → ∀ t', tr1[k]? ≠ some (.wire (.cwndReduced t'))) ∧
        ((∃ t' c pc, tr1[j]? = some (.congestion t' c) ∧ congestionNow (tr1.take j) = some pc ∧
            c.cwnd < pc.cwnd ∧ isRecoveryDeflation a (tr1.take j) = false) ∨
         (∃ t', tr1[j]? = some (.timerExpired t')) ∨
         (∃ t' y, tr1[j]? = some (.lossDetected t' y)) ∨
         (∃ x m, tr1[j]? = some (.received x m) ∧
            x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
            ecnMayMark (proj (tr1.take j)) = true ∧
            reducedThisWindow a (tr1.take j) = false))) :
    ReactionStep rb key net a reopened
      (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t c :: TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  intro htr hnp
  have hno := same_ack_no_acked (m := m) (optUrg := optUrg) hak hflt
  have hsplit : trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
      (trB ++ [Entry.received x m]) ++
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
    simp
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      congestionNow trB := by
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
  refine congestion_burst_ok htr hnp ?_ ?_ hstep ⟨hsmss, fun pc hpc => ?_⟩ ?_ ?_ ?_ hcwr
  rotate_left 2
  · rw [hcn] at hpc
    exact Or.inl (hsmss_prev pc hpc)
  rotate_right 2
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    cases optUrg with
    | none => cases hy
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at hy
      rw [hy]; exact Nat.le_refl _
  · intro i t0 hi hx
    cases optUrg with
    | none =>
      have hi' : i = trB.length := by simp at hi; omega
      subst hi'
      simp at hx
    | some n =>
      have hi' : i = trB.length + 1 := by simp at hi; omega
      subst hi'
      rw [List.getElem?_append_right (by omega)] at hx
      simp at hx
  · intro i j s n x0 m0 hij hj _ hx hre _ ⟨y, _, hout, hlt⟩
    exact (hno j x0 m0 hj hx hre y (hout j hij (Nat.le_refl _)) hlt).elim
  · intro i x0 m0 _ _ _ _ _ _ pc hpc
    rw [hcn] at hpc
    exact hgrow pc hpc
  · intro i j s n x0 m0 _ _ _ i' _ hi'j hj _ _ x' m' hx hre ⟨y, _, hout, hlt⟩
    exact (hno j x' m' hj hx hre y (hout j hi'j (Nat.le_refl _)) hlt).elim

open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The `ReactionStep` of a congestion window cut after the receive of an
arrival that leaves SND.UNA, on any open row: the record `.congestion x.t c`
lowers cwnd strictly below the last record's (`hcut`) and ssthresh at most
to it (`hss`). This is `handle_ece`'s cut above one segment (RFC 3168
section 6.1.2: cwnd to max(cwnd/2, SMSS) with cwnd above SMSS, ssthresh
at most the old one). The record's step is `congestionStepOk_same_ack`'s
(`hthird` on a third duplicate ACK outside recovery), and a `cwndReduced`
after it is the strict reduction's (`CwndReducedOk`): the record is the last
entry of the log, past the receive, which acknowledges nothing new, outside
SACK loss recovery (`hnoSackRec`), so it is no recovery deflation. The row enters only through the open-row wire flags
after the receive (`hopen`). The cut at one segment (cwnd kept, ssthresh
lowered) is not this case. -/
theorem same_ack_cut_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {pc c : CongestionVars} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hpc : congestionNow trB = some pc)
    (hcut : c.cwnd < pc.cwnd) (hss : c.ssthresh ≤ pc.ssthresh) (hsmss_prev : c.smss ≤ pc.smss)
    (hnoSackRec : sackAgreed (proj trB) = false ∨
      (inRecovery a trB || (lossEpisode a trB).1.isSome) = false)
    (hthird : isDuplicateAck a (proj trB) x = true → entersFastRecovery a trB x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c.ssthresh ≤ lossThresholdFor (cubicOn trB) (flightSize a (proj trB) - limitedSent a trB)
          c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c.smss ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb key) net a tr)
    (hopen : reduced = true →
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧
      (lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false) ∧
      timeWait a (proj tr) = false) :
    ReactionStep rb key net a reopened
      (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t c :: TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  have hnew : acksNew a (proj trB) x = false := by
    unfold acksNew; rw [hak, TcpProtoSpec.SendStream.lt32_self]
  have hstep := congestionStepOk_same_ack (a := a) (trB := trB) (x := x) (m := m)
    (optUrg := optUrg) (c := c) hpc hnew hss (Or.inl (Nat.le_of_lt hcut)) hthird
  -- the log after the receive and its optional report
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)), e.isReaction = true := by
    intro e he
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]; rfl
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      some pc := by
    have hsplit : trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
      simp
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hlt := TcpLayerTopDataProcTail.lastTrigger_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rfl hreact
  have htake := TcpLayerTopDataProcTail.take_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  -- the receive acknowledges nothing new and the row is not in SACK loss recovery
  -- (`hnoSackRec`): the record is no recovery deflation
  have hdefl : isRecoveryDeflation a (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) = false := by
    unfold isRecoveryDeflation
    rcases hnoSackRec with h | h <;> simp [hlt, htake, hnew, h]
  refine same_ack_congestion_step rb key net htime hak hflt hstep hsmss
    (fun pc' hpc' => ?_) (fun pc' hpc' => ?_) ?_
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hsmss_prev
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    omega
  · intro hred
    have hflags := hopen hred
    dsimp only at hflags ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hflags
    have hlen : ∀ (T : List (Entry TcpLayerTopInv.Msg)) (e : Entry TcpLayerTopInv.Msg),
        (T ++ [e]).length = T.length + 1 := fun T e => by simp
    refine ⟨h1, h2, h3, h4, Or.inl h5, (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).length,
      by rw [hlen]; exact Nat.lt_succ_self _, ?_, Or.inl ?_⟩
    · intro k hk hk2 t'
      rw [hlen] at hk2
      exfalso
      omega
    · refine ⟨x.t, c, pc, ?_, ?_, hcut, ?_⟩
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hcn
      · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hdefl

end SameAckStep

/-! ## The record's bounds from the actual ACK check -/

section SameAckBounds

open TcpProtoSpec.HostForm

open TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopDataGeneralClassify (OpenEnv)

open TcpLayerTopDataGeneralRxBridge (SegRel)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopCloseArriveCcSpec TcpLayerTopRowRecovery in

#print axioms same_ack_cut_step

end SameAckBounds

#print axioms congestionStepOk_same_ack

#print axioms same_ack_congestion_step

end TcpLayerTopDataGeneralGoReactCong
