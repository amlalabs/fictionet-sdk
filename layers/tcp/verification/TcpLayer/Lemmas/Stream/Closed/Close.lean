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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx

/-! # The congestion closures of an arrival's reaction, entry by entry (`TcpLayerTopStreamClosedClose`)

`close_go_rowMatchesInc` (CLOSE-WAIT, CLOSING, LAST-ACK) takes, for the reaction `es` that
follows the arrival, that each entry of `es` is quiet or a congestion record that closes its own
`cwndCong` trigger (`CongClosed`). These lemmas give that for the reaction shapes the callers
build: entries that are all quiet, and quiet entries around one congestion record that a later
`.cwndReduced` closes, that does not lower cwnd, that is the deflation at the end of fast
recovery, or that is logged before any ECT was sent.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerTopStreamClosed

set_option autoImplicit false

namespace TcpLayerTopStreamClosedClose

/-- **A reaction of quiet entries** closes every entry. -/
theorem esClosed_quiet {a : Agreed} {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : ∀ e ∈ es, QuietEntry e) :
    ∀ j e, es[j]? = some e →
      QuietEntry e ∨ CongClosed a tr (Entry.received x m :: es) (j + 1) e :=
  fun _ e hj => Or.inl (h e (List.mem_of_getElem? hj))

/-- **One congestion record between quiet entries** closes every entry when the record is
followed by `.cwndReduced`, does not lower cwnd, is the deflation at the end of fast recovery,
or is logged before any ECT was sent. -/
theorem esClosed_one {a : Agreed} {tr pre post : List (Entry Msg)} {x : Rx} {m : RecvMore}
    {t : Nat} {cv : CongestionVars}
    (hpre : ∀ e ∈ pre, QuietEntry e)
    (hpost : ∀ e ∈ post, QuietEntry e)
    (hcv : (∃ (k t' : Nat), post[k]? = some (Entry.wire (Event.cwndReduced t'))) ∨
      (∀ pc, congestionNow (tr ++ Entry.received x m :: pre) = some pc → pc.cwnd ≤ cv.cwnd) ∨
      isRecoveryDeflation a (tr ++ Entry.received x m :: pre) = true ∨
      ectEver (proj (tr ++ Entry.received x m :: pre)) = false) :
    ∀ j e, (pre ++ Entry.congestion t cv :: post)[j]? = some e →
      QuietEntry e ∨
        CongClosed a tr (Entry.received x m :: (pre ++ Entry.congestion t cv :: post)) (j + 1) e := by
  intro j e hj
  rcases Nat.lt_trichotomy j pre.length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt] at hj
    exact Or.inl (hpre e (List.mem_of_getElem? hj))
  · subst heq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    right
    have htake : (tr ++ Entry.received x m :: (pre ++ Entry.congestion t cv :: post)).take
        (tr.length + (pre.length + 1)) = tr ++ Entry.received x m :: pre := by
      rw [take_len_add]; simp
    refine ⟨t, cv, rfl, fun pc hpc hcut hdef hect => ?_⟩
    rw [htake] at hpc hdef hect
    rcases hcv with ⟨k, t', hk⟩ | hle | hd | hne
    · refine ⟨pre.length + 2 + k, t', by omega, ?_⟩
      rw [show pre.length + 2 + k = (pre.length + 1 + k) + 1 by omega, List.getElem?_cons_succ,
        show pre.length + 1 + k = pre.length + (k + 1) by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ]
      exact hk
    · have := hle pc hpc; omega
    · rw [hd] at hdef; cases hdef
    · rw [hne] at hect; cases hect
  · rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hj
    obtain ⟨k, hk⟩ : ∃ k, j - pre.length = k + 1 := ⟨j - pre.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hj
    exact Or.inl (hpost e (List.mem_of_getElem? hj))

/-- `ectEver` after an arrival and quiet reaction entries that send nothing is the log's. -/
theorem ectEver_rx_pre {tr pre : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : ∀ e ∈ pre, ∀ y, e.event? ≠ some (.sent y)) :
    ectEver (proj (tr ++ Entry.received x m :: pre)) = ectEver (proj tr) := by
  apply TcpLayerTopStreamClosedRx.ectEver_append_noSend
  intro e he y
  rcases List.mem_cons.mp he with rfl | he
  · simp [Entry.event?]
  · exact h e he y

/-- `congestionNow` after an arrival and reaction entries with no congestion record and no idle
restart is the log's. -/
theorem congestionNow_rx_pre {tr pre : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : ∀ e ∈ pre, (∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c)) :
    congestionNow (tr ++ Entry.received x m :: pre) = congestionNow tr := by
  rw [show tr ++ Entry.received x m :: pre = tr ++ (Entry.received x m :: pre) from rfl]
  apply TcpLayerTopStreamClosedRx.congestionNow_append_noCong
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨by simp, by simp⟩
  · exact h e he

/-- **An arrival after a log with no congestion state in force** closes its own closures: each
needs one. -/
theorem rxClosed_noCong {a : Agreed} {tr sfx : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : congestionNow tr = none) :
    RxClosed a tr (Entry.received x m :: sfx) 0 (Entry.received x m) := by
  have htake : (tr ++ Entry.received x m :: sfx).take (tr.length + 0) = tr := by simp
  refine ⟨x, m, rfl, ?_, ?_, ?_⟩
  · intro _ _ _ pc hpc; rw [htake, h] at hpc; cases hpc
  · intro pc _ _ _ _ _ hpc _; rw [htake, h] at hpc; cases hpc
  · intro pc _ _ _ _ _ _ hpc _ _; rw [htake, h] at hpc; cases hpc

/-- A record after an arrival in fast recovery or a loss episode with SACK agreed, with only
non-congestion reaction entries between, is the recovery's deflation (the SACK branch of
`isRecoveryDeflation`). -/
theorem deflation_of_sack {a : Agreed} {tr pre : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hpre : ∀ e ∈ pre, e.isReaction = true ∧ e.isCongestion = false)
    (hsack : sackAgreed (proj tr) = true)
    (hrec : inRecovery a tr = true ∨ (lossEpisode a tr).1.isSome = true) :
    isRecoveryDeflation a (tr ++ Entry.received x m :: pre) = true := by
  unfold isRecoveryDeflation
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr _ pre rfl
    (fun e he => (hpre e he).1)]
  simp only [TcpLayerTopDataProcTail.drop_append_head_react,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length, hsack, Bool.or_true,
    Bool.and_true]
  have hnc : pre.any Entry.isCongestion = false := by
    rw [List.any_eq_false]; intro e he; simp [(hpre e he).2]
  rw [hnc]
  rcases hrec with h | h <;> simp [h]

/-- **A SACK entry's loss reaction** (quiet head entries and possibly the pre-entry record, then
`.lossDetected`, the entry's record and `.cwndReduced` when `red`) closes every entry: each
record is followed by the final `.cwndReduced` (`red`), or no ECT was sent before it (nothing in
the reaction is a send). -/
theorem esClosed_entry {a : Agreed} {tr : List (Entry Msg)} {x : Rx} {m : RecvMore} {t : Nat}
    {lost : UInt32} {cv : CongestionVars} {red : Bool} (hd : List (Entry Msg))
    (hhd : ∀ e ∈ hd, QuietEntry e ∨ ∃ t c, e = .congestion t c)
    (hsend : ∀ e ∈ hd, ∀ y, e.event? ≠ some (.sent y))
    (hred : red = true ∨ ectEver (proj tr) = false) :
    ∀ j e, (hd ++ Entry.lossDetected t lost :: Entry.congestion t cv ::
        TcpLayerTopDataProcBurst.optCwnd red t)[j]? = some e →
      QuietEntry e ∨ CongClosed a tr (Entry.received x m :: (hd ++ Entry.lossDetected t lost ::
        Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd red t)) (j + 1) e := by
  have hns : ∀ e ∈ (Entry.received x m :: (hd ++ Entry.lossDetected t lost ::
      Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd red t) : List (Entry Msg)),
      ∀ y, e.event? ≠ some (.sent y) := by
    intro e he y
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | rfl | rfl | he
    · simp [Entry.event?]
    · exact hsend e he y
    · simp [Entry.event?]
    · simp [Entry.event?]
    · cases red <;> simp [TcpLayerTopDataProcBurst.optCwnd] at he; subst he; simp [Entry.event?]
  have hcl : ∀ j t0 c0, j ≤ hd.length + 1 →
      CongClosed a tr (Entry.received x m :: (hd ++ Entry.lossDetected t lost ::
        Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd red t)) (j + 1)
        (.congestion t0 c0) := by
    intro j t0 c0 hj
    rcases hred with hr | hect
    · subst hr
      refine TcpLayerTopStreamClosedRx.congClosed_of_cwndReduced (k := hd.length + 3) (t' := t)
        (by omega) ?_
      rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        show hd.length + 2 - hd.length = 2 by omega]
      rfl
    · apply TcpLayerTopStreamClosedRx.congClosed_of_noEct
      rw [TcpLayerTopStreamClosedRx.ectEver_take_noSend _ _ _ hns]
      exact hect
  intro j e hj
  rcases Nat.lt_or_ge j hd.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hj
    rcases hhd e (List.mem_of_getElem? hj) with hq | ⟨t0, c0, rfl⟩
    · exact Or.inl hq
    · exact Or.inr (hcl j t0 c0 (by omega))
  · rw [List.getElem?_append_right hge] at hj
    obtain ⟨d, hd'⟩ : ∃ d, j - hd.length = d := ⟨_, rfl⟩
    rw [hd'] at hj
    rcases d with _ | _ | d
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; left; trivial
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; right; exact hcl j t cv (by omega)
    · simp only [List.getElem?_cons_succ] at hj
      left
      have hmem := List.mem_of_getElem? hj
      cases red <;> simp [TcpLayerTopDataProcBurst.optCwnd] at hmem
      subst hmem; trivial

end TcpLayerTopStreamClosedClose
