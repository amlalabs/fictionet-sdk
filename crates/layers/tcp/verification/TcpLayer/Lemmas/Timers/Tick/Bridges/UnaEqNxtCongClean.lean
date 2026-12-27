import TcpLayer.Lemmas.Timers.CloseRfc.EndpointTraceUntimedAndNoPendingAppendTimerClose
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Bridges.SndPrefixInvariants
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersTickShared
open TcpLayerTopRecoverable (extendLast)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickBridges

open TcpLayerTopTimersTickCloseR2Rfc (r2_measures_snoc deferredRtoOrigin_snoc_metadata
  r2_cond_snoc_metadata r2_cond_snoc_negAdv)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

/-! ## 1. `r2_r1_prefix_rfc` -/

private theorem r2_negAdv_step {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t) :
    let tr1 := tr ++ [.negativeAdvice t]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a tr1 reopened (cookie := cookie) ∧
    NotInRxOrLossReaction tr1 ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) := by
  have hvalid0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  have hproj_na : proj (tr ++ [.negativeAdvice t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  obtain ⟨htr_na, hno_na, hbar_na⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .negativeAdvice htr hno ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj_na]; exact hvalid0) trivial trivial
  dsimp only [TimerAuxEntry.toEntry] at htr_na hno_na hbar_na
  refine ⟨htr_na, hno_na, hbar_na, hproj_na, fun y hy => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | rfl
  · exact ht y h
  · exact le_refl _

private theorem r2_reportR1_step {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hbar : NotInRxOrLossReaction tr)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hr1 : TimerAuxCond net cfg a tr t .reportR1) :
    let tr1 := tr ++ [.report t .excessiveRetransmission]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a tr1 reopened (cookie := cookie) ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) := by
  have hvalid0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  have hproj_r1 : proj (tr ++ [.report t .excessiveRetransmission]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  obtain ⟨htr_r1, hno_r1, _⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a
      tr reopened t .reportR1 htr hno ht (fun _ => hbar)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj_r1]; exact hvalid0) hr1 trivial
  dsimp only [TimerAuxEntry.toEntry] at htr_r1 hno_r1
  refine ⟨htr_r1, hno_r1, hproj_r1, fun y hy => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | rfl
  · exact ht y h
  · exact le_refl _

private theorem r2_r1_prefix_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hr1_cond : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a tr y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false) :
    let tr1 := tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a tr1 reopened (cookie := cookie) ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) := by
  let Keeps (xs : List (Entry M)) : Prop :=
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a xs reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a xs reopened cookie ∧
    proj xs = proj tr ∧
    (∀ y ∈ xs, y.time ≤ t)
  let advised : List (Entry M) := tr ++ [.negativeAdvice t]
  have afterAdvice := r2_negAdv_step cfgOf secret net tolPpm cfg a tr reopened t htr hno ht
  have trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a advised reopened staleOffer handedOff cookie := afterAdvice.1
  have pending : NoPendingEndpointObligations cfg a advised reopened cookie := afterAdvice.2.1
  have barrier : NotInRxOrLossReaction advised := afterAdvice.2.2.1
  have projected : proj advised = proj tr := afterAdvice.2.2.2.1
  have times : ∀ y ∈ advised, y.time ≤ t := afterAdvice.2.2.2.2
  have hr1 : TimerAuxCond net cfg a advised t .reportR1 :=
    reportR1_after_negativeAdvice net cfg a tr t projected hr1_cond
  have afterReport :=
    r2_reportR1_step cfgOf secret net tolPpm cfg a advised reopened t
      trace pending barrier times hr1
  have both : tr ++ [.negativeAdvice t] ++ [.report t .excessiveRetransmission] =
      tr ++ [.negativeAdvice t, .report t .excessiveRetransmission] :=
    List.append_assoc tr [.negativeAdvice t] [.report t .excessiveRetransmission]
  have kept : Keeps (tr ++ [.negativeAdvice t] ++ [.report t .excessiveRetransmission]) :=
    ⟨afterReport.1, afterReport.2.1, afterReport.2.2.1.trans projected,
      afterReport.2.2.2⟩
  exact Eq.mp (congrArg Keeps both) kept

theorem r2_r1_prefix_rfc {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hr1_cond : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a tr y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y) :
    let tr1 := tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a tr1 reopened (cookie := cookie) ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) ∧
    (userTimeoutExpiredAt a tr t = false → userTimeoutExpiredAt a tr1 t = false) ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a tr1 t kind) := by
  have trace := r2_r1_prefix_trace cfgOf secret net tolPpm cfg a tr reopened t htr hno ht hr1_cond
  have cond := r2_cond_snoc_r1 cfg a tr t wirePosition
  exact ⟨trace.1, trace.2.1, trace.2.2.1, trace.2.2.2, cond.1, cond.2⟩

/-- When `st.una = st.nxt` (no unacknowledged sequence space), `dupAcks = 0`, `inRecovery = false`,
and `(lossEpisode).1 = none`. -/
theorem una_eq_nxt_cong_clean {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hmaxWnd : (sndState a (proj tr)).maxWnd ≤ 1073725440)
    (huna_eq : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt) :
    dupAcks a tr = 0 ∧ inRecovery a tr = false ∧ (lossEpisode a tr).1 = none := by
  have hshape0 : ShapeOk tr := htr.1
  have hevs : ∀ pe ∈ withPrefix (proj tr), EventOk net (cfgOf secret) a pe :=
    htr.events_ok
  have hloss_ok : LossDetectedOk a tr :=
    htr.loss_detected
  have hmain : ∀ xs : List (Entry M),
      ShapeOk xs →
      (∀ pe ∈ withPrefix (proj xs), EventOk net (cfgOf secret) a pe) →
      LossDetectedOk a xs →
      (sndState a (proj xs)).maxWnd ≤ 1073725440 →
      (dupAcks a xs > 0 → (sndState a (proj xs)).iss.isSome = true ∧ lt32 (sndState a (proj xs)).una (sndState a (proj xs)).nxt = true) ∧
      (inRecovery a xs = true → (sndState a (proj xs)).iss.isSome = true ∧ lt32 (sndState a (proj xs)).una (sndState a (proj xs)).nxt = true) ∧
      (∀ ep, (lossEpisode a xs).1 = some ep →
        (sndState a (proj xs)).iss.isSome = true ∧
        lt32 (sndState a (proj xs)).una (sndState a (proj xs)).nxt = true ∧
        ((sndState a (proj xs)).nxt - ep.recover).toNat ≤ ((sndState a (proj xs)).nxt - (sndState a (proj xs)).una).toNat) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil =>
      intro _ _ _ _
      refine ⟨by simp [dupAcks, prefixes, prefixesAux],
        by simp [inRecovery, prefixes, prefixesAux],
        fun ep hep => by simp [lossEpisode, prefixes, prefixesAux] at hep⟩
    | append_singleton ys e ih =>
      intro hsh_y hevs_y hld_y hmw_y
      have hsh_ys : ShapeOk ys := fun x hx => hsh_y x (List.mem_append_left _ hx)
      have hproj_snoc : proj (ys ++ [e]) = match e.event? with | some ev => proj ys ++ [ev] | none => proj ys := by
        rw [TcpLayerTopDataRfc.proj_append]; unfold proj
        simp only [List.filterMap_cons, List.filterMap_nil]
        cases he : e.event? <;> simp
      have hevs_ys : ∀ pe ∈ withPrefix (proj ys), EventOk net (cfgOf secret) a pe := by
        intro pe hpe; apply hevs_y pe; rw [hproj_snoc]
        cases e.event? with
        | none => exact hpe
        | some ev => rw [withPrefix_snoc_local]; exact List.mem_append_left _ hpe
      have hld_ys : LossDetectedOk a ys := fun pe hpe =>
        hld_y pe (by rw [prefixes_snoc_local]; exact List.mem_append_left _ hpe)
      have hmw_ys : (sndState a (proj ys)).maxWnd ≤ 1073725440 := by
        have := hmw_y; rw [hproj_snoc] at this
        cases he : e.event? with
        | none => rw [he] at this; exact this
        | some ev => rw [he] at this; exact le_trans (sndState_maxWnd_mono a (proj ys) ev) this
      obtain ⟨ih_dup, ih_ir, ih_le⟩ := ih hsh_ys hevs_ys hld_ys hmw_ys
      have hb_ys := (snd_prefix_invariants (proj ys) hevs_ys hmw_ys).1
      have hb_y := (snd_prefix_invariants (proj (ys ++ [e])) hevs_y hmw_y).1
      have hdup_s : dupAcks a (ys ++ [e]) =
          match e with
          | .received x _ => if acksNew a (proj ys) x then 0 else if isDuplicateAck a (proj ys) x then dupAcks a ys + 1 else dupAcks a ys
          | .timerExpired _ => 0
          | _ => dupAcks a ys := by
        unfold dupAcks; rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases e <;> rfl
      have hir_s : inRecovery a (ys ++ [e]) =
          match e with
          | .received x _ => if acksNew a (proj ys) x then false else inRecovery a ys
          | .timerExpired _ => false
          | .congestion _ _ => inRecovery a ys || fastRetransmitRecord a ys
          | _ => inRecovery a ys := by
        unfold inRecovery; rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases e <;> rfl
      have hle_s : (lossEpisode a (ys ++ [e])).1 =
          match e with
          | .lossDetected _ _ =>
            match (lossEpisode a ys).1 with
            | some ep => some ep
            | none =>
              let st := sndState a (proj ys)
              some { recover := st.nxt, segments := outstandingSegments a ys,
                     flight := if st.iss.isSome then (st.nxt - st.una).toNat else 0 }
          | .received x _ =>
            let afterSt := sndState a (proj (ys ++ [e]))
            match (lossEpisode a ys).1 with
            | some ep => if le32 ep.recover afterSt.una && acksNew a (proj ys) x then none else some ep
            | none => none
          | .timerExpired _ => none
          | _ => (lossEpisode a ys).1 := by
        unfold lossEpisode
        rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        generalize List.foldl _ (none, none) (prefixes ys) = pair0
        rcases pair0 with ⟨ep0, prev0⟩
        cases e with
        | lossDetected _ _ => cases ep0 <;> rfl
        | sent _ _ =>
          cases ep0 with
          | some _ => rfl
          | none =>
            cases prev0 with
            | none => rfl
            | some w =>
              dsimp only
              split_ifs <;> rfl
        | received _ _ =>
          cases ep0 with
          | some ep => dsimp only; split_ifs <;> rfl
          | none =>
            cases prev0 with
            | none => rfl
            | some w => dsimp only; split_ifs <;> rfl
        | timerExpired _ => rfl
        | _ => rfl
      cases e with
      | timerExpired t =>
        rw [hdup_s, hir_s, hle_s]; exact ⟨by simp, by simp, fun _ h => by cases h⟩
      | congestion t c =>
        have hp_eq : proj (ys ++ [.congestion t c]) = proj ys := by rw [hproj_snoc]; rfl
        rw [hp_eq, hdup_s, hir_s, hle_s]
        refine ⟨ih_dup, fun h => ?_, ih_le⟩
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · exact ih_ir h1
        · exact ih_dup (by rw [dupAcks_three_of_fastRetransmitRecord a h2]; decide)
      | lossDetected t y =>
        have hp_eq : proj (ys ++ [.lossDetected t y]) = proj ys := by rw [hproj_snoc]; rfl
        rw [hp_eq, hdup_s, hir_s, hle_s]
        refine ⟨ih_dup, ih_ir, fun ep hep => ?_⟩
        cases hcur : (lossEpisode a ys).1 with
        | some ep0 => rw [hcur] at hep; obtain rfl := Option.some.inj hep; exact ih_le ep0 hcur
        | none =>
          rw [hcur] at hep; obtain rfl := Option.some.inj hep
          have hld := hld_y (ys, .lossDetected t y) (by rw [prefixes_snoc_local]; exact List.mem_append_right _ List.mem_cons_self)
          have hout : outstanding (sndState a (proj ys)) y = true := hld.1
          unfold outstanding at hout
          simp only [Bool.and_eq_true] at hout
          have hiss_y : (sndState a (proj ys)).iss.isSome = true := hout.1
          have hinr : inRange32 (sndState a (proj ys)).una
              ((sndState a (proj ys)).nxt - (sndState a (proj ys)).una).toNat y = true := hout.2
          have hpos : 0 < ((sndState a (proj ys)).nxt - (sndState a (proj ys)).una).toNat := by
            unfold inRange32 at hinr
            cases hd : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj ys)).una.toNat y.toNat with
            | none => rw [hd] at hinr; cases hinr
            | some d => rw [hd] at hinr; simp at hinr; omega
          have hb0 := hb_ys hiss_y
          have hb0_2 : ((sndState a (proj ys)).nxt - (sndState a (proj ys)).una).toNat ≤ 1073725442 := by
            cases hfr : finReached a (proj ys) <;> rw [hfr] at hb0 <;> simp at hb0 <;> omega
          exact ⟨hiss_y, (lt32_iff _ _).mpr ⟨hpos, by omega⟩, by simp⟩
      | sent s m =>
        have hp_eq : proj (ys ++ [.sent s m]) = proj ys ++ [.sent s] := by rw [hproj_snoc]; rfl
        rw [hdup_s, hir_s, hle_s]
        set st := sndState a (proj ys)
        set st' := sndState a (proj (ys ++ [.sent s m]))
        have hst_adv : st.iss.isSome = true → lt32 st.una st.nxt = true →
            st'.iss.isSome = true ∧ lt32 st'.una st'.nxt = true ∧
            (∀ r, (st.nxt - r).toNat ≤ (st.nxt - st.una).toNat →
              (st'.nxt - r).toNat ≤ (st'.nxt - st'.una).toNat) := by
          intro hiss_y hlt_y
          have hs_eq : st' = sndStep a st (proj ys, .sent s) := by
            dsimp only [st', st]; rw [hp_eq]; unfold sndState
            rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hs_eq]; unfold sndStep; dsimp only
          by_cases hskip : (s.seg.header.flags.rst || keepAliveForm st s.seg) = true
          · simp only [hskip, ↓reduceIte]; exact ⟨hiss_y, hlt_y, fun _ h => h⟩
          · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
            cases hi : st.iss with
            | none => rw [hi] at hiss_y; cases hiss_y
            | some _ =>
              dsimp only
              by_cases hlte : lt32 st.nxt (s.seg.header.seq + UInt32.ofNat s.seg.segLen) = true
              · simp only [hlte, ↓reduceIte]
                have hb' : (st'.nxt - st'.una).toNat ≤ 1073725442 := by
                  have hby := hb_y (by rw [hs_eq]; unfold sndStep; simp [st, hskip, hi, hlte])
                  cases hfr : finReached a (proj (ys ++ [.sent s m])) <;> rw [hfr] at hby <;> simp at hby <;> omega
                have hnxt'_eq : st'.nxt = s.seg.header.seq + UInt32.ofNat s.seg.segLen := by
                  rw [hs_eq]; unfold sndStep; simp [st, hskip, hi, hlte]
                have huna'_eq : st'.una = st.una := by
                  rw [hs_eq]; unfold sndStep; simp [st, hskip, hi, hlte]
                rw [hnxt'_eq, huna'_eq] at hb'
                have hb_old := hb_ys hiss_y
                have hb_old_2 : (st.nxt - st.una).toNat ≤ 1073725442 := by
                  cases hfr : finReached a (proj ys) <;> rw [hfr] at hb_old <;> simp at hb_old <;> omega
                rw [lt32_iff] at hlt_y hlte
                have hch := u32_sub_chain st.una st.nxt (s.seg.header.seq + UInt32.ofNat s.seg.segLen)
                refine ⟨by simp [hi], (lt32_iff _ _).mpr ⟨by omega, by omega⟩, fun r hr => ?_⟩
                have hch_r := u32_sub_chain r st.nxt (s.seg.header.seq + UInt32.ofNat s.seg.segLen)
                omega
              · simp only [hlte, Bool.false_eq_true, ↓reduceIte]
                exact ⟨by simp [hi], hlt_y, fun _ h => h⟩
        refine ⟨fun h => by obtain ⟨h1, h2⟩ := ih_dup h; exact ⟨(hst_adv h1 h2).1, (hst_adv h1 h2).2.1⟩,
          fun h => by obtain ⟨h1, h2⟩ := ih_ir h; exact ⟨(hst_adv h1 h2).1, (hst_adv h1 h2).2.1⟩,
          fun ep hep => by
            obtain ⟨h1, h2, h3⟩ := ih_le ep hep
            exact ⟨(hst_adv h1 h2).1, (hst_adv h1 h2).2.1, (hst_adv h1 h2).2.2 ep.recover h3⟩⟩
      | received x m =>
        have hp_eq : proj (ys ++ [.received x m]) = proj ys ++ [.received x] := by rw [hproj_snoc]; rfl
        rw [hdup_s, hir_s, hle_s]
        set st := sndState a (proj ys)
        set st' := sndState a (proj (ys ++ [.received x m]))
        have hst'_eq : st' = sndStep a st (proj ys, .received x) := by
          dsimp only [st', st]; rw [hp_eq]; unfold sndState
          rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hnxt_eq : st'.nxt = st.nxt := by
          rw [hst'_eq]; unfold sndStep; dsimp only
          by_cases h1 : (x.d.action == .process && x.seg.header.flags.ack && st.iss.isSome) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (x.d.action == .process && x.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true <;> simp [h2]
        have hiss_eq : st'.iss = st.iss := by
          rw [hst'_eq]; unfold sndStep; dsimp only
          by_cases h1 : (x.d.action == .process && x.seg.header.flags.ack && st.iss.isSome) = true
          · simp [h1]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (x.d.action == .process && x.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true <;> simp [h2]
        by_cases han : acksNew a (proj ys) x = true
        · simp only [han, ↓reduceIte]
          refine ⟨by omega, by simp, fun ep hep => ?_⟩
          cases hcur : (lossEpisode a ys).1 with
          | none => rw [hcur] at hep; cases hep
          | some ep0 =>
            rw [hcur] at hep
            by_cases hrep : le32 ep0.recover st'.una = true
            · simp only [hrep, han, Bool.and_self, ↓reduceIte] at hep; cases hep
            · simp only [hrep, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hep
              obtain rfl := Option.some.inj hep
              obtain ⟨h1, h2, h3⟩ := ih_le ep0 hcur
              have hb0 := hb_ys h1
              have hb0_2 : (st.nxt - st.una).toNat ≤ 1073725442 := by
                cases hfr : finReached a (proj ys) <;> rw [hfr] at hb0 <;> simp at hb0 <;> omega
              have hadv_lt : lt32 st.una st'.una = true := by
                unfold acksNew at han; rwa [← hp_eq] at han
              have hadv_le : le32 st'.una st.nxt = true := by
                rw [hst'_eq]; unfold sndStep; dsimp only
                by_cases h1 : (x.d.action == .process && x.seg.header.flags.ack && st.iss.isSome) = true
                · simp only [h1, ↓reduceIte]
                  by_cases hlt_le : (lt32 st.una x.seg.header.ack && le32 x.seg.header.ack st.nxt) = true
                  · simp only [hlt_le, ↓reduceIte]; exact ((Bool.and_eq_true _ _).mp hlt_le).2
                  · simp only [hlt_le, Bool.false_eq_true, ↓reduceIte]
                    exact (le32_iff _ _).mpr (by have := (lt32_iff _ _).mp h2; omega)
                · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  by_cases h2' : (x.d.action == .process && x.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true <;>
                    simp only [h2', ↓reduceIte, Bool.false_eq_true] <;>
                    exact (le32_iff _ _).mpr (by have := (lt32_iff _ _).mp h2; omega)
              rw [lt32_iff] at hadv_lt h2; rw [le32_iff] at hadv_le
              have hnot_le : ¬ (st'.una - ep0.recover).toNat < 2147483648 :=
                fun hc => hrep ((le32_iff _ _).mpr hc)
              have hch1 := u32_sub_chain st.una st'.una st.nxt
              have hch2 := u32_sub_chain ep0.recover st'.una st.nxt
              have hrev := u32_sub_val st'.una ep0.recover
              have hrev2 := u32_sub_val ep0.recover st'.una
              have ha := st'.una.toNat_lt; have hb := ep0.recover.toNat_lt
              rw [hiss_eq, hnxt_eq]
              exact ⟨h1, (lt32_iff _ _).mpr ⟨by omega, by omega⟩, by omega⟩
        · have han_f : acksNew a (proj ys) x = false := Bool.eq_false_iff.mpr han
          have huna_same : st'.una = st.una := by
            rw [hst'_eq]; unfold sndStep; dsimp only
            by_cases h1 : (x.d.action == .process && x.seg.header.flags.ack && st.iss.isSome) = true
            · simp only [h1, ↓reduceIte]
              by_cases hlt_le : (lt32 st.una x.seg.header.ack && le32 x.seg.header.ack st.nxt) = true
              · exfalso
                have hlt1 : lt32 st.una (sndState a (proj ys ++ [.received x])).una = true := by
                  rw [← hp_eq]; change lt32 st.una st'.una = true
                  have h1' : (x.d.action == .process && x.seg.header.flags.ack && (sndState a (proj ys)).iss.isSome) = true := h1
                  have hlt_le' : (lt32 (sndState a (proj ys)).una x.seg.header.ack && le32 x.seg.header.ack (sndState a (proj ys)).nxt) = true := hlt_le
                  rw [hst'_eq]; unfold sndStep; simp only [st, h1', hlt_le', ↓reduceIte]
                  exact ((Bool.and_eq_true _ _).mp hlt_le').1
                unfold acksNew at han_f; rw [hlt1] at han_f; cases han_f
              · simp [hlt_le]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : (x.d.action == .process && x.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true <;> simp [h2]
          simp only [han_f, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
          rw [hiss_eq, huna_same, hnxt_eq]
          refine ⟨fun h => ?_, ih_ir, fun ep hep => ?_⟩
          · by_cases hda : isDuplicateAck a (proj ys) x = true
            · unfold isDuplicateAck at hda
              simp only [Bool.and_eq_true, bne_iff_ne] at hda
              have hiss_y : st.iss.isSome = true := hda.1.1.1.1.1.1.1.2
              have hne : st.una ≠ st.nxt := hda.1.1.1.1.1.2
              have hb0 := hb_ys hiss_y
              have hb0_2 : (st.nxt - st.una).toNat ≤ 1073725442 := by
                cases hfr : finReached a (proj ys) <;> rw [hfr] at hb0 <;> simp at hb0 <;> omega
              refine ⟨hiss_y, (lt32_iff _ _).mpr ⟨?_, by omega⟩⟩
              by_contra h0
              apply hne
              have hv := u32_sub_val st.nxt st.una
              have ha := st.una.toNat_lt; have hb := st.nxt.toNat_lt
              have hnat : st.una.toNat = st.nxt.toNat := by omega
              exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
            · simp only [hda, ↓reduceIte] at h; exact ih_dup h
          · cases hcur : (lossEpisode a ys).1 with
            | none => rw [hcur] at hep; cases hep
            | some ep0 => rw [hcur] at hep; obtain rfl := Option.some.inj hep; exact ih_le ep0 hcur
      | wire w =>
        have hw_sh := hsh_y (.wire w) (List.mem_append_right _ List.mem_cons_self)
        have hnt : (∀ x, w ≠ .sent x) ∧ (∀ r, w ≠ .received r) :=
          ⟨fun x hx => by subst hx; exact hw_sh, fun r hr => by subst hr; exact hw_sh⟩
        have hst_eq : sndState a (proj (ys ++ [.wire w])) = sndState a (proj ys) := by
          rw [hproj_snoc]; simp only [Entry.event?]
          exact sndState_snoc_nonTxRx a (proj ys) w hnt
        rw [hst_eq, hdup_s, hir_s, hle_s]; exact ⟨ih_dup, ih_ir, ih_le⟩
      | user t uc =>
        have hst_eq : sndState a (proj (ys ++ [.user t uc])) = sndState a (proj ys) := by
          rw [hproj_snoc]
          cases uc with
          | close =>
            simp only [Entry.event?]
            exact sndState_snoc_nonTxRx a (proj ys) (.closeRequested t) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | _ => rfl
        rw [hst_eq, hdup_s, hir_s, hle_s]; exact ⟨ih_dup, ih_ir, ih_le⟩
      | report _ _ | rtt _ _ | rttCleared _ | negativeAdvice _ | sourceSelected _ _
      | interfaceMtus _ _ | icmp _ _ | memoryLost _ | optionReset _ _ _ | refused _ _ _ | reclaimed _
      | lowerDeferred _ _ _ | idleRestart _ _ | ecnHoldReleased _ | orphanTimerExpired _ | keepAliveExpired _
      | sizeRefusal _ _ =>
        rw [hproj_snoc, hdup_s, hir_s, hle_s]
        exact ⟨ih_dup, ih_ir, ih_le⟩
  obtain ⟨h1, h2, h3⟩ := hmain tr hshape0 hevs hloss_ok hmaxWnd
  have hnot_lt : lt32 (sndState a (proj tr)).una (sndState a (proj tr)).nxt = false := by
    cases h : lt32 (sndState a (proj tr)).una (sndState a (proj tr)).nxt with
    | false => rfl
    | true => rw [lt32_iff, huna_eq] at h; simp at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have hlt := (h1 (Nat.pos_of_ne_zero hne)).2
    rw [hnot_lt] at hlt; cases hlt
  · cases hir : inRecovery a tr with
    | false => rfl
    | true => have hlt := (h2 hir).2; rw [hnot_lt] at hlt; cases hlt
  · cases hle : (lossEpisode a tr).1 with
    | none => rfl
    | some ep => have hlt := (h3 ep hle).2.1; rw [hnot_lt] at hlt; cases hlt

theorem rmi_ecn_hold_clear_expired {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {mask : U8}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hnot_lis : row.state ≠ .Listen)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (huna_eq : row.send.una = row.send.max) (hhold : row.ecn.timer_hold = true)
    (hnoHold : row.send.una = row.send.iss → row.ecn.timer_hold = false)
    (hfin : HasFourTuple row.state → ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.iss.val < at'.val ∧ at'.val < row.send.max.val)
    (noRetryPosition : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hcong_clean : HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (extendLast inc (.entry (.timerExpired now.val))).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (_hnm' : nm ∈ names (toHostLog (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)]))) :
    RowMatchesInc deviceMtu lwB lwE
      (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)]) nm
      { row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := seq.FAR },
        incarnation.ecn := TcpLayerTier1.releasedEcn row }
      (extendLast inc (.entry (.timerExpired now.val))) := by
  set inc' := TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.timerExpired now.val)] with hinc'_def
  have htr' : entries inc'.log = entries inc.log ++ [.timerExpired now.val] := by
    rw [hinc'_def, TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproto' : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = inc.proto
    rw [htr', proj_snoc_timerExpired]; rfl
  have hsn' : sentNew inc'.agreed (entries inc'.log) = sentNew inc.agreed (entries inc.log) := by
    unfold sentNew; rw [htr', prefixes_snoc_local, List.map_append, List.sum_append]; simp
    try rfl
  have hcong_now : congestionNow (entries inc'.log) = congestionNow (entries inc.log) := by
    unfold congestionNow; rw [htr', List.reverse_append]; rfl
  have heo_none : ∀ hft : HasFourTuple row.state, earliestOutstanding inc.agreed inc.proto = none := by
    intro hft
    have h := earliestOutstanding_of_row hrm hft (hiss hft)
      (Nat.le_of_eq (congrArg UScalar.val huna_eq)) (by
        change row.send.max.val - row.send.una.val ≤ 1073741826
        rw [huna_eq, Nat.sub_self]
        decide)
    have hnot : ¬ (row.send.una.val < row.send.max.val) := by rw [huna_eq]; omega
    simpa [hnot] using h
  have hlast : ∀ hft : HasFourTuple row.state,
      lastReductionOffset inc'.agreed (entries inc'.log) =
        some (sentNew inc'.agreed (entries inc.log)) := by
    intro hft
    have hnp : onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = false := by
      change onlyZeroWindowProbeOutstanding inc.agreed inc.proto = false
      rw [TcpLayerTopInv.onlyZeroWindowProbeOutstanding_eq]
      have hfs0 : flightSize inc.agreed inc.proto = 0 := by
        unfold flightSize
        have heo := heo_none hft
        unfold earliestOutstanding at heo
        cases hissOpt : (sndState inc.agreed inc.proto).iss with
        | none => simp [hissOpt]
        | some i =>
          simp only [hissOpt, Option.isSome_some, ↓reduceIte] at heo ⊢
          split at heo
          · cases heo
          · rename_i hne
            have heq : (sndState inc.agreed inc.proto).nxt = (sndState inc.agreed inc.proto).una :=
              (by simpa [bne_iff_ne] using hne : (sndState inc.agreed inc.proto).una = _).symm
            simp [heq]
      simp [hfs0]
    unfold lastReductionOffset
    rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hnp' : onlyZeroWindowProbeOutstanding inc'.agreed (proj (entries inc.log)) = false := by
      simpa [hinc'_def] using hnp
    simp [hnp']
  have hred_true : ∀ hft : HasFourTuple row.state,
      reducedThisWindow inc'.agreed (entries inc'.log) = true := by
    intro hft
    unfold reducedThisWindow
    rw [hlast hft, hsn']; simp
    exact Or.inr (Nat.le_refl _)
  have bounds : HasFourTuple row.state → TcpLayerTopFrame.RowBounds row := fun hft =>
    ⟨hiss hft, Nat.le_of_eq (congrArg UScalar.val huna_eq), by
      rw [huna_eq, Nat.sub_self]
      decide⟩
  have kept := timerExpiry_log_kept (deviceMtu := deviceMtu) nm l inc now.val noRetryPosition (by rw [← htr']; exact hno')
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hrm bounds [.ecnState, .timersRetransmit]
    ?_ timerExpiryKept kept ?_
  · intro part unchanged
    cases part <;> simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer,
      TcpLayerTier1.releasedEcn] <;>
      exact False.elim (unchanged (by decide))
  frame_rest
  case listen_sync => exact fun hlis => absurd hlis hnot_lis
  case tw_retransmit_clear => exact fun _ => rfl
  case retrans_timer_ge_lastSend => exact fun _ hne => absurd rfl hne
  case retrans_sync =>
    intro _ hlt
    change row.send.una.val < row.send.max.val at hlt
    rw [huna_eq] at hlt
    exact (Nat.lt_irrefl _ hlt).elim
  case syn_recv_listen_carried =>
    intro hsr hp
    change row.state = .SynReceived at hsr
    have hph : phase inc.agreed inc.proto ≠ .start := by
      rw [hrm.phase_eq]
      simp [rowPhase, hsr]
    have hlc : listenCarried
        (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.timerExpired now.val)]).agreed
        (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.timerExpired now.val)]).log =
        listenCarried inc.agreed inc.log := by
      rw [TcpLayerTopFrame.appendOwn_log, TcpLayerTopFrame.appendOwn_agreed]
      exact listenCarried_snoc_nonUser_nonStart inc.agreed inc.log (.timerExpired now.val) hph
        (fun _ _ h => by cases h) (fun _ h => by simp [Entry.event?] at h)
    have haw : awaitsAt nm
        (toHostLog (l ++ [.host (.conn nm
          ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)])) =
        awaitsAt nm (toHostLog l) := by
      rw [toHostLog_append]
      exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
        ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩ (toHostLog l) rfl
    rw [hlc, haw]
    exact hrm.syn_recv_listen_carried hsr hp
  case cubic_sync =>
    intro four notTimeWait active
    have bound : cubicCaBounds inc.agreed (entries inc'.log) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [htr']
      unfold cubicCaBounds
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome && _ then _ else _) = _
      rw [heo_none four]
      rfl
    rw [show inc'.agreed = inc.agreed from rfl, hproto', bound]
    exact hrm.cubic_sync four notTimeWait active
  case cong_sync =>
    intro hft hest
    rw [hproto'] at hest
    obtain ⟨hdup0, hir0, hle0⟩ := hcong_clean hft hest
    have previous := hrm.cong_sync hft hest
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, -⟩ := previous
    have hdup' : dupAcks inc'.agreed (entries inc'.log) = 0 := by
      unfold dupAcks; rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hinrec' : inRecovery inc'.agreed (entries inc'.log) = false := by
      unfold inRecovery; rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hloss' : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
      unfold lossEpisode
      rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (none, match (lossEpisode inc.agreed (entries inc.log)).1 with
        | some e => some { start := e.recover, windowEnd := (sndState inc.agreed inc.proto).nxt + UInt32.ofNat (max e.flight 1) }
        | none => (lossEpisode inc.agreed (entries inc.log)).2) = lossEpisode inc.agreed (entries inc.log)
      cases hle_pair : lossEpisode inc.agreed (entries inc.log) with
      | mk fst snd =>
        rw [hle_pair] at hle0; dsimp only at hle0; subst hle0; rfl
    have hrtorec' : rtoRecoveryPoint inc'.agreed (entries inc'.log) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      unfold rtoRecoveryPoint
      rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome then _ else rtoRecoveryPoint inc.agreed (entries inc.log)) = _
      rw [heo_none hft]; rfl
    refine ⟨(by rw [hcong_now]; exact c1), c2, c3,
      (by rw [hdup', ← hdup0]; exact c4), (by rw [hdup', ← hdup0]; exact c5),
      (by rw [hinrec', hloss', ← hir0]; exact c6), (by rw [hinrec', hloss', ← hir0]; exact c7),
      (fun ep hep => by rw [hloss', hle0] at hep; cases hep),
      (by rw [hrtorec']; exact c9), (by rw [hproto']; exact c10), (by rw [hproto']; exact c11),
      (by rw [hloss']; exact c12), ?_,
      rowRepairHistory_after_timer (entries inc.log) [] now.val htr' (by simp)⟩
    intro tr i s n hi hget hss y hy1 hy2 hocc _
    change row.send.una.val ≤ _ at hy1
    change _ < row.send.max.val at hy2
    rw [huna_eq] at hy1
    omega
  case ecn_sync =>
    intro hft
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _, _⟩ := hrm.ecn_sync hft
    refine ⟨by rw [hproto']; exact e1, by rw [hproto']; exact e2, by rw [hproto']; exact e3,
      by rw [hproto']; exact e4, by rw [hproto']; exact e5, by rw [hproto']; exact e6,
      (fun _ => hred_true hft), ?_,
      TcpLayerTopInv.reductionWindow_at_sent ((hlast hft).trans (congrArg some hsn'.symm))
        ((TcpLayerTier1.eceDataEnd_le_max row.send).trans (Nat.le_max_left _ _))
        (Nat.max_le.mpr ⟨Nat.le_refl _,
          rmi_ecn_hold_clear_expired_markerCovers (row := row) huna_eq hhold (hiss hft) hnoHold
            (hfin hft)⟩)⟩
    intro _ tr i x m hi _ _ _ _ _ _ _ hno_te
    dsimp only [tr] at hi hno_te
    have hilt : i < (entries inc.log).length := by
      by_contra hge
      rw [htr', List.getElem?_append_right (Nat.not_lt.mp hge)] at hi
      have hm := List.mem_of_getElem? hi; rw [List.mem_singleton] at hm; cases hm
    exfalso
    have noExpiry := hno_te (entries inc.log).length hilt (by rw [htr']; simp)
      (.timerExpired now.val) (by rw [htr']; simp)
    cases noExpiry
  case stream_closed =>
    -- nothing outstanding (SND.UNA = SND.MAX): the release is no `tim` / `cwndTim` trigger
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [htr']
    refine hrm.stream_closed.idle_expiry fun hest => ?_
    by_cases hft : HasFourTuple row.state
    · exact heo_none hft
    · exfalso
      have hph := hrm.phase_eq
      rw [show inc.proto = proj (entries inc.log) from rfl,
        phase_synchronized_of_established hest] at hph
      unfold rowPhase at hph
      cases hs : row.state <;> simp only [hs, HasFourTuple] at hft hph hnot_lis <;>
        first | exact hft trivial | cases hph
  case karn_sync =>
    intro hft
    obtain ⟨k1, _⟩ := hrm.karn_sync hft
    refine ⟨fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna_eq] at a1; omega,
      fun _ _ i s n _ hget _ _ _ _ _ _ _ => ?_⟩
    have hilt : i < (entries inc.log).length := by
      by_contra hge
      rw [htr', List.getElem?_append_right (Nat.not_lt.mp hge)] at hget
      have hm := List.mem_of_getElem? hget; rw [List.mem_singleton] at hm; cases hm
    exact Or.inr ⟨(entries inc.log).length, .timerExpired now.val, hilt,
      by rw [htr']; simp, by rw [htr']; simp, trivial⟩

#print axioms r2_r1_prefix_rfc
#print axioms una_eq_nxt_cong_clean
#print axioms rmi_ecn_hold_clear_expired

end TcpLayerTopTimersTickBridges


namespace TcpLayerTopTimersTickCloseR2

open TcpLayerTopTimersTickCloseRel (closeEntries)
open TcpLayerTopTimersCloseRfc

/-- The R2 abort's entries split into the R1 prefix and `timerCloseEntries t .r2Timeout`. -/
theorem closeEntries_r2 (t : Nat) (fresh : Bool) :
    closeEntries t true fresh true .timeout .aborted =
      ((Entry.negativeAdvice t :: (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2Timeout : List (Entry Msg)) := by
  cases fresh <;> rfl

/-- **The endpoint log of the R2 abort.** The record's log grown by the negative advice,
the R1 report when fresh, and the R2 close entries is still a valid endpoint trace with no
pending obligations, retransmitted on every expiry, and with its active open sent. -/
theorem r2_close_entries_rfc {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool) (t : Nat) (fresh : Bool)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .timeout]))
    (hcond : TimerCloseCond cfg a tr t .r2Timeout)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y)
    (hr1 : fresh = true →
      ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        reached a tr y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ closeEntries t true fresh true .timeout .aborted) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a
      (tr ++ closeEntries t true fresh true .timeout .aborted) reopened (cookie := cookie) ∧
    RetransmittedOnExpiry a (tr ++ closeEntries t true fresh true .timeout .aborted) ∧
    ActiveOpenSentOk net a (tr ++ closeEntries t true fresh true .timeout .aborted) := by
  let pre : List (Entry Msg) :=
    Entry.negativeAdvice t :: (if fresh then [Entry.report t .excessiveRetransmission] else [])
  have hsplit : tr ++ closeEntries t true fresh true .timeout .aborted =
      (tr ++ pre) ++ timerCloseEntries t .r2Timeout := by
    rw [closeEntries_r2, List.append_assoc]
  have hpre : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ pre) reopened staleOffer handedOff cookie ∧
      NoPendingEndpointObligations cfg a (tr ++ pre) reopened cookie ∧
      proj (tr ++ pre) = proj tr ∧
      (∀ y ∈ tr ++ pre, y.time ≤ t) ∧
      TimerCloseCond cfg a (tr ++ pre) t .r2Timeout := by
    cases fresh with
    | false =>
      obtain ⟨h1, h2, h3, h4, _, h6⟩ :=
        TcpLayerTopTimersTickCloseR2Rfc.r2_negAdv_rfc cfgOf secret net tolPpm cfg a tr reopened t
          htr hno ht wirePosition
      exact ⟨h1, h2, h3, h4, h6 _ (Or.inl rfl) hcond⟩
    | true =>
      obtain ⟨h1, h2, h3, h4, _, h6⟩ :=
        TcpLayerTopTimersTickBridges.r2_r1_prefix_rfc cfgOf secret net tolPpm cfg a tr reopened t
          htr hno ht (hr1 rfl) wirePosition
      exact ⟨h1, h2, h3, h4, h6 _ (Or.inl rfl) hcond⟩
  obtain ⟨htr1, hno1, hproj1, ht1, hcond1⟩ := hpre
  have hno_abort1 : (tr ++ pre).any Entry.abortCall = false := by
    rw [List.any_append, hno_abort, Bool.false_or]
    cases fresh <;> rfl
  have hvalid1 : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj ((tr ++ pre) ++ timerCloseEntries t .r2Timeout)) := by
    rw [proj_timerCloseEntries, hproj1]; exact hvalid
  obtain ⟨a1, a2, _, _, _, a6, a7⟩ :=
    endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm cfg a
      (tr ++ pre) reopened t .r2Timeout htr1 hno1 ht1 hno_abort1 hvalid1 hcond1
  rw [hsplit]
  exact ⟨a1, a2, a6, a7⟩

end TcpLayerTopTimersTickCloseR2
