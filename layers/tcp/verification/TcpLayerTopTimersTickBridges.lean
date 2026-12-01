import TcpLayerTopStreamClosed
import TcpLayerTopTimersTickShared
import TcpLayerTopHandshakeTickTrace
import TcpLayerTopTimersTickCloseR2Rfc
import TcpProtoSpec.SendStream

/-!
# Phase 4 (`TcpLayerTopTimersTickBridges`): Pure-RFC bridges for `TickRtoRel` & `TickRel`

1. `r2_r1_prefix_rfc`: prepends `[.negativeAdvice t, .report t .excessiveRetransmission]`
   before `timerCloseEntries t kind` (`r2Timeout` or `r2ToListen`).
2. `idle_due_true_far_rfc`: RFC justification for `idleUtAtFar row now` (`now = seq.FAR`).
3. `una_eq_nxt_cong_clean`: proves `dupAcks = 0 ∧ inRecovery = false ∧ (lossEpisode).1 = none`
   when `st.una = st.nxt` (from `EndpointTraceUntimed` + `maxWnd ≤ 1073725440`).
4. `rmi_ecn_hold_clear_expired`: preserves `RowMatchesInc` when `timers.retransmit` expires
   with `una = max` and `ecn.timer_hold = true`, appending `[.timerExpired now.val]`.
-/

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
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickBridges

private theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_eq_cons, true_and]
      simpa [List.append_assoc] using ih (acc ++ [y])
  simpa [prefixes] using aux [] xs

/-! ## 1. `r2_r1_prefix_rfc` -/

open TcpLayerTopTimersTickCloseR2Rfc (r2_measures_snoc deferredRtoOrigin_snoc_metadata
  r2_cond_snoc_metadata r2_cond_snoc_negAdv)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

private theorem r2_negAdv_step {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t) :
    let tr1 := tr ++ [.negativeAdvice t]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened ∧
    NoPendingEndpointObligations cfg a tr1 reopened ∧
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
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hbar : NotInRxOrLossReaction tr)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hr1 : TimerAuxCond net cfg a tr t .reportR1) :
    let tr1 := tr ++ [.report t .excessiveRetransmission]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened ∧
    NoPendingEndpointObligations cfg a tr1 reopened ∧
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

private theorem r2_cond_snoc_r1 {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y) :
    let tr1 := tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]
    userTimeoutExpiredAt a tr1 t = userTimeoutExpiredAt a tr t ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a tr1 t kind) := by
  let trAdvice := tr ++ [Entry.negativeAdvice t]
  have adviceOrigin : deferredRtoOrigin a trAdvice = deferredRtoOrigin a tr :=
    deferredRtoOrigin_snoc_metadata a tr (.negativeAdvice t)
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have adviceProjection : proj trAdvice = proj tr :=
    TcpLayerTopTimersTickCloseR2Rfc.proj_snoc_negAdv tr t
  have wireAdvice : ∀ y, earliestRtoPosition a trAdvice = some y →
      earliestOutstanding a (proj trAdvice) = some y := by
    intro y position
    rw [earliestRtoPosition, adviceProjection, adviceOrigin, ← earliestRtoPosition] at position
    rw [adviceProjection]
    exact wirePosition y position
  have reportNonWire : IsNonWireTxRx (Entry.report (Message := M) t .excessiveRetransmission) :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have reportProjection :
      proj (trAdvice ++ [.report t .excessiveRetransmission]) = proj trAdvice := by
    rw [TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  have reportReaction : ∀ i x m, trAdvice[i]? = some (.received x m) →
      rtoAtReaction cfg.rto a (trAdvice ++ [.report t .excessiveRetransmission]) i =
        rtoAtReaction cfg.rto a trAdvice i := by
    intro i x m found
    have inside := (List.getElem?_eq_some_iff.mp found).1
    change i < (tr ++ [Entry.negativeAdvice t]).length at inside
    have atMost : i ≤ tr.length := by
      rw [List.length_append, List.length_singleton] at inside
      omega
    rcases Nat.lt_or_eq_of_le atMost with prior | rfl
    · have both := TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction cfg.rto a tr
        (.negativeAdvice t) [.report t .excessiveRetransmission] rfl prior
      have advice := TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr
        (.negativeAdvice t) rfl prior
      simpa only [trAdvice, List.append_assoc, List.cons_append, List.nil_append] using
        both.trans advice.symm
    · change (tr ++ [Entry.negativeAdvice t])[tr.length]? = some (.received x m) at found
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
      cases found
  obtain ⟨timeoutAdvice, closeAdvice⟩ := r2_cond_snoc_negAdv cfg a tr t wirePosition
  obtain ⟨timeoutReport, closeReport⟩ := r2_cond_snoc_metadata cfg a trAdvice t
    (.report t .excessiveRetransmission) reportProjection reportNonWire reportReaction
    (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) wireAdvice
  dsimp only
  have entries : tr ++ [.negativeAdvice t, .report t .excessiveRetransmission] =
      trAdvice ++ [.report t .excessiveRetransmission] :=
    (List.append_assoc tr [.negativeAdvice t] [.report t .excessiveRetransmission]).symm
  rw [entries]
  exact ⟨timeoutReport.trans timeoutAdvice,
    fun kind kindOk close => closeReport kind kindOk (closeAdvice kind kindOk close)⟩

private theorem reportR1_after_negativeAdvice {M : Type}
    (net : Network) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (hproj : proj (tr ++ [.negativeAdvice t]) = proj tr)
    (hr1 : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a tr y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false) :
    TimerAuxCond net cfg a (tr ++ [.negativeAdvice t]) t .reportR1 := by
  have hnt : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (.negativeAdvice t : Entry M) :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨hinv, _⟩ := r2_measures_snoc cfg a t tr (.negativeAdvice t) hnt
    (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨y, hout, hreach, hpa⟩ := hr1
  obtain ⟨hth, _, hr⟩ := hinv y hout
  exact ⟨y, Or.inl (by rwa [hproj]), by rw [hth, (hr _).1, hreach], by rwa [hproj]⟩

private theorem r2_r1_prefix_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hr1_cond : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a tr y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false) :
    let tr1 := tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened ∧
    NoPendingEndpointObligations cfg a tr1 reopened ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) := by
  let Keeps (xs : List (Entry M)) : Prop :=
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a xs reopened ∧
    NoPendingEndpointObligations cfg a xs reopened ∧
    proj xs = proj tr ∧
    (∀ y ∈ xs, y.time ≤ t)
  let advised : List (Entry M) := tr ++ [.negativeAdvice t]
  have afterAdvice := r2_negAdv_step cfgOf secret net tolPpm cfg a tr reopened t htr hno ht
  have trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a advised reopened := afterAdvice.1
  have pending : NoPendingEndpointObligations cfg a advised reopened := afterAdvice.2.1
  have barrier : NotInRxOrLossReaction advised := afterAdvice.2.2.1
  have projected : proj advised = proj tr := afterAdvice.2.2.2.1
  have times : ∀ y ∈ advised, y.time ≤ t := afterAdvice.2.2.2.2
  have hr1 : TimerAuxCond net cfg a advised t .reportR1 :=
    reportR1_after_negativeAdvice net cfg a tr t projected hr1_cond
  have afterReport :=
    @r2_reportR1_step Secret M cfgOf secret net tolPpm cfg a advised reopened t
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
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hr1_cond : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a tr y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y) :
    let tr1 := tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened ∧
    NoPendingEndpointObligations cfg a tr1 reopened ∧
    proj tr1 = proj tr ∧
    (∀ y ∈ tr1, y.time ≤ t) ∧
    (userTimeoutExpiredAt a tr1 t = userTimeoutExpiredAt a tr t) ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a tr1 t kind) := by
  have trace := r2_r1_prefix_trace cfgOf secret net tolPpm cfg a tr reopened t htr hno ht hr1_cond
  have cond := r2_cond_snoc_r1 cfg a tr t wirePosition
  exact ⟨trace.1, trace.2.1, trace.2.2.1, trace.2.2.2, cond.1, cond.2⟩

/-! ## 2. `idle_due_true_far_rfc` -/

theorem idle_due_true_far_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hfar : idleUtAtFar row now)
    (hidle_iff : row.idle = conn.Idle.Off ↔
      (row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR))
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hout_le : row.outstanding_since.val ≤ now.val)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .idleUserTimeout := by
  obtain ⟨_, hms_lt, hft, hnot_tw, hnz, hmax, hle_sub⟩ := hfar
  have hms_ne : row.settings.user_timeout_ms ≠ seq.FAR := fun h => by rw [h] at hms_lt; omega
  have hidle_on : row.idle = conn.Idle.On := by
    cases hi : row.idle with
    | On => rfl
    | Off => exact absurd (hidle_iff.mp hi).2 hms_ne
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.state <;> simp [hs, HasFourTuple] at hft hnot_tw hst <;> exact hst
  have hpa_f : probesAnswered inc.agreed inc.proto = false := by
    by_cases hsyn : row.send.una = row.send.iss
    · exact hsyn_no_pa hsyn
    · cases hpa : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true =>
        obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2 hnot_tw).mpr hpa
        have hiss_lt : row.send.iss.val < row.send.una.val := by
          have : row.send.una.val ≠ row.send.iss.val := fun h => hsyn (UScalar.eq_of_val_eq h)
          omega
        exact absurd ⟨hw, hp, hiss_lt⟩ hnz
  have hset := hrm.settings_sync.2.2.2.1
  simp only [hms_ne, ↓reduceIte] at hset
  have heo := earliestOutstanding_of_row hrm hft hiss (Nat.le_of_lt hmax) hdiff
  simp only [hmax, ↓reduceIte] at heo
  have hst := (hrm.retrans_sync hft hmax).1
  have hos := (hrm.retrans_sync hft hmax).2.1 hidle_on
  rw [← hos] at hst
  change row.settings.user_timeout_ms.val ≤ now.val - row.outstanding_since.val at hle_sub
  exact ⟨htw_f, TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
    row.settings.user_timeout_ms.val row.outstanding_since.val (UInt32.ofNat row.send.una.val)
    hpa_f hset heo hst (by omega)⟩

/-! ## 3. `una_eq_nxt_cong_clean`: when `st.una = st.nxt`, `dupAcks = 0`, `inRecovery = false`, `(lossEpisode).1 = none` -/

private theorem encodes_data_len_le {net : Network} {seg : Segment} {bs : Bytes}
    (h : Encodes net seg bs) : seg.data.length ≤ 65535 := by
  have hdec := h.1
  unfold decode at hdec
  by_cases h1 : bs.length < fixedHeaderLen
  · simp [h1] at hdec
  by_cases h2 : maxSegmentLen net < bs.length
  · simp [h1, h2] at hdec
  simp only [h1, h2, ↓reduceIte] at hdec
  by_cases h3 : (parseHeader bs).dataOffset < 5
  · simp [h3] at hdec
  by_cases h4 : bs.length < 4 * (parseHeader bs).dataOffset
  · simp [h3, h4] at hdec
  cases h5 : checksumOk net bs with
  | false => simp [h3, h4, h5] at hdec
  | true =>
    simp only [h3, h4, h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
    cases hpo : parseOptions (optionArea bs) with
    | error _ => rw [hpo] at hdec; cases hdec
    | ok os =>
      rw [hpo] at hdec
      have hseg : seg = { header := parseHeader bs, options := os, data := payload bs } :=
        (Except.ok.inj hdec).symm
      rw [hseg]
      have hmax : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
      have hpl : (payload bs).length ≤ bs.length := by
        unfold payload; rw [List.length_drop]; exact Nat.sub_le _ _
      have boundedPayload : (payload bs).length ≤ 65535 := by omega
      exact boundedPayload

private theorem sndState_maxWnd_mono (a : Agreed) (p : List Event) (e : Event) :
    (sndState a p).maxWnd ≤ (sndState a (p ++ [e])).maxWnd := by
  unfold sndState
  rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set st := List.foldl (sndStep a) SndState.init (withPrefix p)
  unfold sndStep
  cases e with
  | sent t =>
    dsimp only
    by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      cases h : st.iss with
      | none =>
        by_cases hs : t.seg.isSyn = true <;> simp [hs, Nat.le_max_left]
      | some _ => simp
  | received r =>
    dsimp only
    by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · simp only [h1, ↓reduceIte]; exact Nat.le_max_left _ _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true
      · simp only [h2, ↓reduceIte]; exact Nat.le_max_left _ _
      · simp [h2]
  | _ => exact le_refl _

private theorem sndState_synAcked_una_iss (a : Agreed) :
    ∀ p : List Event,
      (sndState a p).iss.isSome = true →
      (sndState a p).synAcked = false →
      (sndState a p).iss = some (sndState a p).una := by
  intro p
  induction p using List.reverseRecOn with
  | nil => simp [sndState, withPrefix, withPrefixAux, SndState.init]
  | append_singleton xs e ih =>
    unfold sndState at ih ⊢
    rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := List.foldl (sndStep a) SndState.init (withPrefix xs)
    cases e with
    | sent t =>
      unfold sndStep; dsimp only
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · simp only [hskip, ↓reduceIte]; exact ih
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        cases hiss : st.iss with
        | none =>
          by_cases hs : t.seg.isSyn = true
          · simp [hs]
          · simp [hs, hiss]
        | some i =>
          intro _ hsa; simpa [hiss] using ih (by simp [hiss]) hsa
    | received r =>
      unfold sndStep; dsimp only
      by_cases hcond : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [hcond, ↓reduceIte]
        have hiss_xs : st.iss.isSome = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.2
        intro _ hsa
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hsa
        have h1 := ih hiss_xs hsa.1
        have hneq : (st.iss == some st.una) = true := by rw [h1]; simp
        have hna : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
          rcases hsa.2 with h | h
          · rw [hneq] at h; cases h
          · exact Bool.and_eq_false_iff.mpr h
        simpa [hna] using h1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true
        · simp only [h2, ↓reduceIte]; exact ih
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ih
    | _ => exact ih

private theorem u32_sub_val (a b : UInt32) :
    (a - b).toNat = (4294967296 - b.toNat + a.toNat) % 4294967296 := by
  change (a.toBitVec - b.toBitVec).toNat = _
  rw [BitVec.toNat_sub]
  rfl

private theorem u32_add_val (a b : UInt32) :
    (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := by
  change (a.toBitVec + b.toBitVec).toNat = _
  rw [BitVec.toNat_add]
  rfl

private theorem lt32_iff (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2147483648 := by
  unfold lt32 SerialArithmetic.classify SerialArithmetic.tcpBits SerialArithmetic.Valid
    SerialArithmetic.modulus SerialArithmetic.half
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hsub := u32_sub_val b a
  have hv : 0 < 32 ∧ a.toNat < 2 ^ 32 ∧ 0 < 32 ∧ b.toNat < 2 ^ 32 := ⟨by omega, ha, by omega, hb⟩
  simp only [decide_eq_true_eq, hv.1, hv.2.1, hv.2.2.2, and_self, ↓reduceIte]
  have modulus32 : SerialArithmetic.modulus 32 = 4294967296 := rfl
  simp only [modulus32]
  split_ifs <;> simp <;> omega

private theorem le32_iff (a b : UInt32) :
    le32 a b = true ↔ (b - a).toNat < 2147483648 := by
  unfold le32
  simp only [Bool.or_eq_true, beq_iff_eq, lt32_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp
    · exact h
  · intro h
    by_cases heq : a = b
    · exact Or.inl heq
    · refine Or.inr ⟨?_, h⟩
      by_contra h0
      apply heq
      have hsub := u32_sub_val b a
      have ha := a.toNat_lt; have hb := b.toNat_lt
      have hnat : a.toNat = b.toNat := by omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

private theorem u32_sub_chain (u n e : UInt32) :
    (e - u).toNat = ((n - u).toNat + (e - n).toNat) % 4294967296 := by
  have h1 := u32_sub_val e u
  have h2 := u32_sub_val n u
  have h3 := u32_sub_val e n
  have hu := u.toNat_lt; have hn := n.toNat_lt; have he := e.toNat_lt
  omega

private theorem u32_add_sub_cancel (a : UInt32) (k : Nat) (hk : k < 4294967296) :
    ((a + UInt32.ofNat k) - a).toNat = k := by
  have h1 := u32_sub_val (a + UInt32.ofNat k) a
  have h2 := u32_add_val a (UInt32.ofNat k)
  have h3 : (UInt32.ofNat k).toNat = k := by simp [UInt32.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have ha := a.toNat_lt
  omega

private theorem sndState_wnd_le_maxWnd (a : Agreed) :
    ∀ p : List Event, ∀ wl1 wl2 ww,
      (sndState a p).wnd = some (wl1, wl2, ww) → ww ≤ (sndState a p).maxWnd := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ _ h; simp [sndState, withPrefix, withPrefixAux, SndState.init] at h
  | append_singleton xs e ih =>
    unfold sndState at ih ⊢
    rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := List.foldl (sndStep a) SndState.init (withPrefix xs)
    cases e with
    | sent t =>
      unfold sndStep; dsimp only
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · simp only [hskip, ↓reduceIte]; exact ih
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        cases hiss : st.iss with
        | none =>
          by_cases hs : t.seg.isSyn = true
          · simp only [hs, ↓reduceIte]
            exact fun wl1 wl2 ww hw => le_trans (ih wl1 wl2 ww hw) (Nat.le_max_left _ _)
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ih
        | some _ => exact ih
    | received r =>
      unfold sndStep; dsimp only
      by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [h1, ↓reduceIte]
        intro wl1 wl2 ww hw
        split_ifs at hw ⊢
        · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
          exact Nat.le_max_right _ _
        · exact le_trans (ih wl1 wl2 ww hw) (Nat.le_max_left _ _)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true
        · simp only [h2, ↓reduceIte]
          intro wl1 wl2 ww hw
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
          exact Nat.le_max_right _ _
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ih
    | _ => exact ih

private theorem sndState_synAcked_imp_peerSyn {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {a : Agreed} :
    ∀ p : List Event,
      (∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe) →
      (sndState a p).synAcked = true → (peerSyn p).isSome = true := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ h; simp [sndState, withPrefix, withPrefixAux, SndState.init] at h
  | append_singleton xs e ih =>
    intro hevs hsa
    have hevs_xs : ∀ pe ∈ withPrefix xs, EventOk net (cfgOf secret) a pe :=
      fun pe hpe => hevs pe (by rw [withPrefix_snoc_local]; exact List.mem_append_left _ hpe)
    have hev_last : EventOk net (cfgOf secret) a (xs, e) :=
      hevs (xs, e) (by rw [withPrefix_snoc_local]; exact List.mem_append_right _ List.mem_cons_self)
    have hps_mono : (peerSyn xs).isSome = true → (peerSyn (xs ++ [e])).isSome = true := by
      intro h; unfold peerSyn rxs at h ⊢; rw [List.filterMap_append, List.find?_append]
      cases hf : (xs.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == RxAction.process) with
      | none => rw [hf] at h; cases h
      | some _ => simp
    cases e with
    | received r =>
      by_cases hps : (peerSyn xs).isSome = true
      · exact hps_mono hps
      · have hps_f : (peerSyn xs).isSome = false := Bool.eq_false_iff.mpr hps
        have hnsa_xs : (sndState a xs).synAcked = false := by
          cases h : (sndState a xs).synAcked with
          | false => rfl
          | true => exact absurd (ih hevs_xs h) hps
        have hsnd_eq : sndState a (xs ++ [.received r]) = sndStep a (sndState a xs) (xs, .received r) := by
          unfold sndState; rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hsnd_eq] at hsa; unfold sndStep at hsa; dsimp only at hsa
        have hact_proc : r.d.action = .process := by
          split at hsa
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
          · split at hsa <;> (rw [hnsa_xs] at hsa; cases hsa)
        have hrok : RecvOk net (cfgOf secret) a xs r := hev_last.2.2.2.2.2.2
        have haok : ActionOk (cfgOf secret) a xs r := by
          have h := hrok.2.2.2.2.2.2.2.1
          by_cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
          · simp only [hd, ↓reduceIte] at h; rw [hact_proc] at h; cases h
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; exact h
        unfold ActionOk at haok
        have hsyn_r : r.seg.isSyn = true := by
          by_cases hre : (phase a xs != .start && r.seg.header.flags.rst && !rstEchoAccepted (cfgOf secret) a xs r) = true
          · simp only [hre, ↓reduceIte] at haok; rw [hact_proc] at haok; cases haok
          · simp only [hre, Bool.false_eq_true, ↓reduceIte] at haok
            have hph_cases : phase a xs = .start ∨ phase a xs = .synSent := by
              unfold phase established; simp only [hps_f, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              cases (ourSyns xs).isEmpty <;> simp
            rcases hph_cases with hph | hph
            · rw [hph] at haok; dsimp only at haok
              by_cases hack : r.seg.header.flags.ack = true
              · simp only [hack, ↓reduceIte] at haok
                cases hrst : r.seg.header.flags.rst <;> simp [hrst, hact_proc] at haok
              · by_cases hrst : r.seg.header.flags.rst = true
                · simp [hack, hrst, hact_proc] at haok
                · by_cases hsyn : r.seg.header.flags.syn = true
                  · unfold Segment.isSyn; simp [hsyn, Bool.eq_false_iff.mpr hrst]
                  · simp [hack, hrst, hsyn, hact_proc] at haok
            · rw [hph] at haok; dsimp only at haok
              by_cases hbad : r.seg.header.flags.ack = true ∧
                  (le32 r.seg.header.ack ((sndState a xs).iss.getD 0) = true ∨
                   lt32 (sndState a xs).nxt r.seg.header.ack = true)
              · simp only [hbad, ↓reduceIte] at haok
                cases hrst : r.seg.header.flags.rst <;> simp [hrst, hact_proc] at haok
              · by_cases hrst : r.seg.header.flags.rst = true
                · simp only [hbad, hrst, ↓reduceIte] at haok
                  cases hack : r.seg.header.flags.ack <;> simp [hack, hact_proc] at haok
                · by_cases hsyn : r.seg.header.flags.syn = true
                  · unfold Segment.isSyn; simp [hsyn, Bool.eq_false_iff.mpr hrst]
                  · simp [hbad, hrst, hsyn, hact_proc] at haok
        unfold peerSyn rxs
        rw [List.filterMap_append, List.find?_append]
        have hnone : (xs.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == RxAction.process) = none := by
          unfold peerSyn rxs at hps_f
          cases hf : (xs.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == RxAction.process) with
          | none => rfl
          | some _ => rw [hf] at hps_f; cases hps_f
        rw [hnone]; simp [Event.rx?, hsyn_r, hact_proc]
    | sent t =>
      apply hps_mono; apply ih hevs_xs
      have hsnd_eq : sndState a (xs ++ [.sent t]) = sndStep a (sndState a xs) (xs, .sent t) := by
        unfold sndState; rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsnd_eq] at hsa; unfold sndStep at hsa; dsimp only at hsa
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm (sndState a xs) t.seg) = true
      · simp only [hskip, ↓reduceIte] at hsa; exact hsa
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hsa
        cases h : (sndState a xs).iss with
        | none =>
          rw [h] at hsa
          by_cases hs : t.seg.isSyn = true <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hsa <;> exact hsa
        | some _ => rw [h] at hsa; exact hsa
    | cwndReduced t0 =>
      apply hps_mono; apply ih hevs_xs
      rwa [sndState_snoc_nonTxRx a xs (.cwndReduced t0) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩] at hsa
    | pathMtuReduced t0 m0 =>
      apply hps_mono; apply ih hevs_xs
      rwa [sndState_snoc_nonTxRx a xs (.pathMtuReduced t0 m0) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩] at hsa
    | pathMtuConfirmed t0 m0 =>
      apply hps_mono; apply ih hevs_xs
      rwa [sndState_snoc_nonTxRx a xs (.pathMtuConfirmed t0 m0) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩] at hsa
    | pathProbeRequested t0 m0 s0 =>
      apply hps_mono; apply ih hevs_xs
      rwa [sndState_snoc_nonTxRx a xs (.pathProbeRequested t0 m0 s0) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩] at hsa
    | closeRequested t0 =>
      apply hps_mono; apply ih hevs_xs
      rwa [sndState_snoc_nonTxRx a xs (.closeRequested t0) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩] at hsa
    | closed t0 c0 =>
      apply hps_mono; apply ih hevs_xs
      rwa [sndState_snoc_nonTxRx a xs (.closed t0 c0) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩] at hsa

private def finReached (a : Agreed) (p : List Event) : Bool :=
  match ourFinSeq p with
  | none => false
  | some f => decide (1 ≤ ((sndState a p).nxt - f).toNat ∧ ((sndState a p).nxt - f).toNat ≤ 1073725442)

private theorem snd_prefix_invariants {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} (p : List Event)
    (hevs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hmaxWnd : (sndState a p).maxWnd ≤ 1073725440) :
    ((sndState a p).iss.isSome = true →
      ((sndState a p).nxt - (sndState a p).una).toNat ≤
        1073725441 + (if finReached a p then 1 else 0)) ∧
    (∀ h ∈ sentOctets a p,
      (sndState a p).iss.isSome = true ∧
      1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
      lt32 (sndState a p).una h.keepUntil = true ∧
      le32 h.keepUntil (sndState a p).nxt = true) := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [sndState, withPrefix, withPrefixAux, SndState.init],
      fun h hh => by simp [sentOctets, withPrefix, withPrefixAux] at hh⟩
  | append_singleton xs e ih =>
    have hevs_xs : ∀ pe ∈ withPrefix xs, EventOk net (cfgOf secret) a pe :=
      fun pe hpe => hevs pe (by rw [withPrefix_snoc_local]; exact List.mem_append_left _ hpe)
    have hev_last : EventOk net (cfgOf secret) a (xs, e) :=
      hevs (xs, e) (by rw [withPrefix_snoc_local]; exact List.mem_append_right _ List.mem_cons_self)
    have hmw_xs : (sndState a xs).maxWnd ≤ 1073725440 :=
      le_trans (sndState_maxWnd_mono a xs e) hmaxWnd
    obtain ⟨ih_bnd, ih_oct⟩ := ih hevs_xs hmw_xs
    have hsnd_step : sndState a (xs ++ [e]) = sndStep a (sndState a xs) (xs, e) := by
      unfold sndState; rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hoct_step : sentOctets a (xs ++ [e]) =
        match e with
        | .sent t =>
          if t.seg.header.flags.rst || keepAliveForm (sndState a xs) t.seg then sentOctets a xs else
          let inside := match peerAckWindow a xs with
            | none => false
            | some (ak, w) => (List.range t.seg.data.length).all
                (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))
          (List.range t.seg.data.length).foldl (fun hs i =>
            let y := t.seg.firstDataSeq + UInt32.ofNat i
            let e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            if hs.any (fun h => h.seq == y) then
              hs.map (fun h => if h.seq == y then
                { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e0 then e0 else h.keepUntil }
                else h)
            else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                          count := 1, originalInWindow := inside, keepUntil := e0 }]) (sentOctets a xs)
        | .received _ =>
          let before := sndState a xs
          let after := sndState a (xs ++ [e])
          if lt32 before.una after.una then
            (sentOctets a xs).filter (fun h => !le32 h.keepUntil after.una)
          else sentOctets a xs
        | _ => sentOctets a xs := by
      unfold sentOctets
      rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    cases e with
    | received r =>
      have hfin_eq : ourFinSeq (xs ++ [.received r]) = ourFinSeq xs := by
        unfold ourFinSeq txs; rw [List.filterMap_append]; simp [Event.tx?]
      have hnxt_eq : (sndState a (xs ++ [.received r])).nxt = (sndState a xs).nxt := by
        rw [hsnd_step]; unfold sndStep; dsimp only
        by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && (sndState a xs).iss.isSome) = true
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && (sndState a xs).iss.isSome && (sndState a xs).wnd.isNone) = true <;> simp [h2]
      have hfr_eq : finReached a (xs ++ [.received r]) = finReached a xs := by
        unfold finReached; rw [hfin_eq, hnxt_eq]
      set st := sndState a xs
      rw [hfr_eq, hsnd_step, hoct_step]
      unfold sndStep; dsimp only
      by_cases hcond : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [st, hcond, ↓reduceIte]
        have hiss_xs : st.iss.isSome = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.2
        have hb0 := ih_bnd hiss_xs
        by_cases hadv : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true
        · simp only [st, hadv, ↓reduceIte]
          have hlt_ak : lt32 st.una r.seg.header.ack = true := (Bool.and_eq_true _ _).mp hadv |>.1
          have hle_ak : le32 r.seg.header.ack st.nxt = true := (Bool.and_eq_true _ _).mp hadv |>.2
          rw [lt32_iff] at hlt_ak; rw [le32_iff] at hle_ak
          have hb0_2 : (st.nxt - st.una).toNat ≤ 1073725442 := by
            cases hfr : finReached a xs <;> rw [hfr] at hb0 <;> simp at hb0 <;> omega
          have hchain := u32_sub_chain st.una r.seg.header.ack st.nxt
          have hnew_le : (st.nxt - r.seg.header.ack).toNat < (st.nxt - st.una).toNat := by omega
          have hlt_after : lt32 (sndState a xs).una (sndState a (xs ++ [.received r])).una = true := by
            rw [hsnd_step]; unfold sndStep; simp [st, hcond, hadv, lt32_iff, hlt_ak]
          have huna_after : (sndState a (xs ++ [.received r])).una = r.seg.header.ack := by
            rw [hsnd_step]; unfold sndStep; simp [st, hcond, hadv]
          refine ⟨fun _ => ?_, fun h hh => ?_⟩
          · change (st.nxt - r.seg.header.ack).toNat ≤
              1073725441 + (if finReached a xs then 1 else 0)
            exact Nat.le_trans (Nat.le_of_lt hnew_le) hb0
          rw [hlt_after, huna_after] at hh
          simp only [↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hh
          obtain ⟨hmem, hnotle⟩ := hh
          obtain ⟨_, hk1, hk2, hult, hkle⟩ := ih_oct h hmem
          refine ⟨hiss_xs, hk1, hk2, ?_, hkle⟩
          rw [lt32_iff] at hult ⊢; rw [le32_iff] at hkle
          have hnot_le_nat : ¬ (r.seg.header.ack - h.keepUntil).toNat < 2147483648 := by
            intro hc; exact absurd ((le32_iff h.keepUntil r.seg.header.ack).mpr hc) (by rw [hnotle]; decide)
          have hch1 := u32_sub_chain st.una h.keepUntil st.nxt
          have hch2 := u32_sub_chain r.seg.header.ack h.keepUntil st.nxt
          have hrev := u32_sub_val h.keepUntil r.seg.header.ack
          have hrev2 := u32_sub_val r.seg.header.ack h.keepUntil
          have ha_lt := h.keepUntil.toNat_lt; have hb_lt := r.seg.header.ack.toNat_lt
          omega
        · simp only [st, hadv, Bool.false_eq_true, ↓reduceIte]
          have hlt_f : lt32 (sndState a xs).una (sndState a (xs ++ [.received r])).una = false := by
            rw [hsnd_step]; unfold sndStep
            simp only [st, hcond, hadv, Bool.false_eq_true, ↓reduceIte]
            cases hlt0 : lt32 st.una st.una with
            | false => rfl
            | true => rw [lt32_iff] at hlt0; simp at hlt0
          simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ih_bnd, ih_oct⟩
      · simp only [st, hcond, Bool.false_eq_true, ↓reduceIte]
        have hlt_f : lt32 (sndState a xs).una (sndState a (xs ++ [.received r])).una = false := by
          rw [hsnd_step]; unfold sndStep
          simp only [st, hcond, Bool.false_eq_true, ↓reduceIte]
          have hlt_self : lt32 st.una st.una = false := by
            cases hlt0 : lt32 st.una st.una with
            | false => rfl
            | true => rw [lt32_iff] at hlt0; simp at hlt0
          split_ifs <;> exact hlt_self
        simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && (sndState a xs).iss.isSome && (sndState a xs).wnd.isNone) = true <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true] <;> exact ⟨ih_bnd, ih_oct⟩
    | sent t =>
      set st := sndState a xs
      have henc : Encodes net t.seg t.bytes := hev_last.2.2.2.2.2.2.1
      have hsr : SendRules net (cfgOf secret) a xs t := hev_last.2.2.2.2.2.2.2.1
      have hdlen_le : t.seg.data.length ≤ 65535 := encodes_data_len_le henc
      have hseglen_le : t.seg.segLen ≤ 65537 := by
        unfold Segment.segLen; cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;> simp <;> omega
      have hfin_snoc : ourFinSeq (xs ++ [.sent t]) =
          match ourFinSeq xs with
          | some f => some f
          | none => if t.seg.header.flags.fin && !t.seg.header.flags.rst then some (finSeqOf t.seg) else none := by
        unfold ourFinSeq txs; rw [List.filterMap_append, List.find?_append]
        cases hfind : (xs.filterMap Event.tx?).find? (fun x => x.seg.header.flags.fin && !x.seg.header.flags.rst) with
        | some ev => simp
        | none =>
          simp only [Option.none_or, List.filterMap_cons, List.filterMap_nil, Event.tx?, List.find?_cons]
          cases t.seg.header.flags.fin <;> cases t.seg.header.flags.rst <;> simp
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · have hfin_eq : ourFinSeq (xs ++ [.sent t]) = ourFinSeq xs := by
          rw [hfin_snoc]
          rcases (Bool.or_eq_true _ _).mp hskip with hrst | hka
          · cases ourFinSeq xs <;> simp [hrst]
          · have hnf : t.seg.header.flags.fin = false := by
              unfold keepAliveForm at hka; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hka; exact hka.1.1.1.1.2
            cases ourFinSeq xs <;> simp [hnf]
        have hst_eq : sndState a (xs ++ [.sent t]) = st := by
          rw [hsnd_step]; unfold sndStep; simp [st, hskip]
        have hfr_eq : finReached a (xs ++ [.sent t]) = finReached a xs := by
          unfold finReached; rw [hfin_eq, hst_eq]
        rw [hfr_eq, hst_eq, hoct_step]; simp only [st, hskip, ↓reduceIte]
        exact ⟨ih_bnd, ih_oct⟩
      · have hrst_f : t.seg.header.flags.rst = false := by
          cases hr : t.seg.header.flags.rst with
          | false => rfl
          | true => exact absurd (by simp [hr]) hskip
        have hka_f : keepAliveForm st t.seg = false := by
          cases hk : keepAliveForm st t.seg with
          | false => rfl
          | true => exact absurd (by simp [hk]) hskip
        have hka_f' : keepAliveForm (sndState a xs) t.seg = false := hka_f
        have hsso := hsr.1; unfold SendSequenceOk at hsso
        simp only [hka_f', Bool.false_eq_true, ↓reduceIte] at hsso
        have hsso' := hsso hrst_f
        have hdwo : DataWindowOk a xs t.seg :=
          hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [DataWindowOk, hka_f', Bool.false_eq_true, ↓reduceIte] at hdwo
        have hdwo' := hdwo hrst_f
        -- General `sentOctets` fold preservation (handles retransmits whose `e0 ≤ una` cleanly!).
        have hfold_ok : ∀ (una' nxt' : UInt32) (iss_ok : Bool),
            iss_ok = true →
            ((nxt' - una').toNat ≤ 1073725442) →
            (∀ h ∈ sentOctets a xs,
              1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true) →
            (0 < t.seg.data.length →
              le32 (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length) nxt' = true) →
            (∀ i < t.seg.data.length,
              sentBefore a xs (t.seg.firstDataSeq + UInt32.ofNat i) = false →
              lt32 una' (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length) = true) →
            ∀ h ∈ (List.range t.seg.data.length).foldl (fun hs i =>
              let y := t.seg.firstDataSeq + UInt32.ofNat i
              let e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
              if hs.any (fun h => h.seq == y) then
                hs.map (fun h => if h.seq == y then
                  { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e0 then e0 else h.keepUntil }
                  else h)
              else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                            count := 1, originalInWindow := (match peerAckWindow a xs with
                              | none => false
                              | some (ak, w) => (List.range t.seg.data.length).all
                                  (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))),
                            keepUntil := e0 }]) (sentOctets a xs),
              iss_ok = true ∧
              1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true := by
          intro una' nxt' iss_ok hiss_ok hb_un hinit he0_le hnew_lt
          suffices ∀ (idxs : List Nat) (hs : List SentOctet),
              (∀ i ∈ idxs, i < t.seg.data.length) →
              (∀ y, sentBefore a xs y = true → hs.any (fun h => h.seq == y) = true) →
              (∀ h ∈ hs, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true) →
              ∀ h ∈ idxs.foldl (fun hs i =>
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                let e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
                if hs.any (fun h => h.seq == y) then
                  hs.map (fun h => if h.seq == y then
                    { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e0 then e0 else h.keepUntil }
                    else h)
                else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                              count := 1, originalInWindow := (match peerAckWindow a xs with
                                | none => false
                                | some (ak, w) => (List.range t.seg.data.length).all
                                    (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))),
                              keepUntil := e0 }]) hs,
                1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                lt32 una' h.keepUntil = true ∧ le32 h.keepUntil nxt' = true by
            intro h hh
            exact ⟨hiss_ok, this (List.range t.seg.data.length) (sentOctets a xs)
              (fun i hi => List.mem_range.mp hi) (fun _ hsb => hsb) hinit h hh⟩
          intro idxs
          induction idxs with
          | nil => intro hs _ _ hinv; exact hinv
          | cons i rest ihr =>
            intro hs hlt hsup hinv
            have hi : i < t.seg.data.length := hlt i List.mem_cons_self
            set e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            have he0_le' : le32 e0 nxt' = true := he0_le (by omega)
            have hdiff_y : (e0 - (t.seg.firstDataSeq + UInt32.ofNat i)).toNat = t.seg.data.length - i := by
              dsimp only [e0]
              have := u32_sub_val (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length)
                (t.seg.firstDataSeq + UInt32.ofNat i)
              have := u32_add_val t.seg.firstDataSeq (UInt32.ofNat t.seg.data.length)
              have := u32_add_val t.seg.firstDataSeq (UInt32.ofNat i)
              have dataFits : t.seg.data.length < 4294967296 := by omega
              have indexFits : i < 4294967296 := by omega
              have h4 : (UInt32.ofNat t.seg.data.length).toNat = t.seg.data.length := by
                exact UInt32.toNat_ofNat_of_lt' dataFits
              have h5 : (UInt32.ofNat i).toNat = i := by
                exact UInt32.toNat_ofNat_of_lt' indexFits
              have hf := t.seg.firstDataSeq.toNat_lt; omega
            apply ihr _ (fun j hj => hlt j (List.mem_cons_of_mem i hj))
            · intro y0 hsb0
              have hmem0 := List.any_eq_true.mp (hsup y0 hsb0)
              obtain ⟨h0, hh0, hseq0⟩ := hmem0
              dsimp only
              split
              · exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨h0, hh0, rfl⟩, by split <;> exact hseq0⟩
              · exact List.any_eq_true.mpr ⟨h0, List.mem_append_left _ hh0, hseq0⟩
            · intro h hh
              dsimp only at hh
              by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
              · simp only [hany, ↓reduceIte] at hh
                obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
                obtain ⟨k1, k2, k3, k4⟩ := hinv h0 hh0
                split
                · rename_i heq
                  have hseq_eq : h0.seq = t.seg.firstDataSeq + UInt32.ofNat i := beq_iff_eq.mp heq
                  by_cases hlt_ku : lt32 h0.keepUntil e0 = true
                  · simp only [hlt_ku, ↓reduceIte]
                    refine ⟨by rw [hseq_eq, hdiff_y]; omega,
                      by rw [hseq_eq, hdiff_y]; omega, ?_, he0_le'⟩
                    rw [lt32_iff] at k3 hlt_ku ⊢; rw [le32_iff] at k4 he0_le'
                    have hch1 := u32_sub_chain una' h0.keepUntil nxt'
                    have hch2 := u32_sub_chain h0.keepUntil e0 nxt'
                    have hch3 := u32_sub_chain una' h0.keepUntil e0
                    omega
                  · simp only [hlt_ku, Bool.false_eq_true, ↓reduceIte]; exact ⟨k1, k2, k3, k4⟩
                · exact ⟨k1, k2, k3, k4⟩
              · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hh
                rcases hh with hh0 | rfl
                · exact hinv h hh0
                · have hsb_f : sentBefore a xs (t.seg.firstDataSeq + UInt32.ofNat i) = false := by
                    cases hsb : sentBefore a xs (t.seg.firstDataSeq + UInt32.ofNat i) with
                    | false => rfl
                    | true => exact absurd (hsup _ hsb) hany
                  exact ⟨by dsimp only; rw [hdiff_y]; omega, by dsimp only; rw [hdiff_y]; omega,
                    hnew_lt i hi hsb_f, he0_le'⟩
        cases hiss : st.iss with
        | none =>
          by_cases hsyn : t.seg.isSyn = true
          · have hst' : sndState a (xs ++ [.sent t]) =
                { st with
                  iss := some t.seg.header.seq,
                  nxt := t.seg.header.seq + UInt32.ofNat t.seg.segLen,
                  una := t.seg.header.seq,
                  maxWnd := (sndState a (xs ++ [.sent t])).maxWnd } := by
              rw [hsnd_step]; unfold sndStep; simp [st, hskip, hiss, hsyn]
            have hfsyn : t.seg.header.flags.syn = true := by
              exact hsyn
            have hnfin : t.seg.header.flags.fin = false := hsso'.1 hfsyn
            have hseglen_eq : t.seg.segLen = t.seg.data.length + 1 := by
              unfold Segment.segLen; simp [hfsyn, hnfin]
            have hnxt_sub : ((t.seg.header.seq + UInt32.ofNat t.seg.segLen) - t.seg.header.seq).toNat = t.seg.segLen :=
              u32_add_sub_cancel t.seg.header.seq t.seg.segLen (by omega)
            have hno_oct : sentOctets a xs = [] := by
              cases ho : sentOctets a xs with
              | nil => rfl
              | cons h0 _ =>
                have h1 := (ih_oct h0 (by rw [ho]; exact List.mem_cons_self)).1
                rw [hiss] at h1; cases h1
            have he0_eq : t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length =
                t.seg.header.seq + UInt32.ofNat t.seg.segLen := by
              simp only [Segment.firstDataSeq, hfsyn, ↓reduceIte, hseglen_eq,
                UInt32.ofNat_add, UInt32.ofNat_one]
              rw [UInt32.add_assoc, UInt32.add_comm (1 : UInt32) (UInt32.ofNat t.seg.data.length)]
            rw [hst', hoct_step]
            simp only [hrst_f, hka_f', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun _ => by rw [hnxt_sub]; omega, ?_⟩
            apply hfold_ok t.seg.header.seq (t.seg.header.seq + UInt32.ofNat t.seg.segLen) true rfl
              (by rw [hnxt_sub]; omega)
              (fun h hh => by rw [hno_oct] at hh; cases hh)
              (fun _ => by rw [he0_eq]; exact (le32_iff _ _).mpr (by simp))
              (fun _ _ _ => by rw [he0_eq]; exact (lt32_iff _ _).mpr ⟨by rw [hnxt_sub]; omega, by rw [hnxt_sub]; omega⟩)
          · have hst' : sndState a (xs ++ [.sent t]) = st := by
              rw [hsnd_step]; unfold sndStep; simp [st, hskip, hiss, hsyn]
            have hfsyn_f : t.seg.header.flags.syn = false := by
              cases hf : t.seg.header.flags.syn with
              | false => rfl
              | true => exact absurd (by unfold Segment.isSyn; simp [hf, hrst_f]) hsyn
            have hdata_nil : t.seg.data.length = 0 := by
              by_contra hne
              have hd := hdwo' 0 (by omega)
              have noIss := TcpProtoSpec.SendStream.noIss_inv xs hevs_xs hiss
              have hpaw : peerAckWindow a xs = none := by
                unfold peerAckWindow
                rw [noIss.wnd]
                rfl
              rw [hpaw] at hd; rw [hfsyn_f] at hd; cases hd
            rw [hst', hoct_step]
            simp only [hrst_f, hka_f', Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              hdata_nil, List.range_zero, List.foldl_nil]
            constructor
            · intro impossible
              change st.iss.isSome = true at impossible
              rw [hiss] at impossible
              cases impossible
            · exact ih_oct
        | some i0 =>
          have hiss_xs : st.iss.isSome = true := by simp [hiss]
          have hb0 := ih_bnd hiss_xs
          have oldDistance : (st.nxt - st.una).toNat ≤ 1073725442 := by
            have allowance : (if finReached a xs then 1 else 0) ≤ 1 := by
              split <;> omega
            omega
          set e := t.seg.header.seq + UInt32.ofNat t.seg.segLen
          set nxt' := if lt32 st.nxt e then e else st.nxt
          have hst' : sndState a (xs ++ [.sent t]) = { st with nxt := nxt' } := by
            rw [hsnd_step]; unfold sndStep; simp [st, hskip, hiss, nxt', e]
          have hfr_stay : nxt' = st.nxt → (if finReached a xs then 1 else 0) ≤
              (if finReached a (xs ++ [.sent t]) then 1 else 0) := by
            intro hstay
            unfold finReached
            rw [hfin_snoc, hst', hstay]
            cases ourFinSeq xs <;> simp [st]
          have hb_new : (nxt' - st.una).toNat ≤
              1073725441 + (if finReached a (xs ++ [.sent t]) then 1 else 0) := by
            by_cases hlt : lt32 st.nxt e = true
            · have hnxt'_eq : nxt' = e := by simp [nxt', hlt]
              rw [hnxt'_eq]
              by_cases hfsyn : t.seg.header.flags.syn = true
              · have hseq_eq : t.seg.header.seq = i0 := hsr.2.2.2.1 hfsyn i0 hiss
                have hnsa : st.synAcked = false := by
                  by_cases hack : t.seg.header.flags.ack = true
                  · exact (hsr.2.2.2.2.2.1 hfsyn hack).2.1
                  · have hack_f : t.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
                    have hph := hsr.2.2.2.2.1 hfsyn hack_f
                    cases hsa : st.synAcked with
                    | false => rfl
                    | true =>
                      exfalso
                      have hps := sndState_synAcked_imp_peerSyn xs hevs_xs hsa
                      have hest : established a xs = true := by unfold established; simp [hps, st, hsa]
                      unfold phase at hph; simp [hest] at hph
                have huna_eq : st.una = i0 :=
                  Option.some.inj ((sndState_synAcked_una_iss a xs hiss_xs hnsa).symm.trans hiss)
                rw [huna_eq]; dsimp only [e]; rw [hseq_eq, u32_add_sub_cancel i0 t.seg.segLen (by omega)]; omega
              · have hfsyn_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hfsyn
                have hle_seq : le32 t.seg.header.seq st.nxt = true := (hsr.2.2.2.2.2.2.1 hfsyn_f hrst_f).2.2.1
                by_cases hdnil : t.seg.data.length = 0
                · by_cases hfin : t.seg.header.flags.fin = true
                  · have hseglen1 : t.seg.segLen = 1 := by unfold Segment.segLen; simp [hfsyn_f, hfin, hdnil]
                    have he1 : e = t.seg.header.seq + 1 := by dsimp only [e]; rw [hseglen1]; rfl
                    rw [lt32_iff] at hlt; rw [le32_iff] at hle_seq
                    have hch := u32_sub_chain t.seg.header.seq st.nxt e
                    have hesub : (e - t.seg.header.seq).toNat = 1 := by rw [he1]; exact u32_add_sub_cancel _ 1 (by omega)
                    have hseq_nxt : t.seg.header.seq = st.nxt := by
                      have h0 : (st.nxt - t.seg.header.seq).toNat = 0 := by omega
                      have zero : st.nxt - t.seg.header.seq = 0 := UInt32.toNat_inj.mp h0
                      have same : st.nxt = t.seg.header.seq := by
                        simpa using UInt32.sub_eq_iff_eq_add.mp zero
                      exact same.symm
                    have hfs : finSeqOf t.seg = st.nxt := by
                      simp [finSeqOf, hseglen1, hseq_nxt]
                    have hfr_before : finReached a xs = false := by
                      unfold finReached
                      cases hf : ourFinSeq xs with
                      | none => rfl
                      | some f =>
                        have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                        rw [← hfeq, hfs]; simp [st]
                    have hfr_after : finReached a (xs ++ [.sent t]) = true := by
                      unfold finReached; rw [hfin_snoc, hst', hnxt'_eq]
                      have hsub1 : (e - st.nxt).toNat = 1 := by rw [he1, hseq_nxt]; exact u32_add_sub_cancel _ 1 (by omega)
                      cases hf : ourFinSeq xs with
                      | none => simp [hfin, hrst_f, hfs, hsub1]
                      | some f =>
                        have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                        simp [← hfeq, hfs, hsub1]
                    have he_nxt1 : (e - st.una).toNat = (st.nxt - st.una).toNat + 1 := by
                      have hch2 := u32_sub_chain st.una st.nxt e
                      have hes : (e - st.nxt).toNat = 1 := by rw [he1, hseq_nxt]; exact u32_add_sub_cancel _ 1 (by omega)
                      have allowance : (if finReached a xs then 1 else 0) ≤ 1 := by
                        split <;> omega
                      have fits : (st.nxt - st.una).toNat + 1 < 4294967296 := by omega
                      simpa only [hes, Nat.mod_eq_of_lt fits] using hch2
                    rw [hfr_before] at hb0; rw [hfr_after]
                    simp only [Bool.false_eq_true, ↓reduceIte] at hb0; simp only [↓reduceIte]; omega
                  · have hfin_f : t.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hfin
                    have hseglen0 : t.seg.segLen = 0 := by unfold Segment.segLen; simp [hfsyn_f, hfin_f, hdnil]
                    have he0 : e = t.seg.header.seq := by dsimp only [e]; rw [hseglen0]; simp
                    rw [he0, lt32_iff] at hlt; rw [le32_iff] at hle_seq
                    have h1 := u32_sub_val t.seg.header.seq st.nxt
                    have h2 := u32_sub_val st.nxt t.seg.header.seq
                    have ha := t.seg.header.seq.toNat_lt; have hb := st.nxt.toNat_lt; omega
                · have hpos : 0 < t.seg.data.length := Nat.pos_of_ne_zero hdnil
                  set y := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
                  have hd := hdwo' (t.seg.data.length - 1) (by omega)
                  have hpaw : ∃ w, peerAckWindow a xs = some (st.una, w) ∧ w ≤ 1073725440 := by
                    cases hp : peerAckWindow a xs with
                    | none => rw [hp] at hd; rw [hfsyn_f] at hd; cases hd
                    | some aw =>
                      rcases aw with ⟨ak, w⟩
                      unfold peerAckWindow at hp
                      cases hw : st.wnd with
                      | none => rw [hw] at hp; cases hp
                      | some wnd =>
                        rcases wnd with ⟨wl1, wl2, ww⟩
                        rw [hw] at hp
                        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                        obtain ⟨rfl, rfl⟩ := hp
                        exact ⟨ww, rfl, le_trans (sndState_wnd_le_maxWnd a xs wl1 wl2 ww hw) hmw_xs⟩
                  obtain ⟨w, hpaw, hw_le⟩ := hpaw
                  rw [hpaw] at hd
                  change (y - st.una).toNat < w ∨
                    (w = 0 ∧ (y - st.una).toNat = 0) ∨ _ at hd
                  have he_from_y : (e - y).toNat = 1 + (if t.seg.header.flags.fin then 1 else 0) := by
                    have advance : e = y + UInt32.ofNat
                        (1 + if t.seg.header.flags.fin then 1 else 0) := by
                      dsimp only [e, y]
                      simp only [Segment.firstDataSeq, Segment.segLen, hfsyn_f,
                        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                      rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                      congr 2
                      omega
                    rw [advance]
                    exact u32_add_sub_cancel y _ (by cases t.seg.header.flags.fin <;> decide)
                  have increment : (e - y).toNat ≤ 2 := by
                    rw [he_from_y]
                    split <;> omega
                  have hfr_if_fin : t.seg.header.flags.fin = true → finReached a (xs ++ [.sent t]) = true := by
                    intro hfin
                    have he_fin1 : (e - finSeqOf t.seg).toNat = 1 := by
                      have positive : 0 < t.seg.segLen := by unfold Segment.segLen; omega
                      have advance : e = finSeqOf t.seg + UInt32.ofNat 1 := by
                        dsimp only [e]
                        unfold finSeqOf
                        rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                        congr 2
                        omega
                      rw [advance]
                      exact u32_add_sub_cancel _ 1 (by decide)
                    unfold finReached; rw [hfin_snoc, hst', hnxt'_eq]
                    cases hf : ourFinSeq xs with
                    | none => simp [hfin, hrst_f, he_fin1]
                    | some f =>
                      have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                      simp [← hfeq, he_fin1]
                  rcases hd with h1 | ⟨h2a, h2b⟩ | ⟨hsb, _, _⟩
                  · have hch := u32_sub_chain st.una y e
                    by_cases hfin : t.seg.header.flags.fin = true
                    · rw [hfr_if_fin hfin]; simp only [hfin, ↓reduceIte] at he_from_y ⊢; omega
                    · simp only [hfin, Bool.false_eq_true, ↓reduceIte] at he_from_y; omega
                  · have hch := u32_sub_chain st.una y e; omega
                  · unfold sentBefore at hsb
                    obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hsb
                    have hseq_eq : h0.seq = y := beq_iff_eq.mp hseq0
                    obtain ⟨_, hk1, hk2, hult, hkle⟩ := ih_oct h0 hh0
                    change lt32 st.una h0.keepUntil = true at hult
                    change le32 h0.keepUntil st.nxt = true at hkle
                    rw [lt32_iff] at hult hlt; rw [le32_iff] at hkle
                    have hch_yh := u32_sub_chain h0.seq h0.keepUntil st.nxt
                    have hch_uh := u32_sub_chain st.una h0.keepUntil st.nxt
                    have hnxt_y : 1 ≤ (st.nxt - y).toNat ∧ (st.nxt - y).toNat ≤ 1073725442 + 65535 := by
                      rw [← hseq_eq]; omega
                    have hch_ye := u32_sub_chain y st.nxt e
                    by_cases hfin : t.seg.header.flags.fin = true
                    · simp only [hfin, ↓reduceIte] at he_from_y
                      have hny1 : (st.nxt - y).toNat = 1 := by omega
                      have hen1 : (e - st.nxt).toNat = 1 := by omega
                      have hfin_eq_nxt : finSeqOf t.seg = st.nxt := by
                        have hfs : finSeqOf t.seg = y + 1 := by
                          dsimp only [y]
                          simp only [finSeqOf, Segment.firstDataSeq, Segment.segLen,
                            hfsyn_f, hfin, Bool.false_eq_true, ↓reduceIte,
                            Nat.add_zero, Nat.add_sub_cancel]
                          rw [UInt32.add_assoc]
                          change t.seg.header.seq + UInt32.ofNat t.seg.data.length =
                            t.seg.header.seq + (UInt32.ofNat (t.seg.data.length - 1) + UInt32.ofNat 1)
                          rw [← UInt32.ofNat_add]
                          congr 2
                          omega
                        rw [hfs]
                        have distance : st.nxt - y = (1 : UInt32) := UInt32.toNat_inj.mp hny1
                        have same : st.nxt = 1 + y := UInt32.sub_eq_iff_eq_add.mp distance
                        exact (same.trans (UInt32.add_comm _ _)).symm
                      have hfr_before : finReached a xs = false := by
                        unfold finReached
                        cases hf : ourFinSeq xs with
                        | none => rfl
                        | some f =>
                          have hfeq : finSeqOf t.seg = f := by have := hsso'.2.2 hfin; rw [hf] at this; exact this
                          rw [← hfeq, hfin_eq_nxt]; simp [st]
                      have hch_ue := u32_sub_chain st.una st.nxt e
                      have fits : (st.nxt - st.una).toNat + 1 < 4294967296 := by omega
                      have nextDistance : (e - st.una).toNat = (st.nxt - st.una).toNat + 1 := by
                        simpa only [hen1, Nat.mod_eq_of_lt fits] using hch_ue
                      rw [hfr_before] at hb0; rw [hfr_if_fin hfin]
                      simp only [Bool.false_eq_true, ↓reduceIte] at hb0; simp only [↓reduceIte]; omega
                    · simp only [hfin, Bool.false_eq_true, ↓reduceIte] at he_from_y; omega
            · have hnxt'_eq : nxt' = st.nxt := by simp [nxt', hlt]
              have := hfr_stay hnxt'_eq
              rw [hnxt'_eq]; omega
          have hb_new_2 : (nxt' - st.una).toNat ≤ 1073725442 := by
            have allowance : (if finReached a (xs ++ [.sent t]) then 1 else 0) ≤ 1 := by
              split <;> omega
            omega
          have hle_nxt' : ∀ x : UInt32, lt32 st.una x = true → le32 x st.nxt = true → le32 x nxt' = true := by
            intro x hux hxn
            dsimp only [nxt']
            by_cases hlt : lt32 st.nxt e = true
            · simp only [hlt, ↓reduceIte]
              have hbe : (e - st.una).toNat ≤ 1073725442 := by
                simpa only [nxt', hlt, ↓reduceIte] using hb_new_2
              rw [lt32_iff] at hux hlt; rw [le32_iff] at hxn ⊢
              have hch1 := u32_sub_chain st.una x st.nxt
              have hch2 := u32_sub_chain st.una st.nxt e
              have hch3 := u32_sub_chain x st.nxt e
              omega
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hxn
          rw [hst', hoct_step]
          simp only [hrst_f, hka_f', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ => hb_new, ?_⟩
          apply hfold_ok st.una nxt' st.iss.isSome hiss_xs hb_new_2
            (fun h hh => by
              obtain ⟨_, k1, k2, k3, k4⟩ := ih_oct h hh
              exact ⟨k1, k2, k3, hle_nxt' h.keepUntil k3 k4⟩)
          · -- `he0_le : 0 < data.length → le32 e0 nxt' = true`
            intro hpos
            set e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            have he_ge_e0 : (e - e0).toNat = if t.seg.header.flags.fin then 1 else 0 := by
              have start : t.seg.firstDataSeq = t.seg.header.seq +
                  UInt32.ofNat (if t.seg.header.flags.syn then 1 else 0) := by
                cases hs : t.seg.header.flags.syn <;> simp [Segment.firstDataSeq, hs]
              have advance : e = e0 + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) := by
                dsimp only [e, e0]
                rw [start, UInt32.add_assoc, UInt32.add_assoc,
                  ← UInt32.ofNat_add, ← UInt32.ofNat_add]
                congr 2
                unfold Segment.segLen
                omega
              rw [advance]
              exact u32_add_sub_cancel _ _ (by cases t.seg.header.flags.fin <;> decide)
            have endIncrement : (e - e0).toNat ≤ 1 := by
              rw [he_ge_e0]
              split <;> omega
            dsimp only [nxt']
            by_cases hlt : lt32 st.nxt e = true
            · simp only [hlt, ↓reduceIte, le32_iff]; omega
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
              -- `¬ lt32 st.nxt e`: prove `le32 e0 st.nxt` using `DataWindowOk` on `y = firstDataSeq + (data.length - 1)`!
              set y := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
              have he0_y : (e0 - y).toNat = 1 := by
                have advance : e0 = y + UInt32.ofNat 1 := by
                  dsimp only [e0, y]
                  rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                  congr 2
                  omega
                rw [advance]
                exact u32_add_sub_cancel _ 1 (by decide)
              have hle_of_lt_una :
                  (0 < (e0 - st.una).toNat ∧ (e0 - st.una).toNat ≤ 1073790977) →
                  le32 e0 st.nxt = true := by
                intro ⟨positiveEnd, boundedEnd⟩
                have hnot_lt : ¬ (0 < (e - st.nxt).toNat ∧ (e - st.nxt).toNat < 2147483648) :=
                  fun hc => hlt ((lt32_iff st.nxt e).mpr hc)
                rw [le32_iff]
                have hch1 := u32_sub_chain st.una e0 e
                have hch2 := u32_sub_chain st.una st.nxt e
                have hch3 := u32_sub_chain e0 st.nxt e
                have hrev := u32_sub_val st.nxt e0
                have hrev2 := u32_sub_val e0 st.nxt
                have forwardBound := (e - st.nxt).toNat_lt
                have reverseBound := (st.nxt - e0).toNat_lt
                have ha := st.nxt.toNat_lt; have hb := e0.toNat_lt; omega
              have hd := hdwo' (t.seg.data.length - 1) (by omega)
              cases hp : peerAckWindow a xs with
              | none =>
                rw [hp] at hd
                have hseq_eq : t.seg.header.seq = i0 := hsr.2.2.2.1 hd i0 hiss
                have hnsa : st.synAcked = false := by
                  by_cases hack : t.seg.header.flags.ack = true
                  · exact (hsr.2.2.2.2.2.1 hd hack).2.1
                  · have hack_f : t.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
                    have hph := hsr.2.2.2.2.1 hd hack_f
                    cases hsa : st.synAcked with
                    | false => rfl
                    | true =>
                      exfalso
                      have hps := sndState_synAcked_imp_peerSyn xs hevs_xs hsa
                      have hest : established a xs = true := by unfold established; simp [hps, st, hsa]
                      unfold phase at hph; simp [hest] at hph
                have huna_eq : st.una = i0 := Option.some.inj ((sndState_synAcked_una_iss a xs hiss_xs hnsa).symm.trans hiss)
                apply hle_of_lt_una
                rw [huna_eq]
                have he0_sub : (e0 - i0).toNat = 1 + t.seg.data.length := by
                  have advance : e0 = i0 + UInt32.ofNat (1 + t.seg.data.length) := by
                    dsimp only [e0]
                    simp only [Segment.firstDataSeq, hd, ↓reduceIte, hseq_eq]
                    rw [UInt32.add_assoc, UInt32.ofNat_add, UInt32.ofNat_one]
                  rw [advance]
                  exact u32_add_sub_cancel _ _ (by omega)
                omega
              | some aw =>
                rcases aw with ⟨ak, w⟩
                have hak_w : ak = st.una ∧ w ≤ 1073725440 := by
                  unfold peerAckWindow at hp
                  cases hw : st.wnd with
                  | none => rw [hw] at hp; cases hp
                  | some wnd =>
                    rcases wnd with ⟨wl1, wl2, ww⟩
                    rw [hw] at hp
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                    obtain ⟨rfl, rfl⟩ := hp
                    exact ⟨rfl, le_trans (sndState_wnd_le_maxWnd a xs wl1 wl2 ww hw) hmw_xs⟩
                obtain ⟨rfl, hw_le⟩ := hak_w
                rw [hp] at hd
                change (y - st.una).toNat < w ∨
                  (w = 0 ∧ (y - st.una).toNat = 0) ∨ _ at hd
                rcases hd with h1 | ⟨h2a, h2b⟩ | ⟨hsb, _, _⟩
                · apply hle_of_lt_una; have hch := u32_sub_chain st.una y e0; omega
                · apply hle_of_lt_una; have hch := u32_sub_chain st.una y e0; omega
                · unfold sentBefore at hsb
                  obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hsb
                  have hseq_eq : h0.seq = y := beq_iff_eq.mp hseq0
                  obtain ⟨_, hk1, hk2, hult, hkle⟩ := ih_oct h0 hh0
                  change lt32 st.una h0.keepUntil = true at hult
                  change le32 h0.keepUntil st.nxt = true at hkle
                  rw [lt32_iff] at hult; rw [le32_iff] at hkle ⊢
                  have hch1 := u32_sub_chain h0.seq h0.keepUntil st.nxt
                  have hch2 := u32_sub_chain st.una h0.keepUntil st.nxt
                  have hch3 := u32_sub_chain y e0 st.nxt
                  rw [hseq_eq] at hch1 hk1 hk2
                  have firstFits : (h0.keepUntil - st.una).toNat +
                      (st.nxt - h0.keepUntil).toNat < 4294967296 := by omega
                  rw [Nat.mod_eq_of_lt firstFits] at hch2
                  have secondFits : (h0.keepUntil - y).toNat +
                      (st.nxt - h0.keepUntil).toNat < 4294967296 := by omega
                  rw [Nat.mod_eq_of_lt secondFits] at hch1
                  have endpointBound := (st.nxt - e0).toNat_lt
                  omega
          · -- Every newly sent byte is ahead of UNA through this output.
            intro i hi hsb_f
            set y := t.seg.firstDataSeq + UInt32.ofNat i
            set e0 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
            have he0_y : (e0 - y).toNat = t.seg.data.length - i := by
              have advance : e0 = y + UInt32.ofNat (t.seg.data.length - i) := by
                dsimp only [e0, y]
                rw [UInt32.add_assoc, ← UInt32.ofNat_add]
                congr 2
                omega
              rw [advance]
              exact u32_add_sub_cancel _ _ (by omega)
            have hd := hdwo' i hi
            cases hp : peerAckWindow a xs with
            | none =>
              rw [hp] at hd
              have hseq_eq : t.seg.header.seq = i0 := hsr.2.2.2.1 hd i0 hiss
              have hnsa : st.synAcked = false := by
                by_cases hack : t.seg.header.flags.ack = true
                · exact (hsr.2.2.2.2.2.1 hd hack).2.1
                · have hack_f : t.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
                  have hph := hsr.2.2.2.2.1 hd hack_f
                  cases hsa : st.synAcked with
                  | false => rfl
                  | true =>
                    exfalso
                    have hps := sndState_synAcked_imp_peerSyn xs hevs_xs hsa
                    have hest : established a xs = true := by unfold established; simp [hps, st, hsa]
                    unfold phase at hph; simp [hest] at hph
              have huna_eq : st.una = i0 := Option.some.inj ((sndState_synAcked_una_iss a xs hiss_xs hnsa).symm.trans hiss)
              rw [huna_eq, lt32_iff]
              have he0_sub : (e0 - i0).toNat = 1 + t.seg.data.length := by
                have advance : e0 = i0 + UInt32.ofNat (1 + t.seg.data.length) := by
                  dsimp only [e0]
                  simp only [Segment.firstDataSeq, hd, ↓reduceIte, hseq_eq]
                  rw [UInt32.add_assoc, UInt32.ofNat_add, UInt32.ofNat_one]
                rw [advance]
                exact u32_add_sub_cancel _ _ (by omega)
              omega
            | some aw =>
              rcases aw with ⟨ak, w⟩
              have hak_w : ak = st.una ∧ w ≤ 1073725440 := by
                unfold peerAckWindow at hp
                cases hw : st.wnd with
                | none => rw [hw] at hp; cases hp
                | some wnd =>
                  rcases wnd with ⟨wl1, wl2, ww⟩
                  rw [hw] at hp
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                  obtain ⟨rfl, rfl⟩ := hp
                  exact ⟨rfl, le_trans (sndState_wnd_le_maxWnd a xs wl1 wl2 ww hw) hmw_xs⟩
              obtain ⟨rfl, hw_le⟩ := hak_w
              rw [hp] at hd
              change (y - st.una).toNat < w ∨
                (w = 0 ∧ (y - st.una).toNat = 0) ∨ _ at hd
              rcases hd with h1 | ⟨h2a, h2b⟩ | ⟨hsb, _, _⟩
              · rw [lt32_iff]; have hch := u32_sub_chain st.una y e0; omega
              · rw [lt32_iff]; have hch := u32_sub_chain st.una y e0; omega
              · rw [hsb_f] at hsb; cases hsb
    | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ | closed _ _ =>
      have previous := ih hevs_xs hmw_xs
      simp_rw [finReached, Bool.decide_and] at previous
      rw [hoct_step]
      convert previous using 1 <;>
        simp [finReached, ourFinSeq, txs, sndState, withPrefix_snoc_local,
          List.foldl_append, sndStep, Event.tx?, Bool.decide_and]
      all_goals rfl

/-- When `st.una = st.nxt` (no unacknowledged sequence space), `dupAcks = 0`, `inRecovery = false`,
and `(lossEpisode).1 = none`. -/
theorem una_eq_nxt_cong_clean {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hmaxWnd : (sndState a (proj tr)).maxWnd ≤ 1073725440)
    (huna_eq : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt) :
    dupAcks a tr = 0 ∧ inRecovery a tr = false ∧ (lossEpisode a tr).1 = none := by
  have hshape0 : ShapeOk tr := htr.1
  have hevs : ∀ pe ∈ withPrefix (proj tr), EventOk net (cfgOf secret) a pe :=
    htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have hloss_ok : LossDetectedOk a tr :=
    htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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
      | lowerDeferred _ _ _ | idleRestart _ _ | ecnHoldReleased _ =>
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

/-! ## 4. `rmi_ecn_hold_clear_expired` -/

/-- The data end passes ISS at an ECN hold release with nothing outstanding: the release
(CLAUDE-ecn-hold, `TcpLayerTier1.releasedEcn`, src/output.rs) writes `reduced_until := data end`,
so the reduction marker (ecn_sync clause 11, `MarkerCovers`) covers the data end and ISS + 1
exactly when the data end is at least ISS + 1. With our FIN sent at `at'`, ISS < `at'` < SND.MAX
(`RowReads.fin_past_iss`), so the data end SND.MAX - 1 is at least `at'` >= ISS + 1. With none
sent the data end is SND.MAX = SND.UNA, and SND.UNA > ISS: a hold is never set while our SYN is
unacknowledged (`RowReads.iss_guard`, `hnoHold`). -/
theorem rmi_ecn_hold_clear_expired_markerCovers {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (huna_eq : row.send.una = row.send.max) (hhold : row.ecn.timer_hold = true)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hnoHold : row.send.una = row.send.iss → row.ecn.timer_hold = false)
    (hfin : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.iss.val < at'.val ∧ at'.val < row.send.max.val) :
    row.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd row.send).val := by
  have hne : row.send.una.val ≠ row.send.iss.val := fun h => by
    rw [hnoHold (UScalar.eq_of_val_eq h)] at hhold; cases hhold
  have hmax : row.send.una.val = row.send.max.val := congrArg UScalar.val huna_eq
  unfold TcpLayerTier1.eceDataEnd
  split
  · rename_i at' hf
    obtain ⟨h1, h2⟩ := hfin at' hf
    rw [RttProofs.saturating_sub_u64_val]
    have hone : (1#u64).val = 1 := rfl
    omega
  · omega

theorem rmi_ecn_hold_clear_expired {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {mask : U8}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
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
      (entries (extendLast inc (.entry (.timerExpired now.val))).log) inc.start.isReopened)
    (hnm' : nm ∈ names (toHostLog (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)]))) :
    RowMatchesInc lwB lwE
      (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)]) nm
      { row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := seq.FAR },
        incarnation.ecn := TcpLayerTier1.releasedEcn row }
      (extendLast inc (.entry (.timerExpired now.val))) := by
  set inc' := extendLast inc (.entry (.timerExpired now.val)) with hinc'_def
  have htr' : entries inc'.log = entries inc.log ++ [.timerExpired now.val] := by
    rw [hinc'_def]; unfold extendLast Conn.log; dsimp only
    rw [← List.append_assoc, entries_snoc_entry]
  have hproj' : proj (entries inc'.log) = inc.proto := by
    rw [htr', proj_snoc_timerExpired]; rfl
  have hproto' : inc'.proto = inc.proto := hproj'
  have hlc_call : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc'.log) f = lastCall (entries inc.log) f := fun f => by
    unfold lastCall; rw [htr', List.reverse_append]; rfl
  have hlist' : listens inc'.log = listens inc.log := by
    unfold listens lastCall; rw [htr', List.reverse_append]; rfl
  have hlistening' : listening (entries inc'.log) = listening (entries inc.log) := by
    unfold listening; rw [hlc_call, hproj']; rfl
  have hlive' : connectionLive inc'.agreed (entries inc'.log) inc'.start.isReopened =
      connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
    have hopen' : (entries inc'.log).any Entry.openCall = (entries inc.log).any Entry.openCall := by
      rw [htr', List.any_append]; simp [Entry.openCall]
    unfold connectionLive; rw [hopen', hproj']; rfl
  have hsendS' : sendStream (entries inc'.log) = sendStream (entries inc.log) := by
    unfold sendStream; rw [htr', List.filterMap_append]; simp
  have hrecvS' : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    unfold receivedStream; rw [htr', List.filterMap_append]; simp
  have hwr' : written (entries inc'.log) = written (entries inc.log) := by
    unfold written; rw [hsendS']
  have hsn' : sentNew inc'.agreed (entries inc'.log) = sentNew inc.agreed (entries inc.log) := by
    unfold sentNew; rw [htr', prefixes_snoc_local, List.map_append, List.sum_append]; simp; rfl
  have hcong_now : congestionNow (entries inc'.log) = congestionNow (entries inc.log) := by
    unfold congestionNow; rw [htr', List.reverse_append]; rfl
  have hurg' : urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log) := by
    unfold urgentEndOffset
    rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlast : lastReductionOffset inc'.agreed (entries inc'.log) =
      some (sentNew inc'.agreed (entries inc.log)) := by
    unfold lastReductionOffset
    rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hred_true : reducedThisWindow inc'.agreed (entries inc'.log) = true := by
    unfold reducedThisWindow
    rw [hlast, hsn']; simp
    exact Or.inr (Nat.le_refl _)
  have heo_none : ∀ hft : HasFourTuple row.state, earliestOutstanding inc.agreed inc.proto = none := by
    intro hft
    have h := earliestOutstanding_of_row hrm hft (hiss hft)
      (Nat.le_of_eq (congrArg UScalar.val huna_eq)) (by
        change row.send.max.val - row.send.una.val ≤ 1073741826
        rw [huna_eq, Nat.sub_self]
        decide)
    have hnot : ¬ (row.send.una.val < row.send.max.val) := by rw [huna_eq]; omega
    simpa [hnot] using h
  refine
    { in_names := hnm'
      not_ended := by rw [hproto']; exact hrm.not_ended
      not_awaiting_rst := by rw [hproto']; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hproto']; exact hrm.not_pending_abort
      no_abort_call := by rw [htr', List.any_append]; simpa [Entry.abortCall] using hrm.no_abort_call
      no_owed_rst := by rw [hproto']; exact hrm.no_owed_rst
      no_pending_obl := hno'
      sent_le_now := by intro t ht; rw [hproto']; exact hrm.sent_le_now t ht
      pair_eq := hrm.pair_eq
      phase_eq := by rw [hproto']; exact hrm.phase_eq
      listening_eq := by rw [hlistening']; exact hrm.listening_eq
      listen_sync := fun hlis => absurd hlis hnot_lis
      syn_sent_syns := by intro hs; rw [hproto']; exact hrm.syn_sent_syns hs
      syn_recv_passive := by intro hs; rw [hproto']; exact hrm.syn_recv_passive hs
      syn_recv_reopened := hrm.syn_recv_reopened
      syn_recv_not_resumed := hrm.syn_recv_not_resumed
      syn_recv_listen_carried := fun hsr hp hftw => by
        change row.state = .SynReceived at hsr
        have hph : phase inc.agreed inc.proto ≠ .start := by
          rw [hrm.phase_eq]
          simp [rowPhase, hsr]
        have hlc : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          rw [hinc'_def]; unfold extendLast Conn.log; dsimp only
          rw [← List.append_assoc]
          exact listenCarried_snoc_nonUser_nonStart inc.agreed inc.log (.timerExpired now.val) hph
            (fun _ _ h => by cases h) (fun _ h => by simp [Entry.event?] at h)
        have haw : awaitsAt nm
            (toHostLog (l ++ [.host (.conn nm
              ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)])) =
            awaitsAt nm (toHostLog l) := by
          rw [toHostLog_append]
          exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
            ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩ (toHostLog l) rfl
        dsimp only [inc', extendLast] at hlc ⊢
        simpa [hlc, haw] using hrm.syn_recv_listen_carried hsr hp hftw
      agreed_scaling_sync := fun hft hns => by rw [hproto']; exact hrm.agreed_scaling_sync hft hns
      agreed_sack_sync := fun hft hns htw => by rw [hproto']; exact hrm.agreed_sack_sync hft hns htw
      repair_sack_sync := hrm.repair_sack_sync
      live_sync := fun hft => ⟨by rw [hlive']; exact (hrm.live_sync hft).1,
        fun hs => by rw [hlist']; exact (hrm.live_sync hft).2 hs⟩
      state_sync := fun hft => by rw [hproto']; exact hrm.state_sync hft
      fin_called_iff := fun hft => by
        rw [htr', List.any_append]; simpa [Entry.closeCall] using hrm.fin_called_iff hft
      fin_in_closing := hrm.fin_in_closing
      fin_sent_iff := fun hft => by rw [hproto']; exact hrm.fin_sent_iff hft
      snd_sync := fun hft hlt => by rw [hproto']; exact hrm.snd_sync hft hlt
      unsent_syn_no_syns := fun hft heq => by rw [hproto']; exact hrm.unsent_syn_no_syns hft heq
      rcv_sync := fun hft hns => by rw [hproto']; exact hrm.rcv_sync hft hns
      rx_ack_window_sync := fun hft => by rw [hproto']; exact hrm.rx_ack_window_sync hft
      rx_urgent_sync := fun hft hns hfin => by rw [hproto', hrecvS']; exact hrm.rx_urgent_sync hft hns hfin
      early_above_next := fun hft => hrm.early_above_next hft
      kept_fin_backed := fun hft => hrm.kept_fin_backed hft
      rx_urgent_floor := fun hft hns hfin => by rw [hproto', hrecvS']; exact hrm.rx_urgent_floor hft hns hfin
      agreed_sync := fun hft hns => by rw [hproto']; exact hrm.agreed_sync hft hns
      our_syns_ws := by rw [hproto']; exact hrm.our_syns_ws
      ts_sync := fun hft hst => by rw [hproto']; exact hrm.ts_sync hft hst
      settings_sync := by
        obtain ⟨s1, s2, s3, s5, s6, s7, s8, s9, s10, s11⟩ := hrm.settings_sync
        refine ⟨by simpa [nagleOn, hlc_call] using s1,
          by simpa [cubicOn, hlc_call] using s2,
          by simpa [r2Now, hlc_call] using s3,
          by simpa [userTimeoutNow, hlc_call] using s5,
          by simpa [keepAliveNow, hlc_call] using s6,
          fun hne => by simpa [keepAliveNow, hlc_call] using s7 hne,
          by simpa [reportsOn, hlc_call] using s8,
          by simpa [diffservNow, hlc_call] using s9,
          by simpa [ttlNow, hlc_call] using s10,
          by simpa [openedPassively, hlc_call] using s11⟩
      cubic_sync := fun four notTimeWait active => by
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
      cong_sync := fun hft hest => by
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
      ecn_sync := fun hft => by
        obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _, _⟩ := hrm.ecn_sync hft
        refine ⟨by rw [hproto']; exact e1, by rw [hproto']; exact e2, by rw [hproto']; exact e3,
          by rw [hproto']; exact e4, by rw [hproto']; exact e5, by rw [hproto']; exact e6,
          (fun _ => hred_true), ?_,
          TcpLayerTopInv.reductionWindow_at_sent (hlast.trans (congrArg some hsn'.symm))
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
      owed_sync := fun hft => by rw [hproto']; exact hrm.owed_sync hft
      receive_mss_ok := hrm.receive_mss_ok
      path_room := by rw [hproto']; exact hrm.path_room
      early_fin_below_edge := hrm.early_fin_below_edge
      syn_unacked_fin_sent := hrm.syn_unacked_fin_sent
      syn_unacked_syn_acks := fun hft hu hns hnc => by rw [hproto'] at hnc ⊢; exact hrm.syn_unacked_syn_acks hft hu hns hnc
      syn_ack_ts_offer := syn_ack_ts_offer_of_append hrm rfl rfl rfl rfl (by rw [hproto']) (by rw [hproto']) ⟨_, htr'⟩
      stream_closed := by
        -- nothing outstanding (SND.UNA = SND.MAX): the release is no `tim` / `cwndTim` trigger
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
            first | exact hft trivial | cases hph | exact hnot_lis rfl
      unacked_rx_le := unackedRxLe_congr hrm.unacked_rx_le rfl rfl rfl rfl hproto'
      syn_unacked_no_text := hrm.syn_unacked_no_text
      syn_ack_peer_sync := fun hft hs hu => by rw [hproto']; exact hrm.syn_ack_peer_sync hft hs hu
      ecn_setup_syn_ack := fun hft he hu => by rw [hproto']; exact hrm.ecn_setup_syn_ack hft he hu
      urgent_sync := fun hft => by rw [hurg', hproto']; exact hrm.urgent_sync hft
      alive_sync := fun hft => by rw [hproto']; exact hrm.alive_sync hft
      ack_owed_read := fun hft hns hao h0 hno => by
        rw [hproto'] at h0 hno
        rw [htr']
        exact readSinceAck_append (by simp [AckSend]) (hrm.ack_owed_read hft hns hao h0 hno)
      ack_allowance_sync := fun hft hns => by rw [hproto']; exact hrm.ack_allowance_sync hft hns
      ack_timer_unacked := hrm.ack_timer_unacked
      syn_probe_unanswered := hrm.syn_probe_unanswered
      tw_una_max := hrm.tw_una_max
      tw_probe_clear := hrm.tw_probe_clear
      tw_retransmit_clear := fun _ => rfl
      settings_reads := by
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc'.agreed
          inc.start.isReopened inc'.start.isReopened (entries inc.log) [.timerExpired now.val]
          (by simp [Entry.setting])
        rw [htr', e1, e2, e3]; exact hrm.settings_reads
      crossing_offers := by rw [hproto']; exact hrm.crossing_offers
      syn_sent_edge := hrm.syn_sent_edge
      syn_ack_ts_stamps := by rw [hproto']; exact hrm.syn_ack_ts_stamps
      syn_recv_crossing_offer := by rw [hproto']; exact hrm.syn_recv_crossing_offer
      probe_at_sync := by rw [hproto']; exact hrm.probe_at_sync
      retrans_sync := fun _ hlt => by
        change row.send.una.val < row.send.max.val at hlt
        rw [huna_eq] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      rto_sync := fun hft => by
        have hrto_eq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
            rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
          unfold rtoAfter
          rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [inc', extendLast]
          set rt := List.foldl (rtoStep tcpEndpointConfig.rto inc.agreed)
            { estimate := none, rto := tcpEndpointConfig.rto.initial, backoffs := 0, shortSyn := false }
            (prefixes (entries inc.log))
          unfold rtoStep; dsimp only
          have hp_eq : proj (entries inc.log ++ [.timerExpired now.val]) = inc.proto :=
            proj_snoc_timerExpired (entries inc.log) now.val
          rw [noRetryPosition]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hp_eq]
          have hest_f : (rt.shortSyn && established inc.agreed inc.proto && !established inc.agreed (proj (entries inc.log))) = false := by
            change (rt.shortSyn && established inc.agreed inc.proto && !established inc.agreed inc.proto) = false
            cases established inc.agreed inc.proto <;> simp
          simp [hest_f]
        rw [hrto_eq]; exact hrm.rto_sync hft
      retrans_timer_ge_lastSend := fun _ hne => absurd rfl hne
      last_send_rto := fun hft _ y _ _ hout _ => by
        rw [hproto'] at hout
        change outstanding (sndState inc.agreed inc.proto) y = true at hout
        have h := heo_none hft
        unfold outstanding at hout
        rw [Bool.and_eq_true] at hout
        by_cases hne : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
        · have h2 := hout.2
          rw [hne, UInt32.sub_self] at h2
          simp [TcpLayerAcceptable.inRange32_eq] at h2
        · simp [earliestOutstanding, hout.1, hne] at h
      karn_sync := fun hft => by
        obtain ⟨k1, _⟩ := hrm.karn_sync hft
        refine ⟨fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna_eq] at a1; omega,
          fun _ _ i s n _ hget _ _ _ _ _ _ => ?_,
          fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna_eq] at a1; omega⟩
        have hilt : i < (entries inc.log).length := by
          by_contra hge
          rw [htr', List.getElem?_append_right (Nat.not_lt.mp hge)] at hget
          have hm := List.mem_of_getElem? hget; rw [List.mem_singleton] at hm; cases hm
        exact Or.inr ⟨(entries inc.log).length, .timerExpired now.val, hilt,
          by rw [htr']; simp, by rw [htr']; simp, trivial⟩
      sent_before := fun hft => by rw [hproto']; exact hrm.sent_before hft
      written_eq := fun hft => by rw [hwr', hsn']; exact hrm.written_eq hft
      send_buf_bytes := fun hft => by rw [hsendS']; exact hrm.send_buf_bytes hft
      recv_buf_bytes := fun hft hns => by rw [hproto', hrecvS']; exact hrm.recv_buf_bytes hft hns
      recv_early_bytes := fun hft hns => by rw [hproto']; exact hrm.recv_early_bytes hft hns }

#print axioms r2_r1_prefix_rfc
#print axioms idle_due_true_far_rfc
#print axioms una_eq_nxt_cong_clean
#print axioms rmi_ecn_hold_clear_expired

end TcpLayerTopTimersTickBridges
