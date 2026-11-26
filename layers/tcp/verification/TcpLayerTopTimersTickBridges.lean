import TcpLayerTopTimersTickShared
import TcpLayerTopHandshakeTickTrace

/-!
# Phase 4 (`TcpLayerTopTimersTickBridges`): Pure-RFC bridges for `TickRtoRel` & `TickRel`

1. `r2_r1_prefix_rfc`: prepends `[.negativeAdvice t, .report t .excessiveRetransmission]`
   before `timerCloseEntries t kind` (`r2Timeout` or `r2ToListen`).
2. `idle_due_true_far_rfc`: RFC justification for `idleUtAtFar row now` (`now = seq.FAR`).
3. `rmi_ecn_hold_clear_expired`: preserves `RowMatchesInc` when `timers.retransmit` expires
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

private theorem r2_step_inv {M : Type} (cfg : EndpointConfig) (a : Agreed) (t : Nat)
    (xs : List (Entry M)) (e : Entry M)
    (hnt : TcpLayerTopTimersUserTimeout.IsNonWireTxRx e)
    (hnr2 : ∀ t' r, e ≠ .user t' (.setR2 r))
    (hnut : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms)) :
    (∀ y, outstanding (sndState a (proj xs)) y = true →
      thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y ∧
      transmissions a (xs ++ [e]) y = transmissions a xs y ∧
      ∀ th, reached a (xs ++ [e]) y t th = reached a xs y t th) ∧
    userTimeoutExpiredAt a (xs ++ [e]) t = userTimeoutExpiredAt a xs t := by
  have hsnd := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a xs e hnt
  have hr2_eq : r2Now cfg (xs ++ [e]) = r2Now cfg xs := by
    unfold r2Now lastCall
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
    cases e with
    | user t' uc => cases uc with | setR2 r => exact absurd rfl (hnr2 t' r) | _ => rfl
    | _ => rfl
  refine ⟨fun y hout => ?_,
    TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_snoc_nonTxRx a xs e t hnt hnut⟩
  have hth : thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y := by
    unfold thresholds; rw [hsnd, hr2_eq]
  have hpaw : adoptedZero a (proj (xs ++ [e])) = adoptedZero a (proj xs) := by
    unfold adoptedZero effectiveWindow; rw [hsnd]
  have hst := TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a xs e y hnt hout
  have hpt : probeTransmissions a (xs ++ [e]) y = probeTransmissions a xs y := by
    unfold probeTransmissions
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hsnd, hout]
    cases e with
    | sent x m => exact absurd rfl (hnt.1 x m)
    | received r m => exact absurd rfl (hnt.2.1 r m)
    | _ => simp
  have htx : transmissions a (xs ++ [e]) y = transmissions a xs y := by
    unfold transmissions
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hsnd, hout]
    cases e with
    | sent x m => exact absurd rfl (hnt.1 x m)
    | received r m => exact absurd rfl (hnt.2.1 r m)
    | _ => simp
  refine ⟨hth, htx, fun th => ?_⟩
  unfold reached
  cases th with
  | count n => unfold effectiveTransmissions; rw [hpaw, hpt, htx]
  | elapsed ms => rw [hpaw, hpt, hst]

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
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj_na]; exact hvalid0) trivial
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
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj_r1]; exact hvalid0) hr1
  dsimp only [TimerAuxEntry.toEntry] at htr_r1 hno_r1
  refine ⟨htr_r1, hno_r1, hproj_r1, fun y hy => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | rfl
  · exact ht y h
  · exact le_refl _

private theorem r2_cond_snoc_r1 {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) :
    let tr1 := tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]
    userTimeoutExpiredAt a tr1 t = userTimeoutExpiredAt a tr t ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      TimerCloseCond cfg a tr t kind →
      TimerCloseCond cfg a tr1 t kind) := by
  have hproj_na : proj (tr ++ [.negativeAdvice t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  have htr1_eq : tr ++ [.negativeAdvice t, .report t .excessiveRetransmission] =
      tr ++ [.negativeAdvice t] ++ [.report t .excessiveRetransmission] := by simp [List.append_assoc]
  have hproj_both : proj (tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]) = proj tr := by
    rw [htr1_eq, TcpLayerTopDataRfc.proj_append, hproj_na]; simp [proj, Entry.event?]
  have hnt_na : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (.negativeAdvice t : Entry M) :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hnt_r1 : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (.report t .excessiveRetransmission : Entry M) :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨hinv_na, hut_na⟩ := r2_step_inv cfg a t tr (.negativeAdvice t) hnt_na
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨hinv_r1, hut_r1⟩ := r2_step_inv cfg a t (tr ++ [.negativeAdvice t]) (.report t .excessiveRetransmission)
    hnt_r1 (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hut_both : userTimeoutExpiredAt a (tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]) t =
      userTimeoutExpiredAt a tr t := by rw [htr1_eq, hut_r1, hut_na]
  have hr2_trans : TimerCloseCond cfg a tr t .r2Timeout →
      TimerCloseCond cfg a (tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]) t .r2Timeout := by
    intro ⟨hut, ⟨y, r2, hpa, heo, hth2, hr2, hsyn⟩, hece⟩
    have hout : outstanding (sndState a (proj tr)) y = true :=
      TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding heo
    obtain ⟨hth_na, htx_na, hre_na⟩ := hinv_na y hout
    obtain ⟨hth_r1, htx_r1, hre_r1⟩ := hinv_r1 y (by rwa [hproj_na])
    refine ⟨by rw [hut_both, hut], ⟨y, r2, by rw [hproj_both]; exact hpa,
      by rw [hproj_both]; exact heo,
      by rw [htr1_eq, hth_r1, hth_na, hth2], by rw [htr1_eq, hre_r1, hre_na, hr2],
      fun haw f hf => hsyn (by rw [hproj_both] at haw; exact haw) f (by rw [htr1_eq, htx_r1, htx_na] at hf; exact hf)⟩, ?_⟩
    intro i x m hi ha hece_f hecn hred c hc hcwnd hno_te
    have hilt : i < tr.length := by
      by_contra hge
      rw [List.getElem?_append_right (Nat.not_lt.mp hge)] at hi
      have hm := List.mem_of_getElem? hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h <;> cases h
    rw [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (by omega)] at hecn hred hc
    have hre_eq : rtoAtReaction cfg.rto a (tr ++ [.negativeAdvice t, .report t .excessiveRetransmission]) i =
        rtoAtReaction cfg.rto a tr i :=
      TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction cfg.rto a tr
        (.negativeAdvice t) [.report t .excessiveRetransmission] rfl hilt
    rw [hre_eq]
    exact hece i x m hi ha hece_f hecn hred c hc hcwnd (fun j h1 h2 e' hj =>
      hno_te j h1 (by simp; omega) e' (by rw [List.getElem?_append_left h2]; exact hj))
  refine ⟨hut_both, fun kind hk hcond => ?_⟩
  rcases hk with rfl | rfl
  · exact hr2_trans hcond
  · exact ⟨hr2_trans hcond.1, by rw [hproj_both]; exact hcond.2.1,
      by rw [hproj_both]; exact hcond.2.2⟩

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
  obtain ⟨hinv, _⟩ := r2_step_inv cfg a t tr (.negativeAdvice t) hnt
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨y, hout, hreach, hpa⟩ := hr1
  obtain ⟨hth, _, hr⟩ := hinv y hout
  exact ⟨y, by rwa [hproj], by rw [hth, hr, hreach], by rwa [hproj]⟩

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
      probesAnswered a (proj tr) = false) :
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
  have cond := r2_cond_snoc_r1 cfg a tr t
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
    (hidle_iff : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hout_le : row.outstanding_since.val ≤ now.val)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .idleUserTimeout := by
  obtain ⟨_, hms_lt, hft, hnot_tw, hnz, hmax, hle_sub⟩ := hfar
  have hms_ne : row.user_timeout_ms ≠ seq.FAR := fun h => by rw [h] at hms_lt; omega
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
        obtain ⟨hw, hp⟩ := (hrm.alive_sync hft).2.2.mpr hpa
        have hiss_lt : row.send.iss.val < row.send.una.val := by
          have : row.send.una.val ≠ row.send.iss.val := fun h => hsyn (UScalar.eq_of_val_eq h)
          omega
        exact absurd ⟨hw, hp, hiss_lt⟩ hnz
  have hset := hrm.settings_sync.2.2.2.2.1
  simp only [hms_ne, ↓reduceIte] at hset
  have heo := earliestOutstanding_of_row hrm hft hiss (by omega) hdiff
  simp only [hmax, ↓reduceIte] at heo
  have hst := (hrm.retrans_sync hft hmax).1
  have hos := (hrm.retrans_sync hft hmax).2.1 hidle_on
  rw [← hos] at hst
  exact ⟨htw_f, TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
    row.user_timeout_ms.val row.outstanding_since.val (UInt32.ofNat row.send.una.val)
    hpa_f hset heo hst (by omega)⟩

/-! ## 3. `rmi_ecn_hold_clear_expired` -/

theorem rmi_ecn_hold_clear_expired {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {mask : U8}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hnot_lis : row.state ≠ .Listen)
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (huna_eq : row.send.una = row.send.max)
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
        cold_mask := mask,
        timers := { row.timers with retransmit := seq.FAR },
        ecn := { row.ecn with timer_hold := false } }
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
  have hred_true : reducedThisWindow inc'.agreed (entries inc'.log) = true := by
    unfold reducedThisWindow
    have hlast : lastReductionOffset inc'.agreed (entries inc'.log) =
        some (sentNew inc'.agreed (entries inc.log)) := by
      unfold lastReductionOffset
      rw [htr', prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hlast, hsn']; simp
    exact Or.inr (Nat.le_refl _)
  have heo_none : ∀ hft : HasFourTuple row.state, earliestOutstanding inc.agreed inc.proto = none := by
    intro hft
    have h := earliestOutstanding_of_row hrm hft (hiss hft) (by rw [huna_eq]) (by rw [huna_eq]; omega)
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
        dsimp only at hsr hp hftw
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
      rx_urgent_floor := fun hft hns hfin => by rw [hproto', hrecvS']; exact hrm.rx_urgent_floor hft hns hfin
      agreed_sync := fun hft hns => by rw [hproto']; exact hrm.agreed_sync hft hns
      our_syns_ws := by rw [hproto']; exact hrm.our_syns_ws
      ts_sync := fun hft hst => by rw [hproto']; exact hrm.ts_sync hft hst
      settings_sync := by
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hrm.settings_sync
        refine ⟨by simpa [nagleOn, hlc_call] using s1,
          by simpa [cubicOn, hlc_call] using s2,
          by simpa [r2Now, hlc_call] using s3, s4,
          by simpa [userTimeoutNow, hlc_call] using s5,
          by simpa [keepAliveNow, hlc_call] using s6,
          fun hne => by simpa [keepAliveNow, hlc_call] using s7 hne,
          by simpa [reportsOn, hlc_call] using s8,
          by simpa [diffservNow, hlc_call] using s9,
          by simpa [ttlNow, hlc_call] using s10,
          by simpa [openedPassively, hlc_call] using s11⟩
      cong_sync := fun hft hest => by
        rw [hproto'] at hest
        obtain ⟨hdup0, hir0, hle0⟩ := hcong_clean hft hest
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hrm.cong_sync hft hest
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
          (by rw [hloss']; exact c12), ?_⟩
        intro hnf tr i s n hi hget hss y hy1 hy2 hocc
        dsimp only at hy1 hy2
        rw [huna_eq] at hy1; omega
      ecn_sync := fun hft => by
        obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _⟩ := hrm.ecn_sync hft
        refine ⟨by rw [hproto']; exact e1, by rw [hproto']; exact e2, by rw [hproto']; exact e3,
          by rw [hproto']; exact e4, by rw [hproto']; exact e5, by rw [hproto']; exact e6,
          (fun _ => hred_true), (fun _ h => by cases h), ?_⟩
        intro _ tr i x m hi _ _ _ _ _ _ _ hno_te
        dsimp only [tr] at hi hno_te
        have hilt : i < (entries inc.log).length := by
          by_contra hge
          rw [htr', List.getElem?_append_right (Nat.not_lt.mp hge)] at hi
          have hm := List.mem_of_getElem? hi; rw [List.mem_singleton] at hm; cases hm
        exfalso
        exact hno_te (entries inc.log).length hilt (by rw [htr']; simp) (.timerExpired now.val)
          (by rw [htr']; simp)
      owed_sync := fun hft => by rw [hproto']; exact hrm.owed_sync hft
      receive_mss_ok := hrm.receive_mss_ok
      path_room := by rw [hproto']; exact hrm.path_room
      syn_unacked_no_text := hrm.syn_unacked_no_text
      syn_ack_peer_sync := fun hft hs hu => by rw [hproto']; exact hrm.syn_ack_peer_sync hft hs hu
      ecn_setup_syn_ack := fun hft he hu => by rw [hproto']; exact hrm.ecn_setup_syn_ack hft he hu
      urgent_sync := fun hft => by rw [hurg', hproto']; exact hrm.urgent_sync hft
      alive_sync := fun hft => by rw [hproto']; exact hrm.alive_sync hft
      ack_allowance_sync := fun hft hns => by rw [hproto']; exact hrm.ack_allowance_sync hft hns
      retrans_sync := fun _ hlt => by dsimp only at hlt; rw [huna_eq] at hlt; omega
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
          have heo_none' : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = false := by
            change (earliestOutstanding inc.agreed inc.proto).isSome = false
            rw [heo_none hft]; rfl
          rw [heo_none']; simp only [Bool.false_eq_true, ↓reduceIte, hp_eq]
          have hest_f : (rt.shortSyn && established inc.agreed inc.proto && !established inc.agreed (proj (entries inc.log))) = false := by
            change (rt.shortSyn && established inc.agreed inc.proto && !established inc.agreed inc.proto) = false
            cases established inc.agreed inc.proto <;> simp
          simp [hest_f]
        rw [hrto_eq]; exact hrm.rto_sync hft
      retrans_timer_ge_lastSend := fun _ hne => absurd rfl hne
      karn_sync := fun hft => by
        obtain ⟨k1, _⟩ := hrm.karn_sync hft
        refine ⟨fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna_eq] at a1; omega,
          fun _ _ i s n _ hget _ _ _ _ _ _ => ?_⟩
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
#print axioms rmi_ecn_hold_clear_expired

end TcpLayerTopTimersTickBridges
