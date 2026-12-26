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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Rfc
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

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

theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_eq_cons, true_and]
      simpa [List.append_assoc] using ih (acc ++ [y])
  simpa [prefixes] using aux [] xs

open TcpLayerTopTimersTickCloseR2Rfc (r2_measures_snoc deferredRtoOrigin_snoc_metadata
  r2_cond_snoc_metadata r2_cond_snoc_negAdv)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

theorem r2_cond_snoc_r1 {M : Type} (cfg : EndpointConfig) (a : Agreed)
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

theorem reportR1_after_negativeAdvice {M : Type}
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
  obtain ⟨hinv, _⟩ := r2_measures_snoc cfg a t tr (.negativeAdvice t) hnt (by rw [hproj])
    (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨y, hout, hreach, hpa⟩ := hr1
  obtain ⟨hth, _, hr⟩ := hinv y hout
  exact ⟨y, Or.inl (by rwa [hproj]), by rw [hth, (hr _).1, hreach], by rwa [hproj]⟩

/-! ## 2. `idle_due_true_far_rfc` -/

/-- Data outstanding for the whole user timeout ends the connection (RFC 9293 section 3.9.1.1), a listener's half-open
one once its SYN,ACK was due again. -/
theorem user_timeout_waited_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hms_ne : row.settings.user_timeout_ms ≠ seq.FAR)
    (hft : HasFourTuple row.state) (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hnz : ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧ row.send.iss.val < row.send.una.val))
    (hnot_first : ¬ (TcpEffect.halfOpenPassive row = true ∧ row.incarnation.retrans.retransmissions = 0#u8))
    (hmax : row.send.una.val < row.send.max.val)
    (hwaited : row.outstanding_since.val + row.settings.user_timeout_ms.val ≤ now.val)
    (hidle_iff : row.idle = conn.Idle.Off ↔
      (row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR))
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (hrel_ho : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true)
    (hcnt_pos : TcpEffect.halfOpenPassive row = true →
      row.send.una.val < row.send.max.val →
      row.incarnation.retrans.retransmissions ≠ 0#u8 →
      0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .idleUserTimeout := by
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
        obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2.1 hnot_tw).mpr hpa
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
  have hho : relistens inc.agreed inc.proto = false ∨
      0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
    cases hrel : relistens inc.agreed inc.proto with
    | false => exact Or.inl rfl
    | true =>
      have hho_t := hrel_ho hrel
      have hnz_cnt : row.incarnation.retrans.retransmissions ≠ 0#u8 := fun hz => hnot_first ⟨hho_t, hz⟩
      exact Or.inr (hcnt_pos hho_t hmax hnz_cnt)
  exact ⟨htw_f, TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_true_of inc.agreed (entries inc.log) now.val
    row.settings.user_timeout_ms.val row.outstanding_since.val (UInt32.ofNat row.send.una.val)
    hpa_f hset heo hho hst hwaited⟩

theorem idle_due_true_far_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hfar : idleUtAtFar row now)
    (hidle_iff : row.idle = conn.Idle.Off ↔
      (row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR))
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hout_le : row.outstanding_since.val ≤ now.val)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (hrel_ho : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true)
    (hcnt_pos : TcpEffect.halfOpenPassive row = true →
      row.send.una.val < row.send.max.val →
      row.incarnation.retrans.retransmissions ≠ 0#u8 →
      0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .idleUserTimeout := by
  obtain ⟨_, hms_lt, hft, hnot_tw, hnz, hnot_first, hmax, hle_sub⟩ := hfar
  change row.settings.user_timeout_ms.val ≤ now.val - row.outstanding_since.val at hle_sub
  exact user_timeout_waited_rfc now hrm (fun h => by rw [h] at hms_lt; omega) hft hnot_tw hnz hnot_first hmax
    (by omega) hidle_iff hiss hdiff hsyn_no_pa hrel_ho hcnt_pos

/-! ## 3. `una_eq_nxt_cong_clean`: when `st.una = st.nxt`, `dupAcks = 0`, `inRecovery = false`, `(lossEpisode).1 = none` -/

theorem encodes_data_len_le {net : Network} {seg : Segment} {bs : Bytes}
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

theorem sndState_maxWnd_mono (a : Agreed) (p : List Event) (e : Event) :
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

theorem sndState_synAcked_una_iss (a : Agreed) :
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

theorem u32_sub_val (a b : UInt32) :
    (a - b).toNat = (4294967296 - b.toNat + a.toNat) % 4294967296 := by
  change (a.toBitVec - b.toBitVec).toNat = _
  rw [BitVec.toNat_sub]
  rfl

theorem u32_add_val (a b : UInt32) :
    (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := by
  change (a.toBitVec + b.toBitVec).toNat = _
  rw [BitVec.toNat_add]
  rfl

theorem lt32_iff (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2147483648 := by
  unfold lt32 SerialArithmetic.classify SerialArithmetic.tcpBits SerialArithmetic.Valid
    SerialArithmetic.modulus SerialArithmetic.half
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hsub := u32_sub_val b a
  have hv : 0 < 32 ∧ a.toNat < 2 ^ 32 ∧ 0 < 32 ∧ b.toNat < 2 ^ 32 := ⟨by omega, ha, by omega, hb⟩
  simp only [decide_eq_true_eq, hv.1, hv.2.1, hv.2.2.2, and_self, ↓reduceIte]
  have modulus32 : SerialArithmetic.modulus 32 = 4294967296 := rfl
  simp only [modulus32]
  split_ifs <;> simp <;> omega

theorem le32_iff (a b : UInt32) :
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

theorem u32_sub_chain (u n e : UInt32) :
    (e - u).toNat = ((n - u).toNat + (e - n).toNat) % 4294967296 := by
  have h1 := u32_sub_val e u
  have h2 := u32_sub_val n u
  have h3 := u32_sub_val e n
  have hu := u.toNat_lt; have hn := n.toNat_lt; have he := e.toNat_lt
  omega

theorem u32_add_sub_cancel (a : UInt32) (k : Nat) (hk : k < 4294967296) :
    ((a + UInt32.ofNat k) - a).toNat = k := by
  have h1 := u32_sub_val (a + UInt32.ofNat k) a
  have h2 := u32_add_val a (UInt32.ofNat k)
  have h3 : (UInt32.ofNat k).toNat = k := by simp [UInt32.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have ha := a.toNat_lt
  omega

theorem sndState_wnd_le_maxWnd (a : Agreed) :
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

theorem sndState_synAcked_imp_peerSyn {Secret : Type}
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
        have haok : ActionOk net (cfgOf secret) a xs r := by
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

/-! ## 4. `rmi_ecn_hold_clear_expired` -/

/-- The data end passes ISS at an ECN hold release with nothing outstanding: the release
(`TcpLayerTier1.releasedEcn`, src/output.rs) writes `reduced_until := data end`,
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

/-- The log observers a timer expiry keeps (`.timerExpired t`: no protocol event, no call, no
send). Not kept: congestion, CUBIC, ECN, Karn and stall observers, the stream closures and the
listen observers; the expiry step proves the fields reading them. -/
def timerExpiryKept : List TcpLayerTopFrame.Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd,
   .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .pfx, .pathRoom, .ackAllowance,
   .settingsRead, .ackSince, .probeLatch, .newest, .invalidAckAt]

theorem timerExpiry_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat)
    (noRetry : earliestRtoPosition inc.agreed (entries inc.log) = none)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired t]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ∀ o ∈ timerExpiryKept, o.Kept deviceMtu nm l inc
      (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired t)⟩)])
      [Ev.entry (.timerExpired t)] := by
  have htr : entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.timerExpired t)]).log =
      entries inc.log ++ [.timerExpired t] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [.timerExpired t]) = proj (entries inc.log) :=
    proj_snoc_timerExpired (entries inc.log) t
  have hproto : (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.timerExpired t)]).proto =
      inc.proto := by
    show proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.timerExpired t)]).log) =
      inc.proto
    rw [htr, hproj]; rfl
  have hlc_call : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ [.timerExpired t]) f = lastCall (entries inc.log) f :=
    fun f => by unfold lastCall; rw [List.reverse_append]; rfl
  have hsendS : sendStream (entries inc.log ++ [.timerExpired t]) = sendStream (entries inc.log) := by
    unfold sendStream; rw [List.filterMap_append]; simp
  intro o ho
  cases o
  case ackSince =>
    exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
      rw [show entries [Ev.entry (Entry.timerExpired t : Entry Msg)] = [.timerExpired t] from rfl,
        List.mem_singleton] at he
      subst he; simp [AckSend])
  all_goals first
    | exact False.elim ((by decide : _ ∉ timerExpiryKept) ho)
    | simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto]
  case newest => exact fun _ h => h
  case names =>
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append]
    exact fun _ member => List.mem_append_left _ member
  case awaits =>
    rw [toHostLog_append]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
      ⟨some inc.pair, none, .entry (.timerExpired t)⟩ (toHostLog l) rfl
  case live =>
    refine ⟨id, id, id, ?_, ?_⟩
    · intro h
      simpa [List.any_append, Entry.abortCall] using h
    · have hopen : (entries inc.log ++ [Entry.timerExpired t]).any Entry.openCall =
          (entries inc.log).any Entry.openCall := by
        rw [List.any_append]; simp [Entry.openCall]
      unfold connectionLive
      rw [hopen, hproj]
      exact id
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact fun _ => trivial
  case calls =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listening
      rw [hlc_call, hproj]
    · unfold listens lastCall
      rw [htr, List.reverse_append]
      rfl
    · rw [List.any_append]; simp [Entry.closeCall]
    · simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, hlc_call, and_self]
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, htr, hlc_call]
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    refine ⟨hsendS, ?_, ?_, ?_, ?_⟩
    · unfold written; rw [hsendS]
    · unfold sentNew
      rw [prefixes_snoc_local, List.map_append, List.sum_append]
      simp
    · unfold receivedStream; rw [List.filterMap_append]; simp
    · unfold urgentEndOffset
      rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case rto =>
    rw [← and_assoc]
    refine ⟨(fun kept => ⟨kept, TcpLayerRtoWhole.wholeRto_same kept (by simp [Entry.isRtt])⟩) ?_, fun y => ?_⟩
    · unfold rtoAfter
      rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set rt := List.foldl (rtoStep tcpEndpointConfig.rto inc.agreed)
        { estimate := none, rto := tcpEndpointConfig.rto.initial, backoffs := 0, shortSyn := false }
        (prefixes (entries inc.log))
      unfold rtoStep; dsimp only
      rw [noRetry]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hproj]
      have hest_f : (rt.shortSyn && established inc.agreed (proj (entries inc.log)) &&
          !established inc.agreed (proj (entries inc.log))) = false := by
        cases established inc.agreed (proj (entries inc.log)) <;> simp
      simp [hest_f]
    · conv_lhs => unfold lastSend
      rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
  case pfx => exact ⟨_, rfl⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
  case settingsRead =>
    apply settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) [.timerExpired t]
    simp [Entry.setting]
  case invalidAckAt => exact fun _ _ => trivial

#print axioms idle_due_true_far_rfc
end TcpLayerTopTimersTickBridges
