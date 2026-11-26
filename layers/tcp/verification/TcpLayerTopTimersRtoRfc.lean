import TcpLayerTopTimersTickRfc

/-! # Phase 4 RTO R2-close & backoff-burst RFC proofs (`TcpLayerTopTimersRtoRfc`)

Pure-RFC + `RowMatchesInc` bridge for `output.Conn.retransmit_timeout`:
* `sndState_wnd_isSome_of_synAcked`: pure-RFC proof that `synAcked = true → wnd.isSome = true`.
* `thresholds_of_row`: matches `thresholds tcpEndpointConfig` to `row.retrans.{r1_ms, r2_syn_ms, r2_ms}`.
* `reached_of_row`: matches `Endpoint.reached` (`.elapsed ms`, `0 < ms`) to
  `since < FAR ∧ ms ≤ now - since` for all `now : U64`.
* `r2_timeout_close_rfc`: proves `CloseOk ... .timeout` and `TimerCloseCond ... .r2Timeout`
  on Branch 3 (R2 close).
* `rto_backoff_burst_rfc`: composes `TcpLayerTopTimersAuxRfc` over the 1–5 step RTO backoff
  burst (`[.timerExpired] ++ opt[.congestion] ++ opt[.cwndReduced] ++ opt[.negativeAdvice] ++ opt[.reportR1]`)
  to preserve `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `ValidTraceUntimed`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux validTraceUntimed_snoc_cwndReduced)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc

/-! ## 1. Pure-RFC helper: `synAcked = true → wnd.isSome = true` -/

private theorem sndStep_synAcked_imp_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.synAcked = true → st.wnd.isSome = true) :
    (sndStep a st pe).synAcked = true → (sndStep a st pe).wnd.isSome = true := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      intro hsa
      by_cases hold : st.synAcked = true
      · split_ifs
        · rfl
        · exact h hold
      · have hold_f : st.synAcked = false := Bool.eq_false_iff.mpr hold
        simp only [hold_f, Bool.false_or, Bool.and_eq_true] at hsa
        have hlt : lt32 st.una r.seg.header.ack = true := hsa.2.1
        have hle2 : le32 r.seg.header.ack st.nxt = true := hsa.2.2
        have hle1 : le32 st.una r.seg.header.ack = true := by
          unfold le32; simp [hlt]
        simp [hle1, hle2, hold_f, hlt]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

theorem sndState_wnd_isSome_of_synAcked (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = true) :
    (sndState a p).wnd.isSome = true := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (st.synAcked = true → st.wnd.isSome = true) →
      (xs.foldl (sndStep a) st).synAcked = true → (xs.foldl (sndStep a) st).wnd.isSome = true := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_synAcked_imp_wnd a st pe hst)
  unfold sndState at h ⊢
  exact hfold (withPrefix p) SndState.init (fun h0 => by cases h0) h

/-- Before our SYN is acknowledged, SND.UNA is our ISS (or nothing is sent
yet and no window is known), and the adopted width is the literal SND.WND:
`sndStep` adopts every window before its first SND.UNA advance. -/
def PreSyn (st : SndState) : Prop :=
  st.synAcked = false →
    (st.iss = none ∧ st.wnd = none) ∨
      (st.iss = some st.una ∧ ∀ w, st.wnd = some w → st.effWnd = w.2.2)

theorem sndStep_preSyn (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : PreSyn st) : PreSyn (sndStep a st pe) := by
  obtain ⟨pre, e⟩ := pe
  intro hs
  cases e with
  | sent t =>
    unfold sndStep at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
    · simp only [hc, ↓reduceIte] at hs ⊢; exact h hs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      cases hi : st.iss with
      | none =>
        simp only [hi] at hs ⊢
        by_cases hsy : t.seg.isSyn = true
        · simp only [hsy, ↓reduceIte] at hs ⊢
          rcases h hs with ⟨-, hw⟩ | ⟨hi', -⟩
          · right; exact ⟨by simp, fun w hw' => by rw [hw] at hw'; cases hw'⟩
          · rw [hi] at hi'; cases hi'
        · simp only [hsy, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          rcases h hs with ⟨-, hw⟩ | ⟨hi', -⟩
          · left; exact ⟨hi, hw⟩
          · rw [hi] at hi'; cases hi'
      | some i =>
        simp only [hi] at hs ⊢
        rcases h hs with ⟨hi', -⟩ | ⟨hi', hw⟩
        · rw [hi] at hi'; cases hi'
        · right; exact ⟨hi ▸ hi', hw⟩
  | received r =>
    unfold sndStep at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · simp only [hc, ↓reduceIte] at hs ⊢
      simp only [Bool.or_eq_false_iff] at hs
      obtain ⟨hs0, hadv⟩ := hs
      rcases h hs0 with ⟨hi, -⟩ | ⟨hi, hw⟩
      · simp [hi] at hc
      · have hadvf : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
          rw [hi] at hadv
          simpa using hadv
        right
        simp only [hadvf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hi, fun w hw' => ?_⟩
        split at hw' <;>
          (split <;> rename_i hcond <;> simp only [hcond, ↓reduceIte] at hw' <;>
            first | (cases hw'; rfl) | exact hw w hw')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      by_cases hc2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true
      · simp only [hc2, ↓reduceIte] at hs ⊢
        rcases h hs with ⟨hi, -⟩ | ⟨hi, -⟩
        · simp [hi] at hc2
        · right; exact ⟨hi, fun w hw' => by cases hw'; rfl⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        exact h hs
  | _ => exact h hs

theorem preSyn_sndState (a : Agreed) (p : List Event) : PreSyn (sndState a p) := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      PreSyn st → PreSyn (xs.foldl (sndStep a) st) := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih _ (sndStep_preSyn a st pe hst)
  unfold sndState
  exact hfold _ _ (fun _ => Or.inl ⟨rfl, rfl⟩)

/-- Before our SYN is acknowledged the adopted width is the literal SND.WND,
so the effective zero test is the literal one. -/
theorem adoptedZero_of_not_synAcked (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = false) :
    adoptedZero a p = (match peerAckWindow a p with | some (_, 0) => true | _ => false) := by
  unfold adoptedZero effectiveWindow peerAckWindow
  dsimp only
  rcases preSyn_sndState a p h with ⟨-, hw⟩ | ⟨-, hw⟩
  · rw [hw]; rfl
  · cases hwv : (sndState a p).wnd with
    | none => rfl
    | some w =>
      rw [hw w hwv]
      simp only [Option.map_some, Option.any_some]
      cases w.2.2 <;> rfl

/-! ## 2. `thresholds_of_row` and `reached_of_row` -/

theorem thresholds_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr1 : row.retrans.r1_ms = 3000#u64)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (_hr2_gt : row.retrans.r2_ms = seq.FAR ∨ 3000 < row.retrans.r2_ms.val)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss) :
    let y := UInt32.ofNat row.send.una.val
    let r2 : U64 := if decide (row.send.una = row.send.iss) then row.retrans.r2_syn_ms else row.retrans.r2_ms
    thresholds tcpEndpointConfig inc.agreed (entries inc.log) y =
      (.elapsed row.retrans.r1_ms.val,
        if r2 = seq.FAR then none else some (.elapsed r2.val)) := by
  dsimp only
  have hss := hrm.snd_sync hft (by omega)
  have hproto : proj (entries inc.log) = inc.proto := rfl
  unfold thresholds
  dsimp only
  rw [hproto, hss.1]
  by_cases hsyn : row.send.una = row.send.iss
  · have hsa_f : (sndState inc.agreed inc.proto).synAcked = false := hsyn_acked.mpr hsyn
    have hr2_ne : (180000#u64) ≠ seq.FAR := by
      intro h
      have hv := congrArg UScalar.val h
      rw [seq_FAR_nat] at hv
      have h180 : (180000#u64).val = 180000 := rfl
      omega
    simp only [hsyn, decide_true, beq_self_eq_true, hsa_f, Bool.not_false, Bool.and_true, ↓reduceIte,
      hr1, hr2s, hr2_ne, tcpEndpointConfig, r2AboveR1]
    rfl
  · have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      cases hs : (sndState inc.agreed inc.proto).synAcked with
      | true => rfl
      | false => exact absurd (hsyn_acked.mp hs) hsyn
    simp only [hsyn, decide_false, hsa_t, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, tcpEndpointConfig, hr1]
    have hset := hrm.settings_sync.2.2.1
    dsimp only [tcpEndpointConfig] at hset
    rw [hset]; rfl

theorem reached_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64) (ms : Nat) (hms_pos : 0 < ms)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (huna_since_le : row.retrans.una_since.val ≤ now.val)
    (hprobe_since_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (hsyn_zwp_agree : row.send.una = row.send.iss →
      peerAckWindow inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val, 0) →
      (probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
        some row.retrans.una_since.val) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
    reached inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) now.val (.elapsed ms) =
      decide (since.val < seq.FAR.val ∧ ms ≤ now.val - since.val) := by
  dsimp only
  have hss := hrm.snd_sync hft (by omega)
  have hrs := hrm.retrans_sync hft hmax
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have hnow_le : now.val ≤ seq.FAR.val := by
    have hb := now.hBounds
    rw [seq_FAR_nat]
    dsimp only [UScalar.max, UScalarTy.numBits] at hb
    omega
  have haux : ∀ s : U64, s.val ≤ now.val →
      decide (s.val + ms ≤ now.val) = decide (s.val < seq.FAR.val ∧ ms ≤ now.val - s.val) := by
    intro s hsle
    apply decide_eq_decide.mpr
    constructor
    · intro h; exact ⟨by omega, by omega⟩
    · rintro ⟨_, h2⟩; omega
  unfold reached
  dsimp only
  rw [hproto]
  by_cases hsyn : row.send.una = row.send.iss
  · simp only [hsyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [adoptedZero_of_not_synAcked _ _ (hsyn_acked.mpr hsyn)]
    cases hpaw : peerAckWindow inc.agreed inc.proto with
    | none =>
      rw [← hsyn, hrs.1]
      simp only [Option.any_some]
      exact haux row.retrans.una_since huna_since_le
    | some pw =>
      cases pw with
      | mk fst snd =>
        cases hw0 : snd with
        | zero =>
          have hpaw0 : peerAckWindow inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val, 0) := by
            rw [hw0] at hpaw
            rw [hpaw]
            unfold peerAckWindow at hpaw
            cases hw : (sndState inc.agreed inc.proto).wnd with
            | none => rw [hw] at hpaw; cases hpaw
            | some w =>
              rw [hw] at hpaw; simp only [Option.map_some, Option.some.injEq] at hpaw
              have hfst : fst = UInt32.ofNat row.send.una.val :=
                (congrArg Prod.fst hpaw).symm.trans hss.2.1
              rw [hfst]
          rw [← hsyn, hsyn_zwp_agree hsyn hpaw0]
          simp only [Option.any_some]
          exact haux row.retrans.una_since huna_since_le
        | succ k =>
          rw [← hsyn, hrs.1]
          simp only [Option.any_some]
          exact haux row.retrans.una_since huna_since_le
  · have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      cases hs : (sndState inc.agreed inc.proto).synAcked with
      | true => rfl
      | false => exact absurd (hsyn_acked.mp hs) hsyn
    have hwnd_some := sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa_t
    cases hw : (sndState inc.agreed inc.proto).wnd with
    | none => rw [hw] at hwnd_some; cases hwnd_some
    | some w =>
      obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2 hnot_tw w.1 w.2.1 w.2.2 hw
      have hadz : adoptedZero inc.agreed inc.proto = (row.send.window.val == 0) := by
        unfold adoptedZero effectiveWindow
        dsimp only
        rw [hw]
        simp only [Option.map_some, Option.any_some]
        rw [hw_eq]
      rw [hadz]
      by_cases hwz : row.send.window = 0#u64
      · have hwzv : row.send.window.val = 0 := by rw [hwz]; rfl
        simp only [hsyn, decide_false, Bool.not_false, hwz, beq_self_eq_true, Bool.and_true,
          ↓reduceIte, hwzv]
        rw [hrs.2.2.1 hwz]
        by_cases hpf : row.retrans.probe_since = seq.FAR
        · simp [hpf]
        · simp only [hpf, ↓reduceIte, Option.any_some]
          have hple : row.retrans.probe_since.val ≤ now.val := by
            rcases hprobe_since_le with h | h
            · exact absurd h hpf
            · exact h
          exact haux row.retrans.probe_since hple
      · have hwzn : row.send.window.val ≠ 0 := fun h => hwz (UScalar.eq_of_val_eq h)
        have hbz : (row.send.window == 0#u64) = false := by simp [hwz]
        simp only [hsyn, decide_false, Bool.not_false, hbz, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        have hb0 : (row.send.window.val == 0) = false := by simp [hwzn]
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, hrs.1, Option.any_some]
        exact haux row.retrans.una_since huna_since_le

/-! ## 3. Branch 3 (R2 close) RFC justification -/

theorem r2_timeout_close_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (huna_since_le : row.retrans.una_since.val ≤ now.val)
    (hprobe_since_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hr1 : row.retrans.r1_ms = 3000#u64)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hr2_gt : row.retrans.r2_ms = seq.FAR ∨ 3000 < row.retrans.r2_ms.val)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)
    (hsyn_zwp_agree : row.send.una = row.send.iss →
      peerAckWindow inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val, 0) →
      (probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
        some row.retrans.una_since.val)
    (hsyn_tx_ge : row.send.una = row.send.iss →
      ∀ f, (transmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 = some f →
        f ≤ row.retrans.una_since.val)
    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (match e' with | .timerExpired _ => False | _ => True)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (hr2_hit :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
      since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout := by
  dsimp only at hr2_hit
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.state with
    | TimeWait => exact absurd hs hnot_tw
    | Listen | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      rw [hs] at hst; exact hst
  refine ⟨htw_f, hut_false, ?_, fun i x m hi ha hece hecn hred c hc hcwnd hno_te =>
    hece_ok i x m hi ha hece hecn hred c hc hcwnd (fun j h1 h2 e' hj => by
      have h := hno_te j h1 h2 e' hj; cases e' <;> exact h)⟩
  set syn : Bool := decide (row.send.una = row.send.iss)
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
  have hr2_ne : r2 ≠ seq.FAR := fun h => by rw [h] at hr2_hit; omega
  have hr2_pos : 0 < r2.val := by
    dsimp only [r2, syn]
    by_cases hs : row.send.una = row.send.iss
    · simp only [hs, decide_true, ↓reduceIte, hr2s]; decide
    · have hr2m_ne : row.retrans.r2_ms ≠ seq.FAR := by simpa [r2, syn, hs] using hr2_ne
      simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hr2_gt with h | h
      · exact absurd h hr2m_ne
      · omega
  have hpa_f : probesAnswered inc.agreed inc.proto = false := by
    by_cases hs : row.send.una = row.send.iss
    · exact hsyn_no_pa hs
    · cases hpa : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true =>
        obtain ⟨hw, hp⟩ := (hrm.alive_sync hft).2.2.mpr hpa
        exact absurd ⟨hs, hw, hp⟩ hr2_hit.2.2.2
  have heo := earliestOutstanding_of_row hrm hft hiss (by omega) hdiff
  rw [ite_eq_left hmax] at heo
  have hth := thresholds_of_row hrm hft hiss hmax hr1 hr2s hr2_gt hsyn_acked
  have hreach := reached_of_row now r2.val hr2_pos hrm hft hnot_tw hiss hmax huna_since_le
    hprobe_since_le hsyn_acked hsyn_zwp_agree
  refine ⟨UInt32.ofNat row.send.una.val, .elapsed r2.val, hpa_f, heo, ?_, ?_, ?_⟩
  · rw [hth]
    change (Threshold.elapsed row.retrans.r1_ms.val,
      if r2 = seq.FAR then none else some (Threshold.elapsed r2.val)).2 = some (Threshold.elapsed r2.val)
    dsimp only
    rw [ite_eq_right hr2_ne]
  · rw [hreach]; exact decide_eq_true ⟨hr2_hit.1, hr2_hit.2.2.1⟩
  · intro haw f hf
    unfold awaitingSynAck at haw
    have hnsyn : (sndState inc.agreed inc.proto).synAcked = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at haw; exact haw.2
    have hsyn_eq : row.send.una = row.send.iss := hsyn_acked.mp hnsyn
    have hf_le := hsyn_tx_ge hsyn_eq f hf
    have hr2_val : r2.val = 180000 := by
      simp [r2, syn, hsyn_eq, hr2s]
    have hsince_eq : (if (!syn && (row.send.window == 0#u64)) = true
        then row.retrans.probe_since else row.retrans.una_since) = row.retrans.una_since := by
      simp [syn, hsyn_eq]
    have hge := hr2_hit.2.2.1
    rw [hsince_eq, hr2_val] at hge
    omega

/-! ## 4. Branch 4 (non-closing RTO backoff) 1–5 step `AuxRfc` burst -/

/-- Exact entry list appended by a non-closing RTO backoff (`retransmit_timeout` Branch 4):
1. `.timerExpired t` (always)
2. `.congestion t c` (when `emitCong = some c`, i.e. `!zwp ∧ established`)
3. `.wire (.cwndReduced t)` (when `emitCwndRed = true`, i.e. `!zwp ∧ established ∧ ectEver`)
4. `.negativeAdvice t` (when `emitNegAdv = true`, i.e. `r1Hit`)
5. `.report t .excessiveRetransmission` (when `emitR1Rep = true`, i.e. `r1Hit ∧ !r1_advised ∧ reports.enabled = .On`) -/
private def optCongEntry {M : Type} (t : Nat) : Option CongestionVars → List (Entry M)
  | some c => [.congestion t c]
  | none => []

def rtoBackoffEntries {M : Type} (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) : List (Entry M) :=
  [.timerExpired t] ++
  optCongEntry t emitCong ++
  (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
  (if emitNegAdv then [.negativeAdvice t] else []) ++
  (if emitR1Rep then [.report t .excessiveRetransmission] else [])

theorem proj_rtoBackoffEntries {M : Type} (tr : List (Entry M)) (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) :
    proj (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) =
      if emitCwndRed then proj tr ++ [.cwndReduced t] else proj tr := by
  unfold rtoBackoffEntries
  cases emitCong <;> cases emitCwndRed <;> cases emitNegAdv <;> cases emitR1Rep <;>
    simp [optCongEntry, TcpLayerTopDataRfc.proj_append, proj, Entry.event?,
      List.filterMap_cons, List.filterMap_nil]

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

/-- Master RFC preservation theorem for `retransmit_timeout` Branch 4 (non-closing RTO backoff):
composes up to 5 sequential `TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_aux`
steps, preserving `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and
`NotInRxOrLossReaction`. -/
theorem rto_backoff_burst_rfc {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hvalid_cwnd : emitCwndRed = true →
      ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.cwndReduced t]))
    (hcond_te : TimerAuxCond net cfg a tr t .timerExpired)
    (hcond_cong : ∀ c, emitCong = some c →
      TimerAuxCond net cfg a (tr ++ [.timerExpired t]) t (.congestion c))
    (hcond_r1 : emitR1Rep = true →
      ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        reached a tr y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) reopened ∧
    NotInRxOrLossReaction
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) := by
  have hvalid0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  -- Step 1: append `.timerExpired t`.
  have hproj1 : proj (tr ++ [.timerExpired t]) = proj tr := proj_snoc_timerExpired tr t
  obtain ⟨htr1, hno1, hbar1⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .timerExpired htr hno ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj1]; exact hvalid0) hcond_te
  dsimp only [TimerAuxEntry.toEntry] at htr1 hno1 hbar1
  have ht1 : ∀ y ∈ tr ++ [.timerExpired t], y.time ≤ t := by
    intro y hy; rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with h | rfl; exact ht y h; exact le_refl _
  -- Step 2: optionally append `.congestion t c`.
  set tr1 := tr ++ [.timerExpired t]
  set tr2 := tr1 ++ optCongEntry t emitCong
  have hstep2 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened ∧
      NoPendingEndpointObligations cfg a tr2 reopened ∧
      NotInRxOrLossReaction tr2 ∧
      (∀ y ∈ tr2, y.time ≤ t) ∧
      proj tr2 = proj tr ∧
      tr2[tr.length]? = some (.timerExpired t) ∧
      tr.length < tr2.length ∧
      (∀ k, tr.length < k → k < tr2.length → ∀ t', tr2[k]? ≠ some (.wire (.cwndReduced t'))) := by
    rcases Option.eq_none_or_eq_some emitCong with hc | ⟨c, hc⟩
    · have htr2_eq : tr2 = tr1 := by simp only [tr2, hc, optCongEntry, List.append_nil]
      rw [htr2_eq]
      refine ⟨htr1, hno1, hbar1, ht1, hproj1,
        by simp [tr1], by simp [tr1],
        fun k h1 h2 => by simp [tr1] at h2; omega⟩
    · have htr2_eq : tr2 = tr1 ++ [.congestion t c] := by simp only [tr2, hc, optCongEntry]
      rw [htr2_eq]
      have hproj2 : proj (tr1 ++ [.congestion t c]) = proj tr := by
        rw [TcpLayerTopDataRfc.proj_append, hproj1]; simp [proj, Entry.event?]
      obtain ⟨htr2, hno2, hbar2⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr1 reopened t
          (.congestion c) htr1 hno1 ht1 (fun _ => hbar1)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj2]; exact hvalid0)
          (hcond_cong c hc)
      dsimp only [TimerAuxEntry.toEntry] at htr2 hno2 hbar2
      refine ⟨htr2, hno2, hbar2, ?_, hproj2, ?_, ?_, ?_⟩
      · intro y hy; rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl; exact ht1 y h; exact le_refl _
      · rw [List.getElem?_append_left (by simp [tr1])]
        simp [tr1]
      · simp [tr1]
      · intro k h1 h2 t' hk
        have hl1 : tr1.length = tr.length + 1 := by simp [tr1]
        have hkeq : k = tr1.length := by simp only [List.length_append, List.length_singleton] at h2; omega
        subst hkeq
        simp at hk
  obtain ⟨htr2, hno2, hbar2, ht2, hproj2, hte_get2, hte_lt2, hno_cr2⟩ := hstep2
  -- Step 3: optionally append `.wire (.cwndReduced t)`.
  set tr3 := tr2 ++ (if emitCwndRed then [.wire (.cwndReduced t)] else [])
  have hstep3 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened ∧
      NoPendingEndpointObligations cfg a tr3 reopened ∧
      NotInRxOrLossReaction tr3 ∧
      (∀ y ∈ tr3, y.time ≤ t) ∧
      proj tr3 = (if emitCwndRed then proj tr ++ [.cwndReduced t] else proj tr) := by
    by_cases hcr : emitCwndRed = true
    · have htr3_eq : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp only [tr3, hcr, ↓reduceIte]
      rw [htr3_eq]
      have hproj3 : proj (tr2 ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
        rw [TcpLayerTopDataRfc.proj_append, hproj2]; rfl
      have hcond_cr : TimerAuxCond net cfg a tr2 t .cwndReduced :=
        ⟨tr.length, hte_lt2, hno_cr2, Or.inr (Or.inl ⟨t, hte_get2⟩)⟩
      obtain ⟨htr3, hno3, hbar3⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr2 reopened t
          .cwndReduced htr2 hno2 ht2 (fun _ => hbar2)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj3]; exact hvalid_cwnd hcr) hcond_cr
      dsimp only [TimerAuxEntry.toEntry] at htr3 hno3 hbar3
      refine ⟨htr3, hno3, hbar3, ?_, by simp only [hcr, ↓reduceIte]; exact hproj3⟩
      intro y hy; rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl; exact ht2 y h; exact le_refl _
    · have hcrf : emitCwndRed = false := Bool.eq_false_iff.mpr hcr
      have htr3_eq : tr3 = tr2 := by simp only [tr3, hcrf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [htr3_eq]
      exact ⟨htr2, hno2, hbar2, ht2, by simp only [hcrf, Bool.false_eq_true, ↓reduceIte]; exact hproj2⟩
  obtain ⟨htr3, hno3, hbar3, ht3, hproj3⟩ := hstep3
  have hvalid3 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr3) := htr3.2.2.2.2.1
  -- Step 4: optionally append `.negativeAdvice t`.
  set tr4 := tr3 ++ (if emitNegAdv then [.negativeAdvice t] else [])
  have hstep4 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr4 reopened ∧
      NoPendingEndpointObligations cfg a tr4 reopened ∧
      NotInRxOrLossReaction tr4 ∧
      (∀ y ∈ tr4, y.time ≤ t) ∧
      proj tr4 = proj tr3 := by
    by_cases hna : emitNegAdv = true
    · have htr4_eq : tr4 = tr3 ++ [.negativeAdvice t] := by simp only [tr4, hna, ↓reduceIte]
      rw [htr4_eq]
      have hproj4 : proj (tr3 ++ [.negativeAdvice t]) = proj tr3 := by
        rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
      obtain ⟨htr4, hno4, hbar4⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr3 reopened t
          .negativeAdvice htr3 hno3 ht3 (fun h => by cases h)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj4]; exact hvalid3) trivial
      dsimp only [TimerAuxEntry.toEntry] at htr4 hno4 hbar4
      refine ⟨htr4, hno4, hbar4, ?_, hproj4⟩
      intro y hy; rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl; exact ht3 y h; exact le_refl _
    · have hnaf : emitNegAdv = false := Bool.eq_false_iff.mpr hna
      have htr4_eq : tr4 = tr3 := by simp only [tr4, hnaf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [htr4_eq]
      exact ⟨htr3, hno3, hbar3, ht3, rfl⟩
  obtain ⟨htr4, hno4, hbar4, ht4, hproj4⟩ := hstep4
  have hvalid4 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr4) := htr4.2.2.2.2.1
  -- Step 5: optionally append `.report t .excessiveRetransmission`.
  have hfinal_eq : tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep =
      tr4 ++ (if emitR1Rep then [.report t .excessiveRetransmission] else []) := by
    dsimp only [rtoBackoffEntries, tr4, tr3, tr2, tr1]
    simp only [List.append_assoc]
  rw [hfinal_eq]
  by_cases hr1 : emitR1Rep = true
  · simp only [hr1, ↓reduceIte]
    have hproj5 : proj (tr4 ++ [.report t .excessiveRetransmission]) = proj tr4 := by
      rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
    -- Transfer `TimerAuxCond .reportR1` from `tr` to `tr4` (all entries between `tr` and `tr4`
    -- are non-TxRx non-setting entries, so `sndState`, `probesAnswered`, `thresholds`, and `reached` are invariant!).
    have htr4_eq : tr4 = tr ++ ([.timerExpired t] ++
        optCongEntry t emitCong ++
        (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
        (if emitNegAdv then [.negativeAdvice t] else [])) := by
      dsimp only [tr4, tr3, tr2, tr1]
      simp only [List.append_assoc]
    have hmid_nonTxRx : ∀ e ∈ ([.timerExpired t] ++
        optCongEntry t emitCong ++
        (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
        (if emitNegAdv then [.negativeAdvice t] else []) : List (Entry M)),
        TcpLayerTopTimersUserTimeout.IsNonWireTxRx e ∧
        (∀ t' r, e ≠ .user t' (.setR2 r)) := by
      intro e he
      have hne_all : ∀ e' : Entry M,
          e' = .timerExpired t ∨ (∃ c, e' = .congestion t c) ∨
          e' = .wire (.cwndReduced t) ∨ e' = .negativeAdvice t →
          TcpLayerTopTimersUserTimeout.IsNonWireTxRx e' ∧ (∀ t' r, e' ≠ .user t' (.setR2 r)) := by
        rintro _ (rfl | ⟨c, rfl⟩ | rfl | rfl) <;>
          exact ⟨⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
                  (fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ _ h => by cases h)⟩
      simp only [List.mem_append] at he
      rcases he with (((h1 | h2) | h3) | h4)
      · rw [List.mem_singleton] at h1; exact hne_all e (Or.inl h1)
      · cases emitCong with
        | none => simp [optCongEntry] at h2
        | some c => simp [optCongEntry] at h2; exact hne_all e (Or.inr (Or.inl ⟨c, h2⟩))
      · cases emitCwndRed with
        | false => simp at h3
        | true => simp at h3; exact hne_all e (Or.inr (Or.inr (Or.inl h3)))
      · cases emitNegAdv with
        | false => simp at h4
        | true => simp at h4; exact hne_all e (Or.inr (Or.inr (Or.inr h4)))
    obtain ⟨y, hout, hreach, hpa⟩ := hcond_r1 hr1
    have hinv_step : ∀ (xs : List (Entry M)) (e : Entry M),
        TcpLayerTopTimersUserTimeout.IsNonWireTxRx e →
        (∀ t' r, e ≠ .user t' (.setR2 r)) →
        outstanding (sndState a (proj xs)) y = true →
        outstanding (sndState a (proj (xs ++ [e]))) y = true ∧
        probesAnswered a (proj (xs ++ [e])) = probesAnswered a (proj xs) ∧
        thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y ∧
        reached a (xs ++ [e]) y t (thresholds cfg a xs y).1 =
          reached a xs y t (thresholds cfg a xs y).1 := by
      intro xs e hnt hnr2 hout_x
      have hsnd := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a xs e hnt
      have hpa_s := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_probesAnswered a xs e hnt
      have hout' : outstanding (sndState a (proj (xs ++ [e]))) y = true := by rwa [hsnd]
      have hr2_s : r2Now cfg (xs ++ [e]) = r2Now cfg xs := by
        unfold r2Now lastCall
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
        cases e with
        | user t' c =>
          cases c with
          | setR2 r => exact absurd rfl (hnr2 t' r)
          | _ => rfl
        | _ => rfl
      have hth_s : thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y := by
        unfold thresholds; rw [hsnd, hr2_s]
      have hpaw_s : adoptedZero a (proj (xs ++ [e])) = adoptedZero a (proj xs) := by
        unfold adoptedZero effectiveWindow; rw [hsnd]
      have hst_s := TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a xs e y hnt hout_x
      have hpt_s : probeTransmissions a (xs ++ [e]) y = probeTransmissions a xs y := by
        unfold probeTransmissions
        rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only; rw [hsnd, hout_x]
        cases e with
        | sent x m => exact absurd rfl (hnt.1 x m)
        | received r m => exact absurd rfl (hnt.2.1 r m)
        | _ => simp
      have htx_s : transmissions a (xs ++ [e]) y = transmissions a xs y := by
        unfold transmissions
        rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only; rw [hsnd, hout_x]
        cases e with
        | sent x m => exact absurd rfl (hnt.1 x m)
        | received r m => exact absurd rfl (hnt.2.1 r m)
        | _ => simp
      have hreach_s : reached a (xs ++ [e]) y t (thresholds cfg a xs y).1 =
          reached a xs y t (thresholds cfg a xs y).1 := by
        unfold reached
        cases (thresholds cfg a xs y).1 with
        | count n => unfold effectiveTransmissions; rw [hpaw_s, hpt_s, htx_s]
        | elapsed ms => rw [hpaw_s, hpt_s, hst_s]
      exact ⟨hout', hpa_s, hth_s, hreach_s⟩
    have hinv_list : ∀ (ys : List (Entry M)) (xs : List (Entry M)),
        (∀ e ∈ ys, TcpLayerTopTimersUserTimeout.IsNonWireTxRx e ∧ ∀ t' r, e ≠ .user t' (.setR2 r)) →
        outstanding (sndState a (proj xs)) y = true →
        reached a xs y t (thresholds cfg a xs y).1 = true →
        probesAnswered a (proj xs) = false →
        outstanding (sndState a (proj (xs ++ ys))) y = true ∧
        reached a (xs ++ ys) y t (thresholds cfg a (xs ++ ys) y).1 = true ∧
        probesAnswered a (proj (xs ++ ys)) = false := by
      intro ys; induction ys with
      | nil => intro xs _ h1 h2 h3; simpa using And.intro h1 (And.intro h2 h3)
      | cons e rest ih =>
        intro xs hall h1 h2 h3
        obtain ⟨hnt, hnr2⟩ := hall e List.mem_cons_self
        obtain ⟨h1', hpa', hth', hr'⟩ := hinv_step xs e hnt hnr2 h1
        have h2' : reached a (xs ++ [e]) y t (thresholds cfg a (xs ++ [e]) y).1 = true := by
          rw [hth', hr', h2]
        have h3' : probesAnswered a (proj (xs ++ [e])) = false := by rw [hpa', h3]
        have hres := ih (xs ++ [e]) (fun e' he' => hall e' (List.mem_cons_of_mem e he')) h1' h2' h3'
        simpa [List.append_assoc] using hres
    obtain ⟨hout4, hreach4, hpa4⟩ := hinv_list _ tr hmid_nonTxRx hout hreach hpa
    rw [← htr4_eq] at hout4 hreach4 hpa4
    exact endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr4 reopened t
      .reportR1 htr4 hno4 ht4 (fun _ => hbar4)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj5]; exact hvalid4)
      ⟨y, hout4, hreach4, hpa4⟩
  · have hr1f : emitR1Rep = false := Bool.eq_false_iff.mpr hr1
    simp only [hr1f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨htr4, hno4, hbar4⟩

#print axioms sndState_wnd_isSome_of_synAcked
#print axioms thresholds_of_row
#print axioms reached_of_row
#print axioms r2_timeout_close_rfc
#print axioms rto_backoff_burst_rfc

end TcpLayerTopTimersRtoRfc
