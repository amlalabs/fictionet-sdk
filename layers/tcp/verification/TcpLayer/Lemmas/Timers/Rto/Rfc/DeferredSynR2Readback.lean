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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc

variable {Message : Type}

/-- A first wired segment starts its native retry history without an expiry. -/
theorem first_wire_retry_readback {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (inactive : earliestRtoPosition a tr ≠ some (UInt32.ofNat row.send.una.val))
    (noDeferred : deferredRtoOrigin a tr = none)
    (noStall : stalledSince a tr (UInt32.ofNat row.send.una.val) = none)
    (stream : streamSend a (proj tr) x.seg = true)
    (occupies : TcpProtoSpec.occupies x.seg (UInt32.ofNat row.send.una.val) = true)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row.send.una.val))
    (clock : row.retrans.retry_since.val = x.t) (count : row.retrans.retransmissions = 0#u8) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row.send.una.val) =
        some row.retrans.retry_since.val ∧
      row.retrans.retransmissions.val = min
        (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row.send.una.val)) U8.max := by
  constructor
  · rw [ordinaryRtoStallSince, deferredRtoOrigin_snoc_sent, noDeferred]
    simp only [Option.filter_none, Option.map_none, Option.none_or, clock]
    unfold stalledSince at noStall ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [noStall]
    simp [stream, occupies]
  · rw [retransmissionTimeouts_snoc_first_deferred_send a tr _ x m oldest,
      retransmissionTimeouts_of_no_position a tr _ inactive, count]
    rfl

/-- The first wire send after deferral carries the armed clock and count. -/
theorem first_deferred_retry_readback {B E : Type} (waiting sent : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore) (origin : DeferredSend)
    (deferred : deferredRtoOrigin a tr = some origin)
    (position : origin.seq = UInt32.ofNat waiting.send.una.val)
    (sendUna : sent.send.una = waiting.send.una)
    (clockKept : sent.retrans.retry_since = waiting.retrans.retry_since)
    (countKept : sent.retrans.retransmissions = waiting.retrans.retransmissions)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat sent.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat waiting.send.una.val) =
      some waiting.retrans.retry_since.val)
    (count : waiting.retrans.retransmissions.val = min
      (retransmissionTimeouts a tr (UInt32.ofNat waiting.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val) =
        some sent.retrans.retry_since.val ∧
      sent.retrans.retransmissions.val = min
        (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val)) U8.max := by
  constructor
  · rw [sendUna, clockKept]
    unfold ordinaryRtoStallSince at clock ⊢
    rw [deferredRtoOrigin_snoc_sent]
    simpa [deferred, position] using clock
  · rw [retransmissionTimeouts_snoc_first_deferred_send a tr _ x m oldest, sendUna, countKept]
    exact count

/-- A control send that retains the native armed retry fields keeps the
retry history at the same outstanding position. -/
theorem armed_retry_readback_after_send {B E : Type} (row sent : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (sendUna : sent.send.una = row.send.una)
    (clockKept : sent.retrans.retry_since = row.retrans.retry_since)
    (countKept : sent.retrans.retransmissions = row.retrans.retransmissions)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat sent.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val) =
      some sent.retrans.retry_since.val ∧
      sent.retrans.retransmissions.val = min
        (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val)) U8.max := by
  constructor
  · rw [sendUna, clockKept]
    unfold ordinaryRtoStallSince at clock ⊢
    rw [deferredRtoOrigin_snoc_sent]
    cases deferred : (deferredRtoOrigin a tr).filter
        (fun origin => origin.seq == UInt32.ofNat row.send.una.val) with
    | none =>
      simp [deferred] at clock ⊢
      unfold stalledSince at clock ⊢
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
        List.foldl_cons, List.foldl_nil, clock]
      dsimp only
      split <;> rfl
    | some origin => simpa [deferred] using clock
  · rw [retransmissionTimeouts_snoc_first_deferred_send a tr _ x m oldest, sendUna, countKept]
    exact count

/-- Plain observations do not change the deferred origin. -/
theorem deferredOrigin_after_plain_entry {M : Type}
    (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (plain : match e with
      | .lowerDeferred .. | .wire (.closed ..) | .received .. => False
      | _ => True) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases e <;> try (first | exact False.elim plain | rfl)
  case wire event =>
    cases event <;> first | exact False.elim plain | rfl

/-- Qualifying timeout evidence advances the saturated native count once. -/
theorem due_retransmission_count (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) (count : U8)
    (holdest : earliestRtoPosition a tr = some y)
    (qualified : rtoCounts a tr y = true)
    (hcount : count.val = min (retransmissionTimeouts a tr y) U8.max) :
    (core.num.U8.saturating_add count 1#u8).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired t]) y) U8.max := by
  rw [core.num.U8.saturating_add_val_eq, hcount, retransmissionTimeouts_snoc_timeout,
    holdest]
  simp only [bne_self_eq_false, qualified, Bool.false_eq_true, ↓reduceIte]
  have hone : (1#u8).val = 1 := rfl
  rw [hone]
  simp only [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
  omega

/-- A selected timeout on the retained first handoff counts even with no
physical flight. The open window selects the ordinary clock on both sides. -/
theorem deferred_retry_count_after_expiry {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (window : row.send.window ≠ 0#u64) (openWindow : zeroWindowRegime a (proj tr) = false)
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    (rtoExpiryCount row).val = min (retransmissionTimeouts a (tr ++ [.timerExpired t])
      (UInt32.ofNat row.send.una.val)) U8.max := by
  have actual : rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
    apply rtoExpiryCount_of_eligible
    · simpa [window] using finite
    · intro answered
      exact window answered.2.1
  have qualified : rtoCounts a tr (UInt32.ofNat row.send.una.val) = true := by
    simp [rtoCounts, rtoStallSince, openWindow, clock]
  rw [actual]
  exact due_retransmission_count a tr _ t _ position qualified count

#print axioms deferred_retry_count_after_expiry

/-- Saturation does not change whether the native count has reached R1. -/
theorem reached_r1_of_native_count (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) (count : U8)
    (hcount : count.val = min (retransmissionTimeouts a tr y) U8.max) :
    reached a tr y t (.timeouts 3) = decide (3 ≤ count.val) := by
  change decide (3 ≤ retransmissionTimeouts a tr y) = _
  rw [hcount]
  apply decide_eq_decide.mpr
  have hmax : 3 ≤ (U8.max : Nat) := by
    rw [U8.max_eq]
    decide
  omega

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

private theorem sndStep_effWnd_le_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : ∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) :
    ∀ w, (sndStep a st pe).wnd = some w → (sndStep a st pe).effWnd ≤ w.2.2 := by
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
      split_ifs
      · intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · intro w hw
        exact (Nat.sub_le _ _).trans (h w hw)
      · exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp only [h2, ↓reduceIte]
        intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

/-- The effective window `(sndState a p).effWnd` never exceeds the adopted raw window `w.2.2`
in `(sndState a p).wnd = some w`. -/
theorem sndState_effWnd_le_wnd (a : Agreed) (p : List Event) :
    ∀ w, (sndState a p).wnd = some w → (sndState a p).effWnd ≤ w.2.2 := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) →
      ∀ w, (xs.foldl (sndStep a) st).wnd = some w → (xs.foldl (sndStep a) st).effWnd ≤ w.2.2 := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_effWnd_le_wnd a st pe hst)
  unfold sndState
  exact hfold (withPrefix p) SndState.init (fun _ hw => by cases hw)

#print axioms sndState_effWnd_le_wnd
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

/-- A due first-SYN timer advances the same saturated count even while the
selected SYN still has no physical flight. -/
theorem deferred_syn_due_trace_count {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max) :
    (rtoExpiryCount row).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired t])
        (UInt32.ofNat row.incarnation.send.una.val)) U8.max := by
  have qualified : rtoCounts a tr (UInt32.ofNat row.incarnation.send.una.val) = true := by
    simp [rtoCounts, rtoStallSince, zeroWindowRegime, unacknowledged, clock]
  have nativeCount : rtoExpiryCount row =
      core.num.U8.saturating_add row.incarnation.retrans.retransmissions 1#u8 := by
    have stillSyn : row.send.una = row.send.iss := syn
    apply rtoExpiryCount_of_eligible
    · simpa only [stillSyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] using finite
    · exact fun answered => answered.1 stillSyn
  rw [nativeCount]
  exact due_retransmission_count a tr _ t _ position qualified count

/-- The native count checked by the SYN R2 selector is a lower bound on the
number of qualifying expiries in the history through this tick. This also
covers an already emitted SYN. -/
theorem syn_r2_count_at_selected_expiry {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (selected : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val) :
    4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired t]) (UInt32.ofNat row.incarnation.send.una.val) := by
  have exactCount := deferred_syn_due_trace_count row a tr t syn unacknowledged finite
    position clock count
  have threshold : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  have reached : 3 < (rtoExpiryCount row).val := threshold ▸ selected
  rw [exactCount] at reached
  exact Nat.le_trans (Nat.succ_le_of_lt reached) (Nat.min_le_left _ _)

#print axioms syn_r2_count_at_selected_expiry

/-- The expiry reaches the SYN R2 threshold exactly at the native counted
deadline, including while the first handoff is still deferred. -/
theorem deferred_syn_r2_readback {B E : Type} (row : conn.Conn B E)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (now : U64)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.incarnation.retrans.retry_since.val,
        UInt32.ofNat row.incarnation.send.una.val, true, none⟩)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed conn.r2SynMs.val)) :
    let y := UInt32.ofNat row.incarnation.send.una.val
    (thresholds cfg a tr y).2 = some (.timeoutsAndElapsed 4 conn.r2SynMs.val) ∧
      r2ReachedAtTimeout a tr y now.val (.timeoutsAndElapsed 4 conn.r2SynMs.val) =
        decide (4 ≤ (rtoExpiryCount row).val ∧
          row.incarnation.retrans.retry_since.val + conn.r2SynMs.val ≤ now.val) := by
  dsimp only
  let y := UInt32.ofNat row.incarnation.send.una.val
  have clock : ordinaryRtoStallSince a tr y = some row.incarnation.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, origin, y]
  have afterCount := deferred_syn_due_trace_count row a tr now.val syn unacknowledged finite
    position clock count
  have projection : proj (tr ++ [.timerExpired now.val]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  have dueClock : rtoStallSince a (tr ++ [.timerExpired now.val]) y =
      some row.incarnation.retrans.retry_since.val := by
    simp [rtoStallSince, zeroWindowRegime, projection, unacknowledged,
      ordinaryRtoStallSince, deferredRtoOrigin_snoc_timer, origin, y]
  constructor
  · simp [thresholds, origin, unacknowledged, r1, r2, r2AboveR1]
  · change TcpProtoSpec.reached a (tr ++ [.timerExpired now.val]) y now.val
      (.timeoutsAndElapsed 4 conn.r2SynMs.val) = _
    have reachesCount : (4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) ↔
        (4 ≤ (rtoExpiryCount row).val) := by
      change (rtoExpiryCount row).val =
        min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max at afterCount
      rw [afterCount]
      have ceiling : 4 ≤ U8.max := by
        norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
      omega
    simp only [TcpProtoSpec.reached, dueClock, Option.any_some, reachesCount]
    by_cases enough : 4 ≤ (rtoExpiryCount row).val <;> simp [enough]

#print axioms deferred_syn_r2_readback

/-- An open-window data handoff uses the same prospective count and elapsed
clock in RFC R2 and in the native ordinary timeout selector. -/
theorem deferred_data_r2_readback {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (now : U64) (ms : Nat)
    (window : row.send.window ≠ 0#u64) (openWindow : zeroWindowRegime a (proj tr) = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, false, none⟩)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.send.una.val))
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    r2ReachedAtTimeout a tr (UInt32.ofNat row.send.una.val) now.val (.timeoutsAndElapsed 4 ms) =
      decide (4 ≤ (rtoExpiryCount row).val ∧ row.retrans.retry_since.val + ms ≤ now.val) := by
  let y := UInt32.ofNat row.send.una.val
  have clock : ordinaryRtoStallSince a tr y = some row.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, origin, y]
  have afterCount := deferred_retry_count_after_expiry row a tr now.val window openWindow
    finite position clock count
  have projection : proj (tr ++ [.timerExpired now.val]) = proj tr :=
    TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr now.val
  have dueClock : rtoStallSince a (tr ++ [.timerExpired now.val]) y =
      some row.retrans.retry_since.val := by
    simp [rtoStallSince, projection, openWindow, ordinaryRtoStallSince,
      deferredRtoOrigin_snoc_timer, origin, y]
  change reached a (tr ++ [.timerExpired now.val]) y now.val (.timeoutsAndElapsed 4 ms) = _
  have reachesCount : (4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) ↔
      (4 ≤ (rtoExpiryCount row).val) := by
    change (rtoExpiryCount row).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max at afterCount
    rw [afterCount]
    have ceiling : 4 ≤ U8.max := by
      norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
    omega
  simp only [reached, dueClock, Option.any_some, reachesCount]
  by_cases enough : 4 ≤ (rtoExpiryCount row).val <;> simp [enough]

#print axioms deferred_data_r2_readback

/-- A waiting zero-window probe that has not been answered counts from its
own logical clock, even before the deferred segment has reached the wire. -/
theorem deferred_probe_r2_readback {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (now : U64) (ms : Nat)
    (notSyn : row.send.una ≠ row.send.iss) (window : row.send.window = 0#u64)
    (closedWindow : zeroWindowRegime a (proj tr) = true)
    (unanswered : row.probe_answered ≠ conn.Answered.Yes)
    (noReply : probesAnswered a (proj tr) = false)
    (origin : deferredRtoOrigin a tr = some ⟨row.retrans.retry_since.val,
      UInt32.ofNat row.send.una.val, false, some row.retrans.probe_since.val⟩)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.send.una.val))
    (finite : row.retrans.probe_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    let y := UInt32.ofNat row.send.una.val
    (rtoExpiryCount row).val = min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max ∧
    r2ReachedAtTimeout a tr y now.val (.timeoutsAndElapsed 4 ms) =
      decide (4 ≤ (rtoExpiryCount row).val ∧ row.retrans.probe_since.val + ms ≤ now.val) := by
  dsimp only
  let y := UInt32.ofNat row.send.una.val
  have actual : rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
    apply rtoExpiryCount_of_eligible
    · simpa [notSyn, window] using finite
    · exact fun answered => unanswered answered.2.2
  have qualified : rtoCounts a tr y = true := by
    simp [rtoCounts, rtoStallSince, rtoProbeSince, closedWindow, noReply, origin, y, Option.filter_some]
  have afterCount : (rtoExpiryCount row).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max := by
    rw [actual]
    exact due_retransmission_count a tr y now.val _ position qualified count
  refine ⟨afterCount, ?_⟩
  have projection := TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr now.val
  have dueClock : rtoStallSince a (tr ++ [.timerExpired now.val]) y =
      some row.retrans.probe_since.val := by
    simp [rtoStallSince, rtoProbeSince, projection, closedWindow,
      deferredRtoOrigin_snoc_timer, origin, y, Option.filter_some]
  change reached a (tr ++ [.timerExpired now.val]) y now.val (.timeoutsAndElapsed 4 ms) = _
  have reachesCount : (4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) ↔
      (4 ≤ (rtoExpiryCount row).val) := by
    rw [afterCount]
    have cap : 4 ≤ U8.max := by
      norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
    omega
  simp only [reached, dueClock, Option.any_some, reachesCount]
  by_cases enough : 4 ≤ (rtoExpiryCount row).val <;> simp [enough]

#print axioms deferred_probe_r2_readback

/-! ## 3. Branch 3 (R2 close) RFC justification -/

private theorem deferred_origin_clocks_le {a : Agreed} {tr : List (Entry Message)} {now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) :
    ∀ o, deferredRtoOrigin a tr = some o → o.time ≤ now ∧ ∀ t, o.probe = some t → t ≤ now := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro o origin
    cases origin
  | append_singleton tr e ih =>
    intro o origin
    have previous := ih (fun entry mem => times entry (List.mem_append_left _ mem))
    have current := times e (List.mem_append_right _ (List.mem_singleton_self _))
    unfold deferredRtoOrigin at origin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at origin
    try dsimp only at origin
    split at origin
    · split at origin
      · obtain rfl := Option.some.inj origin
        refine ⟨current, fun t probe => ?_⟩
        dsimp only at probe
        split at probe
        · obtain rfl := Option.some.inj probe
          exact current
        · cases probe
      · exact previous _ origin
    · cases origin
    · split at origin
      · cases origin
      · split at origin
        · split at origin
          · cases origin
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp origin
            exact ⟨current, fun _ probe => by cases probe⟩
        · exact previous _ origin
    · exact previous _ origin

theorem deferred_origin_time_le {a : Agreed} {tr : List (Entry Message)} {now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) (o : DeferredSend) (origin : deferredRtoOrigin a tr = some o) :
    o.time ≤ now :=
  (deferred_origin_clocks_le times o origin).1

private theorem stalled_since_time_le {a : Agreed} {tr : List (Entry Message)}
    {y : UInt32} {now : Nat} (times : ∀ e ∈ tr, e.time ≤ now) :
    ∀ t, stalledSince a tr y = some t → t ≤ now := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro t clock
    cases clock
  | append_singleton tr e ih =>
    intro t clock
    have previous := ih (fun entry mem => times entry (List.mem_append_left _ mem))
    have current := times e (List.mem_append_right _ (List.mem_singleton_self _))
    unfold stalledSince at clock
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at clock
    try dsimp only at clock
    split at clock
    · split at clock
      · cases old : stalledSince a tr y with
        | none =>
          change (stalledSince a tr y).or _ = some t at clock
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact current
        | some oldTime =>
          change (stalledSince a tr y).or _ = some t at clock
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact previous _ old
      · exact previous _ clock
    · split at clock
      · cases clock
      · split at clock
        · obtain rfl := Option.some.inj clock
          exact current
        · exact previous _ clock
    · split at clock
      · exact previous _ clock
      · cases clock

private theorem probe_clock_time_le {a : Agreed} {tr : List (Entry Message)}
    {y : UInt32} {now : Nat} (times : ∀ e ∈ tr, e.time ≤ now) :
    ∀ t, (probeTransmissions a tr y).2 = some t → t ≤ now := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro t clock
    cases clock
  | append_singleton tr e ih =>
    intro t clock
    have previous := ih (fun entry mem => times entry (List.mem_append_left _ mem))
    have current := times e (List.mem_append_right _ (List.mem_singleton_self _))
    unfold probeTransmissions at clock
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at clock
    try dsimp only at clock
    split at clock
    · split at clock
      · change (probeTransmissions a tr y).2.or _ = some t at clock
        cases old : (probeTransmissions a tr y).2 with
        | none =>
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact current
        | some oldTime =>
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact previous _ old
      · exact previous _ clock
    · split at clock
      · cases clock
      · exact previous _ clock
    · split at clock
      · exact previous _ clock
      · cases clock

theorem ordinary_rto_time_le {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {t now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) (clock : ordinaryRtoStallSince a tr y = some t) : t ≤ now := by
  unfold ordinaryRtoStallSince at clock
  cases h : ((deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)).map (·.time) with
  | none => exact stalled_since_time_le times t (by simpa [h] using clock)
  | some time =>
    obtain ⟨o, origin, selected⟩ := Option.map_eq_some_iff.mp h
    have bound := deferred_origin_time_le times o (Option.filter_eq_some_iff.mp origin).1
    have same : time = t := Option.some.inj (by simpa [h] using clock)
    exact (selected.trans same) ▸ bound

theorem rto_stall_time_le {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {t now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) (clock : rtoStallSince a tr y = some t) : t ≤ now := by
  unfold rtoStallSince at clock
  split at clock
  · unfold rtoProbeSince at clock
    cases h : ((deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)).bind (·.probe) with
    | none => exact probe_clock_time_le times t (by simpa [h] using clock)
    | some time =>
      obtain ⟨o, origin, probe⟩ := Option.bind_eq_some_iff.mp h
      have bound := (deferred_origin_clocks_le times o (Option.filter_eq_some_iff.mp origin).1).2 time probe
      have same : time = t := Option.some.inj (by simpa [h] using clock)
      exact same ▸ bound
  · exact ordinary_rto_time_le times clock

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

/-- A due retry retains the ordinary clock of the selected send position. -/
theorem ordinary_retry_clock_after_expiry {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat)
    (selected : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y = ordinaryRtoStallSince a tr y := by
  unfold ordinaryRtoStallSince
  rw [deferredRtoOrigin_snoc_timer]
  cases physical : earliestOutstanding a (proj tr) with
  | none =>
    cases origin : deferredRtoOrigin a tr with
    | none => simp [earliestRtoPosition, physical, origin] at selected
    | some deferred =>
      have position : deferred.seq = y := by
        simpa [earliestRtoPosition, physical, origin] using selected
      simp [Option.filter_some, position]
  | some first =>
    have position : first = y := by simpa [earliestRtoPosition, physical] using selected
    subst first
    have outstanding := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding physical
    have projected : proj (tr ++ [.timerExpired t]) = proj tr := by
      rw [TcpLayerTopDataRfc.proj_append]
      exact List.append_nil _
    have clocks : stalledSince a (tr ++ [.timerExpired t]) y = stalledSince a tr y := by
      unfold stalledSince
      rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [projected, outstanding]
      rfl
    rw [clocks]

/-- Native SYN expiry readback agrees with the appended timeout at SND.UNA. -/
theorem syn_retry_readback_after_expiry {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (unaKept : after.incarnation.send.una = row.incarnation.send.una)
    (clockKept : after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (nativeCount : after.incarnation.retrans.retransmissions = rtoExpiryCount row) :
    ordinaryRtoStallSince a (tr ++ [.timerExpired t]) (UInt32.ofNat after.incarnation.send.una.val) =
      some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired t]) (UInt32.ofNat after.incarnation.send.una.val)) U8.max := by
  rw [unaKept, clockKept, nativeCount]
  exact ⟨(ordinary_retry_clock_after_expiry a tr _ t position).trans clock,
    deferred_syn_due_trace_count row a tr t syn unacknowledged finite position clock count⟩

theorem syn_retry_history_after_quiet_entry {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (e : Entry M)
    (aux : (∃ call, e = .user t call) ∨ (∃ call reason, e = .refused t call reason) ∨
      (∃ cong, e = .congestion t cong) ∨
      e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t ∨
      e = .report t .excessiveRetransmission)
    (send : sndState a (proj (tr ++ [e])) = sndState a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [e]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [e]) y = retransmissionTimeouts a tr y := by
  have expiredProjection : proj (tr ++ [.timerExpired t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  have origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
    unfold deferredRtoOrigin
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  have keptPosition : earliestRtoPosition a (tr ++ [e]) = some y := by
    simpa only [earliestRtoPosition, earliestOutstanding, send, origin] using selected
  have physical : stalledSince a (tr ++ [e]) y = stalledSince a (tr ++ [.timerExpired t]) y := by
    unfold stalledSince
    simp only [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rw [send, expiredProjection]
  have clock : ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
    calc
      _ = ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y := by
        unfold ordinaryRtoStallSince
        rw [origin, deferredRtoOrigin_snoc_timer, physical]
      _ = _ := ordinary_retry_clock_after_expiry a tr y t selected
  have noTimer : ∀ t', e ≠ .timerExpired t' := by
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> intro t' impossible <;> cases impossible
  have noReceive : ∀ r m, e ≠ .received r m := by
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> intro r m impossible <;> cases impossible
  refine ⟨keptPosition, clock, ?_⟩
  rw [retransmissionTimeouts_snoc_other a tr y e noTimer noReceive, keptPosition]
  simp

end TcpLayerTopTimersRtoRfc
