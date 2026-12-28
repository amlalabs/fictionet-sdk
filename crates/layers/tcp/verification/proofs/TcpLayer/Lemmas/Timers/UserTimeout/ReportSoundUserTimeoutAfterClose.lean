import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeLog

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersUserTimeout

/-! # Phase 4 isolated user-timeout RFC lemmas (`TcpLayerTopTimersUserTimeout`)

Isolated module containing ALL Phase 4 user-timeout proof lemmas against
`TcpProtoSpec.userTimeoutExpiredAt`, `UserTimeoutOk`, `TimeoutCloseOk`
(user-timeout disjunct) and `ReportSoundOk` (`.userTimeout` case).
-/

theorem property_append_of_snoc {α : Type} {P : List α → Prop} {log suffix : List α}
    (base : P log) (step : ∀ leading e, e ∈ suffix → P (log ++ leading) → P (log ++ leading ++ [e])) :
    P (log ++ suffix) :=
  TcpLayerTopHandshakeReclaim.property_append_of_snoc base step

/-! ## 1. `sndState`, `probesAnswered`, `userTimeoutNow`, `stalledSince` snoc invariance -/

private theorem prefixesAux_append_snoc {α : Type} (acc xs : List α) (e : α) :
    prefixesAux acc (xs ++ [e]) = prefixesAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons x xs ih =>
    simp only [List.cons_append, prefixesAux, List.cons_append]
    rw [ih (acc ++ [x])]
    simp [List.append_assoc]

private theorem prefixes_snoc {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  simpa [prefixes] using prefixesAux_append_snoc [] xs e

theorem sndState_snoc_nonTxRx (a : Agreed) (p : List Event) (ev : Event)
    (hnx : ∀ x, ev ≠ .sent x) (hnr : ∀ r, ev ≠ .received r) :
    sndState a (p ++ [ev]) = sndState a p := by
  unfold sndState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases ev with
  | sent x => exact absurd rfl (hnx x)
  | received r => exact absurd rfl (hnr r)
  | closed _ _ => rfl
  | cwndReduced _ => rfl
  | pathMtuReduced _ _ => rfl
  | pathMtuConfirmed _ _ => rfl
  | pathProbeRequested _ _ _ => rfl
  | closeRequested _ => rfl

theorem probesAnswered_snoc_nonTxRx (a : Agreed) (p : List Event) (ev : Event)
    (hnx : ∀ x, ev ≠ .sent x) (hnr : ∀ r, ev ≠ .received r) :
    probesAnswered a (p ++ [ev]) = probesAnswered a p := by
  unfold probesAnswered adoptedZero effectiveWindow
  rw [sndState_snoc_nonTxRx a p ev hnx hnr, TcpLayerTopHandshakeReclaim.withPrefix_snoc]
  have hfilt_eq : ∀ f : List Event × Event → Bool, f (p, ev) = false →
      (withPrefix p ++ [(p, ev)]).filter f = (withPrefix p).filter f := fun f hf => by
    rw [List.filter_append, List.filter_cons, List.filter_nil, hf]; simp
  rw [hfilt_eq _ (by
    cases ev with
    | sent x => exact absurd rfl (hnx x)
    | received _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _
    | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ => rfl)]
  cases hlast : ((withPrefix p).filter fun pe => match pe.2 with
      | .sent x => isEffProbe a pe.1 x.seg
      | _ => false).getLast? with
  | none => rfl
  | some last =>
    have hmem : last ∈ (withPrefix p).filter fun pe => match pe.2 with
        | .sent x => isEffProbe a pe.1 x.seg
        | _ => false := List.mem_of_getLast? hlast
    have hmem_wp : last ∈ withPrefix p := (List.mem_filter.mp hmem).1
    have hlen_wp : (withPrefix p).length = p.length := by
      have aux : ∀ acc xs, (withPrefixAux acc xs).length = xs.length := by
        intro acc xs; induction xs generalizing acc with
        | nil => rfl
        | cons x xs ih => simp [withPrefixAux, ih]
      exact aux [] p
    have hlt_last : last.1.length < p.length := by
      have aux : ∀ acc xs (pe : List Event × Event), pe ∈ withPrefixAux acc xs →
          pe.1.length < acc.length + xs.length := by
        intro acc xs; induction xs generalizing acc with
        | nil => intro _ h; cases h
        | cons x xs ih =>
          intro pe h
          simp only [withPrefixAux, List.mem_cons] at h
          rcases h with rfl | h'
          · simp
          · have := ih (acc ++ [x]) pe h'; simp at this ⊢; omega
      have := aux [] p last hmem_wp
      simpa using this
    have hle_drop : last.1.length + 1 ≤ (withPrefix p).length := by omega
    dsimp only
    rw [List.drop_append_of_le_length hle_drop, List.any_append, List.any_append]
    have hany_eq : ∀ g : List Event × Event → Bool, g (p, ev) = false →
        [(p, ev)].any g = false := fun g hg => by simp [hg]
    rw [hany_eq _ (by
      cases ev with
      | received r => exact absurd rfl (hnr r)
      | sent _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _
      | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ => rfl), Bool.or_false,
      hany_eq _ (by
      cases ev with
      | received r => exact absurd rfl (hnr r)
      | sent _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _
      | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ => rfl), Bool.or_false]

theorem userTimeoutNow_snoc_ne {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hne : ∀ t ms, e ≠ .user t (.setUserTimeout ms)) :
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr := by
  unfold userTimeoutNow
  rw [Settings.read_append]
  cases e with
  | user t c =>
    cases c with
    | setUserTimeout ms => exact absurd rfl (hne t ms)
    | _ => rfl
  | _ => rfl

/-- Any entry that is not `.sent`, not `.received`, and not `.wire (.sent/.received)`
leaves `sndState`, `earliestOutstanding`, `probesAnswered`, and `stalledSince` unchanged. -/
def IsNonWireTxRx {M : Type} (e : Entry M) : Prop :=
  (∀ x m, e ≠ .sent x m) ∧
  (∀ r m, e ≠ .received r m) ∧
  (∀ x, e ≠ .wire (.sent x)) ∧
  (∀ r, e ≠ .wire (.received r))

private theorem proj_singleton_nonTxRx {M : Type} (e : Entry M) (h : IsNonWireTxRx e) :
    proj [e] = [] ∨ ∃ w, proj [e] = [w] ∧
      (∀ x, w ≠ .sent x) ∧ (∀ r, w ≠ .received r) := by
  cases e with
  | sent x m => exact (h.1 x m rfl).elim
  | received r m => exact (h.2.1 r m rfl).elim
  | wire w =>
    exact Or.inr ⟨w, rfl, fun x eq => h.2.2.1 x (congrArg Entry.wire eq),
      fun r eq => h.2.2.2 r (congrArg Entry.wire eq)⟩
  | user t c =>
    cases c with
    | close => exact Or.inr ⟨.closeRequested t, rfl, by simp⟩
    | _ => exact Or.inl rfl
  | _ => exact Or.inl rfl

theorem proj_snoc_nonTxRx_sndState {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) :
    sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
  rw [TcpLayerTopDataRfc.proj_append]
  rcases proj_singleton_nonTxRx e h with empty | ⟨w, one, noSend, noRecv⟩
  · rw [empty, List.append_nil]
  · rw [one]
    exact sndState_snoc_nonTxRx a (proj tr) w noSend noRecv

theorem proj_snoc_nonTxRx_probesAnswered {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) :
    probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  rw [TcpLayerTopDataRfc.proj_append]
  rcases proj_singleton_nonTxRx e h with empty | ⟨w, one, noSend, noRecv⟩
  · rw [empty, List.append_nil]
  · rw [one]
    exact probesAnswered_snoc_nonTxRx a (proj tr) w noSend noRecv

theorem stalledSince_snoc_nonTxRx {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (y : UInt32) (h : IsNonWireTxRx e)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [e]) y = stalledSince a tr y := by
  rw [stalledSince_append_singleton, proj_snoc_nonTxRx_sndState a tr e h, hout]
  cases e with
  | sent x m => exact absurd rfl (h.1 x m)
  | received r m => exact absurd rfl (h.2.1 r m)
  | _ => simp


/-! ## 1b. The closed window under an entry that is no segment -/

theorem windowWaits_false_of_outstanding {M : Type} {a : Agreed} {pre : List (Entry M)}
    {y : UInt32} (hy : earliestOutstanding a (proj pre) = some y) :
    windowWaits a pre = false := by
  unfold windowWaits; simp [hy]

theorem queued_snoc_nonSend {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (hnx : ∀ x m, e ≠ .sent x m) (hns : ∀ t d u p, e ≠ .user t (.send d u p)) :
    queued a (tr ++ [e]) = queued a tr := by
  have hw : written (tr ++ [e]) = written tr := by
    unfold written sendStream
    rw [List.filterMap_append, List.flatten_append, List.length_append]
    cases e with
    | user t call =>
      cases call with
      | send d u p => exact (hns t d u p rfl).elim
      | _ => simp
    | _ => simp
  have hs : sentNew a (tr ++ [e]) = sentNew a tr := by
    unfold sentNew
    rw [prefixes_snoc, List.map_append, List.sum_append]
    cases e with
    | sent x m => exact (hnx x m rfl).elim
    | _ => simp
  unfold queued; rw [hw, hs]

theorem windowWaits_snoc_nonTxRx {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) (hns : ∀ t d u p, e ≠ .user t (.send d u p))
    (hnc : ∀ t, e ≠ .user t .close) :
    windowWaits a (tr ++ [e]) = windowWaits a tr := by
  have hsnd := proj_snoc_nonTxRx_sndState a tr e h
  have hzw : zeroWindowRegime a (proj (tr ++ [e])) = zeroWindowRegime a (proj tr) := by
    unfold zeroWindowRegime adoptedZero effectiveWindow; rw [hsnd]
  have heo : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr) := by
    unfold earliestOutstanding; rw [hsnd]
  have hfin : ourFinSeq (proj (tr ++ [e])) = ourFinSeq (proj tr) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases proj_singleton_nonTxRx e h with empty | ⟨w, one, noSend, -⟩
    · rw [empty, List.append_nil]
    · rw [one]
      unfold ourFinSeq txs
      rw [List.filterMap_append]
      cases w with
      | sent x => exact (noSend x rfl).elim
      | _ => simp [Event.tx?]
  have hq := queued_snoc_nonSend a tr e h.1 hns
  have hany : (tr ++ [e]).any Entry.closeCall = tr.any Entry.closeCall := by
    rw [List.any_append]
    cases e with
    | user t call =>
      cases call with
      | close => exact (hnc t rfl).elim
      | _ => simp [Entry.closeCall]
    | _ => simp [Entry.closeCall]
  unfold windowWaits
  simp only [hzw, heo, hfin, hq, hany]

theorem windowProbesAnswered_snoc_nonTxRx {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) (put : ∀ t' y syn, e ≠ .lowerDeferred t' y syn)
    (window : windowWaits a (tr ++ [e]) = windowWaits a tr) :
    windowProbesAnswered a (tr ++ [e]) = windowProbesAnswered a tr := by
  unfold windowProbesAnswered
  rw [TcpLayerTopInv.windowProbesAnswer_snoc, window]
  cases e with
  | sent x m => exact absurd rfl (h.1 x m)
  | received r m => exact absurd rfl (h.2.1 r m)
  | lowerDeferred t y syn => exact absurd rfl (put t y syn)
  | _ => rfl

/-- The first unanswered probe stays the first. -/
theorem windowProbes_first_snoc_nonTxRx {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : IsNonWireTxRx e) (put : ∀ t' y syn, e ≠ .lowerDeferred t' y syn) :
    (windowProbes a (tr ++ [e])).2.2 = (windowProbes a tr).2.2 := by
  rw [TcpLayerTopInv.windowProbes_snoc]
  cases e with
  | sent x m => exact absurd rfl (h.1 x m)
  | received r m => exact absurd rfl (h.2.1 r m)
  | lowerDeferred t y syn => exact absurd rfl (put t y syn)
  | probeExpired t | timerExpired t => dsimp only; split <;> rfl
  | _ => rfl

/-- The user timeout has not run out since the first probe of the closed window that has no answer. -/
def ProbesInTime {M : Type} (a : Agreed) (pre : List (Entry M)) (t : Nat) : Prop :=
  windowWaits a pre = true → windowProbesAnswered a pre = false →
    ∀ ms f, userTimeoutNow pre = some ms → (windowProbes a pre).2.2 = some f → t < f + ms

theorem ProbesInTime.of_open {M : Type} {a : Agreed} {pre : List (Entry M)} {t : Nat}
    (open_ : windowWaits a pre = false) : ProbesInTime a pre t :=
  fun waits => absurd (open_.symm.trans waits) Bool.false_ne_true

theorem ProbesInTime.of_outstanding {M : Type} {a : Agreed} {pre : List (Entry M)} {t : Nat} {y : UInt32}
    (out : earliestOutstanding a (proj pre) = some y) : ProbesInTime a pre t :=
  .of_open (windowWaits_false_of_outstanding out)

/-! ## 2. `userTimeoutExpiredAt` characterization -/

theorem userTimeoutExpiredAt_eq_false_of_none_timeout {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat)
    (h : userTimeoutNow pre = none) :
    userTimeoutExpiredAt a pre t = false := by
  unfold userTimeoutExpiredAt; rw [h]; simp

/-- With the closed window's probes in time only the segment outstanding or put off is left to look at. -/
theorem ProbesInTime.userTimeoutExpiredAt {M : Type} {a : Agreed} {pre : List (Entry M)} {t : Nat}
    (probes : ProbesInTime a pre t) : userTimeoutExpiredAt a pre t =
      (!probesAnswered a (proj pre) && match userTimeoutNow pre, earliestRtoPosition a pre with
        | some ms, some y =>
          (!relistens a (proj pre) || decide (0 < retransmissionTimeouts a pre y)) &&
            match rtoStallSince a pre y with
            | some f => decide (f + ms ≤ t)
            | none => false
        | _, _ => false) := by
  unfold TcpProtoSpec.userTimeoutExpiredAt
  refine (congrArg (_ || ·) ?_).trans (Bool.or_false _)
  by_contra late
  simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at late
  obtain ⟨⟨waits, unanswered⟩, ms, set_, f, first, over⟩ := late
  exact absurd over (Nat.not_le.mpr (probes waits unanswered ms f set_ first))

theorem userTimeoutExpiredAt_eq_false_of_none_waiting {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat)
    (h : earliestRtoPosition a pre = none) (probes : ProbesInTime a pre t) :
    userTimeoutExpiredAt a pre t = false := by
  rw [probes.userTimeoutExpiredAt, h]; cases userTimeoutNow pre <;> simp

theorem userTimeoutExpiredAt_eq_false_of_probes_answered {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat)
    (h : probesAnswered a (proj pre) = true) (probes : ProbesInTime a pre t) :
    userTimeoutExpiredAt a pre t = false := by
  rw [probes.userTimeoutExpiredAt, h]; rfl

theorem userTimeoutExpiredAt_eq_false_of_lt {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t ms : Nat) (y : UInt32)
    (hms : userTimeoutNow pre = some ms)
    (hy : earliestRtoPosition a pre = some y)
    (ahead : ∀ f, rtoStallSince a pre y = some f → t < f + ms) (probes : ProbesInTime a pre t) :
    userTimeoutExpiredAt a pre t = false := by
  rw [probes.userTimeoutExpiredAt, hms, hy]
  cases since : rtoStallSince a pre y with
  | none => simp [since]
  | some f => simp [since, ahead f since]

theorem userTimeoutExpiredAt_eq_false_of_half_open_zero {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t : Nat) (y : UInt32)
    (hy : earliestRtoPosition a pre = some y)
    (hrel : relistens a (proj pre) = true)
    (hcnt : retransmissionTimeouts a pre y = 0) (probes : ProbesInTime a pre t) :
    userTimeoutExpiredAt a pre t = false := by
  rw [probes.userTimeoutExpiredAt, hy]
  cases userTimeoutNow pre with
  | none => simp
  | some ms => simp [hrel, hcnt]

theorem userTimeoutExpiredAt_eq_true_of {M : Type}
    (a : Agreed) (pre : List (Entry M)) (t ms f : Nat) (y : UInt32)
    (hpa : probesAnswered a (proj pre) = false)
    (hms : userTimeoutNow pre = some ms)
    (hy : earliestRtoPosition a pre = some y)
    (hho : relistens a (proj pre) = false ∨ 0 < retransmissionTimeouts a pre y)
    (hf : rtoStallSince a pre y = some f)
    (hle : f + ms ≤ t) :
    userTimeoutExpiredAt a pre t = true := by
  unfold userTimeoutExpiredAt
  rw [hpa, hms, hy]; dsimp only; rw [hf]
  rcases hho with hrel | hcnt
  · simp [hrel, hle]
  · simp [hcnt, hle]

/-- The user timeout runs out since the first probe of a closed window that has no answer. -/
theorem userTimeoutExpiredAt_eq_true_of_probes {M : Type}
    {a : Agreed} {pre : List (Entry M)} {t ms f : Nat} (waits : windowWaits a pre = true)
    (unanswered : windowProbesAnswered a pre = false) (set_ : userTimeoutNow pre = some ms)
    (first : (windowProbes a pre).2.2 = some f) (over : f + ms ≤ t) :
    userTimeoutExpiredAt a pre t = true := by
  unfold userTimeoutExpiredAt
  simp [waits, unanswered, set_, first, over]

theorem userTimeoutExpiredAt_unpack {M : Type}
    {a : Agreed} {pre : List (Entry M)} {t : Nat}
    (h : userTimeoutExpiredAt a pre t = true) :
    (probesAnswered a (proj pre) = false ∧
      ∃ ms y f, userTimeoutNow pre = some ms ∧
        earliestRtoPosition a pre = some y ∧
        (relistens a (proj pre) = false ∨ 0 < retransmissionTimeouts a pre y) ∧
        rtoStallSince a pre y = some f ∧ f + ms ≤ t) ∨
    (windowWaits a pre = true ∧ windowProbesAnswered a pre = false ∧
      ∃ ms f, userTimeoutNow pre = some ms ∧ (windowProbes a pre).2.2 = some f ∧ f + ms ≤ t) := by
  unfold userTimeoutExpiredAt at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  swap
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨waits, unanswered⟩, ms, set_, f, first, over⟩ := h
    exact .inr ⟨waits, unanswered, ms, f, set_, first, over⟩
  left
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  cases hms : userTimeoutNow pre with
  | none => rw [hms] at h; cases h.2
  | some ms =>
    cases hy : earliestRtoPosition a pre with
    | none => rw [hms, hy] at h; cases h.2
    | some y =>
      have h2 := h.2
      rw [hms, hy] at h2; dsimp only at h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
      cases hf : rtoStallSince a pre y with
      | none => rw [hf] at h2; cases h2.2
      | some f =>
        rw [hf] at h2
        simp only [decide_eq_true_eq] at h2
        exact ⟨ms, y, f, rfl, rfl, h2.1, hf, h2.2⟩

theorem outstanding_of_earliestOutstanding {a : Agreed} {p : List Event} {y : UInt32}
    (hy : earliestOutstanding a p = some y) :
    outstanding (sndState a p) y = true := by
  unfold earliestOutstanding at hy
  dsimp only at hy
  split at hy
  · rename_i hcond
    obtain rfl := Option.some.inj hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    unfold outstanding
    rw [hcond.1, Bool.true_and]
    unfold inRange32
    have hdist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (sndState a p).una.toNat (sndState a p).una.toNat = some 0 := by
      have hlt : (sndState a p).una.toNat < 2 ^ 32 := (sndState a p).una.toNat_lt
      simp [SerialArithmetic.distance, SerialArithmetic.tcpBits, SerialArithmetic.modulus,
        SerialArithmetic.half, SerialArithmetic.Valid]; omega
    rw [hdist]
    simp only [Option.any_some, decide_eq_true_eq]
    by_contra hle
    have h0 : ((sndState a p).nxt - (sndState a p).una).toNat = 0 := by omega
    have hsub0 : (sndState a p).nxt - (sndState a p).una = 0 :=
      UInt32.ext h0
    have heq : (sndState a p).una = (sndState a p).nxt := by
      have := congrArg (· + (sndState a p).una) hsub0
      simpa using this.symm
    exact hcond.2 heq
  · cases hy

/-- What neither goes nor comes, and leaves the segment that was put off, leaves the start of the wait. -/
theorem ordinaryRtoStallSince_snoc_nonTxRx {M : Type}
    (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32)
    (h : IsNonWireTxRx e)
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (waits : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
  unfold ordinaryRtoStallSince
  rw [origin]
  rcases Option.or_eq_some_iff.mp waits with sent | ⟨-, put⟩
  · rw [stalledSince_snoc_nonTxRx a tr e y h (outstanding_of_earliestOutstanding sent)]
  · obtain ⟨o, found, rfl⟩ := Option.map_eq_some_iff.mp put
    simp [found, Option.filter_some]

theorem probeTransmissions_snoc_nonTxRx {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (y : UInt32) (h : IsNonWireTxRx e) :
    probeTransmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none) := by
  unfold probeTransmissions
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [proj_snoc_nonTxRx_sndState a tr e h]
  cases e with
  | sent x m => exact absurd rfl (h.1 x m)
  | received r m => exact absurd rfl (h.2.1 r m)
  | _ => rfl

/-- A wait that runs after such an entry ran before it, from the same start. -/
theorem rtoStallSince_of_snoc_nonTxRx {M : Type}
    {a : Agreed} {tr : List (Entry M)} {e : Entry M} {y : UInt32} {f : Nat}
    (h : IsNonWireTxRx e)
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (waits : earliestRtoPosition a tr = some y)
    (after : rtoStallSince a (tr ++ [e]) y = some f) : rtoStallSince a tr y = some f := by
  unfold rtoStallSince at after ⊢
  rw [ordinaryRtoStallSince_snoc_nonTxRx a tr e y h origin waits] at after
  simp only [zeroWindowRegime, adoptedZero, effectiveWindow, rtoProbeSince,
    proj_snoc_nonTxRx_sndState a tr e h, origin, probeTransmissions_snoc_nonTxRx a tr e y h] at after ⊢
  grind

/-- A user timeout that has not run out has not run out after such an entry. -/
theorem userTimeoutExpiredAt_snoc_nonTxRx {M : Type}
    (a : Agreed) (tr : List (Entry M)) (e : Entry M) (t : Nat)
    (h : IsNonWireTxRx e) (put : ∀ t' y syn, e ≠ .lowerDeferred t' y syn)
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (hrel : relistens a (proj (tr ++ [e])) = relistens a (proj tr))
    (counts : relistens a (proj tr) = false ∨ ∀ t', e ≠ .timerExpired t')
    (hne : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms))
    (window : windowWaits a (tr ++ [e]) = windowWaits a tr)
    (runs : userTimeoutExpiredAt a tr t = false) :
    userTimeoutExpiredAt a (tr ++ [e]) t = false := by
  by_contra over
  rcases userTimeoutExpiredAt_unpack (Bool.not_eq_false _ ▸ over) with
    ⟨unanswered, ms, y, f, set_, position, half, since, late⟩ | ⟨waits, unanswered, ms, f, set_, first, late⟩
  swap
  · exact Bool.false_ne_true (runs.symm.trans (userTimeoutExpiredAt_eq_true_of_probes (window ▸ waits)
      (windowProbesAnswered_snoc_nonTxRx a tr e h put window ▸ unanswered) (userTimeoutNow_snoc_ne tr e hne ▸ set_)
      (windowProbes_first_snoc_nonTxRx a tr e h put ▸ first) late))
  rw [proj_snoc_nonTxRx_probesAnswered a tr e h] at unanswered
  rw [userTimeoutNow_snoc_ne tr e hne] at set_
  have same : earliestRtoPosition a (tr ++ [e]) = earliestRtoPosition a tr := by
    unfold earliestRtoPosition earliestOutstanding
    rw [proj_snoc_nonTxRx_sndState a tr e h, origin]
  rw [hrel] at half
  have before := same.symm.trans position
  refine Bool.false_ne_true (runs.symm.trans (userTimeoutExpiredAt_eq_true_of a tr t ms f y unanswered set_ before
    (counts.elim .inl fun other => half.imp_right fun some_ => ?_)
    (rtoStallSince_of_snoc_nonTxRx h origin before since) late))
  rw [retransmissionTimeouts_snoc_other a tr y e other h.2.1, position] at some_
  simpa using some_

theorem userTimeoutExpiredAt_snoc_timerExpired_of_not_relistens {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t' t : Nat) (hrel : relistens a (proj tr) = false)
    (runs : userTimeoutExpiredAt a tr t = false) :
    userTimeoutExpiredAt a (tr ++ [.timerExpired t']) t = false :=
  userTimeoutExpiredAt_snoc_nonTxRx a tr _ t (by simp [IsNonWireTxRx]) nofun (deferredRtoOrigin_snoc_timer a tr t')
    (by rw [TcpLayerTopDataRfc.proj_append]; exact congrArg _ (List.append_nil _)) (.inl hrel) nofun
    (windowWaits_snoc_nonTxRx a tr _ (by simp [IsNonWireTxRx]) nofun nofun) runs

/-! ## 3. `inResponse` append helpers -/

theorem inResponse_append_of_lt {M : Type} (tr es : List (Entry M)) {i k : Nat}
    (hk : k < tr.length) :
    inResponse (tr ++ es) i k = inResponse tr i k := by
  unfold inResponse
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    have := h2 j hj
    rwa [List.getElem?_append_left (by omega)] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    rw [List.getElem?_append_left (by omega)]
    exact h2 j hj

theorem inResponse_append_next {M : Type} (tr : List (Entry M)) (e0 e1 : Entry M) (rest : List (Entry M)) :
    inResponse (tr ++ e0 :: e1 :: rest) tr.length (tr.length + 1) = true :=
  inResponse_next (tr ++ e0 :: e1 :: rest) tr.length

theorem timeoutCloseOk_append_userTimeout {M : Type}
    {cfg : EndpointConfig} {a : Agreed} {tr rest : List (Entry M)} {t : Nat}
    (hok : TimeoutCloseOk cfg a tr)
    (hexp : userTimeoutExpiredAt a tr t = true)
    (hno : ∀ e ∈ rest, ∀ t' c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t' c)) :
    TimeoutCloseOk cfg a (tr ++ Entry.wire (.closed t .timeout) :: rest) := by
  intro i t' c hc hget
  by_cases hilt : i < tr.length
  · rw [List.getElem?_append_left hilt] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
    rcases hok i t' c hc hget with ⟨j, te, y, r2, hir, hj, hrest⟩ |
        ⟨hct, j, te, r2, hir, hj, hrest⟩ | h3 | h4 | h5
    · have hjlt : j < i := lt_of_inResponse hir
      left
      refine ⟨j, te, y, r2, by rw [inResponse_append_of_lt tr _ hilt]; exact hir,
        by rw [List.getElem?_append_left (by omega)]; exact hj, ?_⟩
      rw [List.take_append_of_le_length (by omega)]
      exact hrest
    · have hjlt : j < i := lt_of_inResponse hir
      refine Or.inr (Or.inl ⟨hct, j, te, r2, by rw [inResponse_append_of_lt tr _ hilt]; exact hir,
        (probeTimedOut_append (by omega)).mpr hj, ?_⟩)
      rw [List.take_append_of_le_length (by omega)]
      exact hrest
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · by_cases hieq : i = tr.length
    · subst hieq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      rcases userTimeoutExpiredAt_unpack hexp with outstanding | waits
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, outstanding⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, waits⟩)))
    · have hgt : tr.length < i := by omega
      rw [List.getElem?_append_right (by omega)] at hget
      have hsub : i - tr.length = (i - tr.length - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ] at hget
      exact absurd rfl (hno _ (List.mem_of_getElem? hget) t' c hc)

/-- Soundness witness for `.report t .userTimeout` at index `tr.length + 1` in
`tr ++ [.wire (.closed t .timeout), .report t .userTimeout]`. -/
theorem reportSound_userTimeout_after_close {M : Type}
    {a : Agreed} {tr : List (Entry M)} {t : Nat}
    (hexp : userTimeoutExpiredAt a tr t = true) :
    let tr' : List (Entry M) := tr ++ [Entry.wire (.closed t .timeout), .report t .userTimeout]
    ∃ j tc, inResponse tr' j (tr.length + 1) = true ∧
      tr'[j]? = some (.wire (.closed tc .timeout)) ∧
      userTimeoutExpiredAt a (tr'.take j) tc = true := by
  refine ⟨tr.length, t, inResponse_append_next tr _ _ [], ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]; exact hexp

#print axioms userTimeoutExpiredAt_snoc_nonTxRx
#print axioms timeoutCloseOk_append_userTimeout
end TcpLayerTopTimersUserTimeout
