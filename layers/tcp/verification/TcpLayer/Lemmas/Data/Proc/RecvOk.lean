import TcpLayer.Lemmas.Data.Reclaim.Core
import TcpLayer.Lemmas.Data.Proc.Snd
/-! # Pure `TcpProtoSpec` `RecvOk`, PAWS/TS, and `ValidTraceUntimed` bridge (`TcpLayerTopDataProcRecvOk`)

Composable pure `TcpProtoSpec` lemmas for synchronized open-row arrivals:
* `inWindowOk_of_remainingWindow_le`, `effectiveRcvWnd_eq_of_remainingWindow_le`,
  `sentAcks_inRange_of_remainingWindow_le`: bridge the `remainingWindow` invariant
  directly to `InWindowOk`, `effectiveRcvWnd`, and `receivePositions` / `receiveArrival`.
* `tsState_lastRecord_le_lastSegment`: proves `c.lastRecordMs ≤ c.lastSegmentMs`
  for every `TimesOk` trace, discharging `InvalidateOk` directly from the layer's
  `ts_recent_at` idle check.
* `pawsTsInput_head`, `invalidateOk_of_sync`, `rxEffect_and_tsState_snoc_sync`:
  exact PAWS verdict and `tsState` update matching Rust `paws_rejects_fields`
  and `note_timestamp`.
* `actionOk_process_open_nofin`, `actionOk_process_zeroWnd_open`, `rttmOk_open`,
  `recvOk_process_open_nofin`, `validTraceUntimed_snoc_process_open`:
  assemble all conjuncts of `RecvOk` and `ValidTraceUntimed` for synchronized
  open-row non-SYN, non-RST, non-FIN `.process` arrivals.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerAcceptable (inRange32_eq)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat paws_accept_gen)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataProcSnd

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRecvOk

/-! ## `remainingWindow` bridge to `InWindowOk`, `effectiveRcvWnd`, and `sentAcks` -/

private theorem inRange32_mono {lo : UInt32} {w1 w2 : Nat} {x : UInt32}
    (hle : w1 ≤ w2) (h : inRange32 lo w1 x = true) :
    inRange32 lo w2 x = true := by
  rw [inRange32_eq] at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  omega

private theorem acceptable_mono {n : UInt32} {w1 w2 : Nat} {s : Segment}
    (hle : w1 ≤ w2) (h : acceptable n w1 s = true) :
    acceptable n w2 s = true := by
  unfold acceptable at h ⊢
  by_cases hlen : s.segLen = 0
  · simp only [hlen, ↓reduceIte] at h ⊢
    by_cases hw1 : w1 = 0
    · simp only [hw1, ↓reduceIte, beq_iff_eq] at h
      by_cases hw2 : w2 = 0
      · simp [hw2, h]
      · simp only [hw2, ↓reduceIte]
        rw [inRange32_eq, h]
        have hn : n.toNat < 4294967296 := n.toBitVec.isLt
        rw [show n.toNat + 4294967296 - n.toNat = 4294967296 by omega]
        simp only [Nat.mod_self, decide_eq_true_eq]
        omega
    · have hw2 : w2 ≠ 0 := by omega
      simp only [hw1, hw2, ↓reduceIte] at h ⊢
      exact inRange32_mono hle h
  · simp only [hlen, ↓reduceIte] at h ⊢
    by_cases hw1 : w1 = 0
    · simp [hw1] at h
    · have hw2 : w2 ≠ 0 := by omega
      simp only [hw1, hw2, ↓reduceIte] at h ⊢
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact Bool.or_eq_true_iff.mpr (Or.inl (inRange32_mono hle h1))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (inRange32_mono hle h2))

theorem inWindowOk_of_remainingWindow_le (rw : RcvWindow) (s : Segment)
    (hrem : ∀ p ∈ rw.sentAcks, ∀ w, remainingWindow rw.rcvNxt p = some w →
      w.1 = rw.rcvNxt ∧ w.2 ≤ rw.rcvWnd) :
    InWindowOk rw s (acceptable rw.rcvNxt rw.rcvWnd s) := by
  unfold InWindowOk
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨p, hp, w, hrw, hacc⟩)
    · exact h
    · obtain ⟨hw1, hw2⟩ := hrem p hp w hrw
      rw [hw1] at hacc
      exact acceptable_mono hw2 hacc

theorem effectiveRcvWnd_eq_of_remainingWindow_le (a : Agreed) (p : List Event) (x : Rx)
    (hrem : ∀ sa ∈ sentAcks a p, ∀ r, remainingWindow x.d.rcvNxt sa = some r →
      r.1 = x.d.rcvNxt ∧ r.2 ≤ x.d.rcvWnd) :
    effectiveRcvWnd a p x = x.d.rcvWnd := by
  unfold effectiveRcvWnd
  suffices ∀ (sas : List (UInt32 × Nat)) (acc : Nat),
      acc = x.d.rcvWnd →
      (∀ sa ∈ sas, ∀ r, remainingWindow x.d.rcvNxt sa = some r →
        r.1 = x.d.rcvNxt ∧ r.2 ≤ x.d.rcvWnd) →
      sas.foldl (fun w sa =>
        match remainingWindow x.d.rcvNxt sa with
        | some r => if r.1 == x.d.rcvNxt then max w r.2 else w
        | none => w) acc = x.d.rcvWnd by
    exact this (sentAcks a p) x.d.rcvWnd rfl hrem
  intro sas
  induction sas with
  | nil => intro acc hacc _; exact hacc
  | cons hd tl ih =>
    intro acc hacc hlist
    simp only [List.foldl_cons]
    apply ih
    · cases hr : remainingWindow x.d.rcvNxt hd with
      | none => exact hacc
      | some r =>
        obtain ⟨hr1, hr2⟩ := hlist hd List.mem_cons_self r hr
        simp only [hr1, beq_self_eq_true, ↓reduceIte, hacc]
        omega
    · intro sa hsa; exact hlist sa (List.mem_cons_of_mem _ hsa)

private theorem le32_self_true (x : UInt32) : le32 x x = true := by
  rw [le32_nat]
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  rw [show x.toNat + 4294967296 - x.toNat = 4294967296 by omega]
  decide

theorem sentAcks_inRange_of_remainingWindow_le (a : Agreed) (p : List Event)
    (n : UInt32) (W : Nat)
    (hrem : ∀ sa ∈ sentAcks a p, ∀ r, remainingWindow n sa = some r →
      r.1 = n ∧ r.2 ≤ W) :
    ∀ w ∈ sentAcks a p, ∀ y, le32 n y = true → inRange32 w.1 w.2 y = true →
      inRange32 n W y = true := by
  intro w hw y hny hwy
  have hle_wn : le32 w.1 n = true := by
    cases hle : le32 w.1 n with
    | true => rfl
    | false =>
      have hrw : remainingWindow n w = some w := by simp [remainingWindow, hle]
      obtain ⟨hw1, _⟩ := hrem w hw w hrw
      rw [hw1, le32_self_true] at hle
      cases hle
  have hwn_lt : (n - w.1).toNat < 2147483648 := by
    rw [le32_nat, decide_eq_true_eq] at hle_wn
    rw [UInt32.toNat_sub]
    simp only [Nat.reducePow]
    have hw1 : w.1.toNat < 4294967296 := w.1.toBitVec.isLt
    have hn : n.toNat < 4294967296 := n.toBitVec.isLt
    have heq : (4294967296 - w.1.toNat + n.toNat) % 4294967296 =
        (n.toNat + 4294967296 - w.1.toNat) % 4294967296 := by congr 1; omega
    omega
  have hny_lt : (y - n).toNat < 2147483648 := by
    rw [le32_nat, decide_eq_true_eq] at hny
    rw [UInt32.toNat_sub]
    simp only [Nat.reducePow]
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have hn : n.toNat < 4294967296 := n.toBitVec.isLt
    have heq : (4294967296 - n.toNat + y.toNat) % 4294967296 =
        (y.toNat + 4294967296 - n.toNat) % 4294967296 := by congr 1; omega
    omega
  have hwy_lt : (y - w.1).toNat < w.2 := by
    rw [inRange32_eq, decide_eq_true_eq] at hwy
    rw [UInt32.toNat_sub]
    simp only [Nat.reducePow]
    have hw1 : w.1.toNat < 4294967296 := w.1.toBitVec.isLt
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have heq : (4294967296 - w.1.toNat + y.toNat) % 4294967296 =
        (y.toNat + 4294967296 - w.1.toNat) % 4294967296 := by congr 1; omega
    omega
  have hadd_eq : (y - w.1).toNat = (n - w.1).toNat + (y - n).toNat := by
    have hbv : y - w.1 = (n - w.1) + (y - n) := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add, Nat.reducePow]
      have hw1 : w.1.toBitVec.toNat < 4294967296 := w.1.toBitVec.isLt
      have hn : n.toBitVec.toNat < 4294967296 := n.toBitVec.isLt
      have hy : y.toBitVec.toNat < 4294967296 := y.toBitVec.isLt
      omega
    rw [hbv, UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hused_lt : (n - w.1).toNat < w.2 := by omega
  have hrw : remainingWindow n w = some (n, w.2 - (n - w.1).toNat) := by
    simp [remainingWindow, hle_wn, hused_lt]
  obtain ⟨_, hrem_le⟩ := hrem w hw (n, w.2 - (n - w.1).toNat) hrw
  rw [inRange32_eq, decide_eq_true_eq]
  have hy_sub : (y.toNat + 4294967296 - n.toNat) % 4294967296 = (y - n).toNat := by
    rw [UInt32.toNat_sub]; simp only [Nat.reducePow]
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have hn : n.toNat < 4294967296 := n.toBitVec.isLt
    congr 1; omega
  omega

/-! ## `TimesOk` and `tsState` timestamp monotonicity (`lastRecordMs ≤ lastSegmentMs`) -/

private theorem timesOk_snoc_inv {p : List Event} {e : Event} (h : TimesOk (p ++ [e])) :
    TimesOk p ∧ (∀ last, p.getLast? = some last → last.time ≤ e.time) := by
  induction p with
  | nil => exact ⟨trivial, fun _ hl => by simp at hl⟩
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, TimesOk] at h
      exact ⟨trivial, fun last hl => by simp at hl; subst hl; exact h.1⟩
    | cons b t' =>
      simp only [List.cons_append, TimesOk] at h
      obtain ⟨ht, hlast⟩ := ih h.2
      exact ⟨⟨h.1, ht⟩, fun last hl => hlast last (by simpa [List.getLast?_cons_cons] using hl)⟩

theorem tsState_lastRecord_le_lastSegment (a : Agreed) (p : List Event)
    (htimes : TimesOk p) :
    ∀ c, tsState a p = some c →
      c.lastRecordMs ≤ c.lastSegmentMs ∧
      (∀ e, p.getLast? = some e → c.lastSegmentMs ≤ e.time) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro c hc; simp [tsState, withPrefix, withPrefixAux] at hc
  | append_singleton xs e ih =>
    obtain ⟨hxs_t, hle_e⟩ := timesOk_snoc_inv htimes
    intro c hc
    unfold tsState at hc
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
    change tsStep a (tsState a xs) (xs, e) = some c at hc
    have hxs_le : ∀ c0, tsState a xs = some c0 → c0.lastRecordMs ≤ e.time ∧ c0.lastSegmentMs ≤ e.time := by
      intro c0 hc0
      obtain ⟨h1, h2⟩ := ih hxs_t c0 hc0
      cases hne : xs with
      | nil => rw [hne] at hc0; simp [tsState, withPrefix, withPrefixAux] at hc0
      | cons a0 t0 =>
        have hgl : ∃ last, xs.getLast? = some last := by
          rw [hne]; exact ⟨(a0 :: t0).getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast _⟩
        obtain ⟨last, hlast⟩ := hgl
        have := Nat.le_trans (h2 last hlast) (hle_e last hlast)
        exact ⟨Nat.le_trans h1 this, this⟩
    cases e with
    | sent t =>
      simp only [tsStep, Option.map_eq_some_iff] at hc
      obtain ⟨c0, hc0, rfl⟩ := hc
      obtain ⟨hr, _⟩ := hxs_le c0 hc0
      refine ⟨hr, fun e0 he0 => ?_⟩
      simp at he0; subst he0; exact Nat.le_refl _
    | received x =>
      simp only [tsStep] at hc
      unfold rxEffect at hc
      by_cases hps : (peerSyn xs).isNone = true
      · simp only [hps, ↓reduceIte] at hc
        by_cases hs : (x.seg.isSyn && (x.d.action == .process)) = true
        · simp only [hs, ↓reduceIte, tsInitFrom, Option.map_eq_some_iff] at hc
          obtain ⟨v, _, rfl⟩ := hc
          refine ⟨Nat.le_refl _, fun e0 he0 => ?_⟩
          simp at he0; subst he0; exact Nat.le_refl _
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hc
          obtain ⟨c0, hc0, rfl⟩ := hc
          obtain ⟨hr, _⟩ := hxs_le c0 hc0
          refine ⟨hr, fun e0 he0 => ?_⟩
          simp at he0; subst he0; exact Nat.le_refl _
      · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hc
        cases hts0 : tsState a xs with
        | none =>
          rw [hts0] at hc; dsimp only at hc
          split at hc
          · simp only [tsInitFrom, Option.map_eq_some_iff] at hc
            obtain ⟨v, _, rfl⟩ := hc
            refine ⟨Nat.le_refl _, fun e0 he0 => ?_⟩
            simp at he0; subst he0; exact Nat.le_refl _
          · cases hc
        | some c0 =>
          rw [hts0] at hc; dsimp only at hc
          obtain ⟨hr, _⟩ := hxs_le c0 hts0
          by_cases hok : tsOkNow a xs = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨?_, fun e0 he0 => by simp at he0; subst he0; exact Nat.le_refl _⟩
            dsimp only
            split <;> (split <;> [exact Nat.le_refl _; exact hr])
          · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨hr, fun e0 he0 => by simp at he0; subst he0; exact Nat.le_refl _⟩
    | closed t0 c0 =>
      simp only [tsStep] at hc
      obtain ⟨h1, _⟩ := ih hxs_t c hc
      obtain ⟨_, h2⟩ := hxs_le c hc
      exact ⟨h1, fun e0 he0 => by simp at he0; subst he0; exact h2⟩
    | cwndReduced t0 =>
      simp only [tsStep] at hc
      obtain ⟨h1, _⟩ := ih hxs_t c hc
      obtain ⟨_, h2⟩ := hxs_le c hc
      exact ⟨h1, fun e0 he0 => by simp at he0; subst he0; exact h2⟩
    | pathMtuReduced t0 m0 =>
      simp only [tsStep] at hc
      obtain ⟨h1, _⟩ := ih hxs_t c hc
      obtain ⟨_, h2⟩ := hxs_le c hc
      exact ⟨h1, fun e0 he0 => by simp at he0; subst he0; exact h2⟩
    | pathMtuConfirmed t0 m0 =>
      simp only [tsStep] at hc
      obtain ⟨h1, _⟩ := ih hxs_t c hc
      obtain ⟨_, h2⟩ := hxs_le c hc
      exact ⟨h1, fun e0 he0 => by simp at he0; subst he0; exact h2⟩
    | pathProbeRequested t0 s0 m0 =>
      simp only [tsStep] at hc
      obtain ⟨h1, _⟩ := ih hxs_t c hc
      obtain ⟨_, h2⟩ := hxs_le c hc
      exact ⟨h1, fun e0 he0 => by simp at he0; subst he0; exact h2⟩
    | closeRequested t0 =>
      simp only [tsStep] at hc
      obtain ⟨h1, _⟩ := ih hxs_t c hc
      obtain ⟨_, h2⟩ := hxs_le c hc
      exact ⟨h1, fun e0 he0 => by simp at he0; subst he0; exact h2⟩

/-! ## PAWS / `PawsTsInput` / `InvalidateOk` / `rxEffect` / `tsState` step -/

theorem pawsTsInput_head (neg : Bool) (s : Segment) :
    PawsTsInput neg s (if neg then s.tsValues.head?.map (·.1) else none) := by
  unfold PawsTsInput
  cases neg with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases h : s.tsValues with
    | nil => simp [OptionChoice]
    | cons hd tl => simp [OptionChoice]

theorem invalidateOk_of_sync (a : Agreed) (p : List Event) (x : Rx)
    (htimes : TimesOk p)
    (hinv : x.d.invalidate =
      match tsState a p with
      | some c =>
        if a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst then
          decide (tsIdleLimitMs < x.t - c.lastRecordMs)
        else false
      | none => false) :
    InvalidateOk a p x := by
  unfold InvalidateOk
  cases hts : tsState a p with
  | none =>
    simp only [hts] at hinv
    exact hinv
  | some c =>
    simp only [hts] at hinv
    by_cases hcond : (a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst) = true
    · simp only [hcond, ↓reduceIte] at hinv ⊢
      have hrec_le := (tsState_lastRecord_le_lastSegment a p htimes c hts).1
      refine ⟨fun ⟨hidle, _⟩ => ?_, fun h => ?_⟩
      · rw [hinv, decide_eq_true_eq]; omega
      · rw [hinv, decide_eq_true_eq] at h; exact h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      exact hinv

theorem rxEffect_and_tsState_snoc_sync_tsOff (a : Agreed) (p : List Event) (x : Rx)
    (hpeer : (peerSyn p).isSome = true)
    (htsOff : tsOkNow a p = false)
    (hno_syn : x.seg.header.flags.syn = false) :
    (rxEffect a (tsState a p) p x).1 = (if x.d.inWindow then .accept else .outsideWindow) ∧
    tsState a (p ++ [.received x]) =
      (tsState a p).map (fun c => { c with lastSegmentMs := x.t }) := by
  have hps_none : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp [h] at hpeer ⊢
  have hhs_false : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn Segment.isInitialSyn Segment.isSynAck
    simp [hno_syn]
  have hstep : tsState a (p ++ [.received x]) = (rxEffect a (tsState a p) p x).2 := by
    unfold tsState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hstep]
  unfold rxEffect
  simp only [hps_none, Bool.false_eq_true, ↓reduceIte]
  cases tsState a p with
  | none => simp [hhs_false]
  | some c => simp [htsOff]

theorem rxEffect_and_tsState_snoc_sync_tsOn (a : Agreed) (p : List Event) (x : Rx) (tc : TsConn)
    (hpeer : (peerSyn p).isSome = true)
    (hpaws : a.pawsEnabled = true)
    (htsOn : tsOkNow a p = true)
    (hts : tsState a p = some tc)
    (hno_rst : x.seg.header.flags.rst = false)
    (hvalid_imp : tc.st.tsRecentValid = false → tsIdleLimitMs < x.t - tc.lastRecordMs)
    (hinv : x.d.invalidate = decide (tsIdleLimitMs < x.t - tc.lastRecordMs)) :
    let pawsFail : Bool :=
      match x.d.tsVal with
      | none => false
      | some v => lt32 v tc.st.tsRecent && decide (x.t - tc.lastRecordMs ≤ tsIdleLimitMs)
    let records : Bool :=
      x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack &&
      match x.d.tsVal with
      | none => false
      | some v =>
        (decide (tsIdleLimitMs < x.t - tc.lastRecordMs) || le32 tc.st.tsRecent v) &&
        x.d.inWindow && le32 x.seg.header.seq tc.st.lastAckSent
    (rxEffect a (tsState a p) p x).1 =
      (if pawsFail then .rejectSendAck else if x.d.inWindow then .accept else .outsideWindow) ∧
    ∃ tc', tsState a (p ++ [.received x]) = some tc' ∧
      tc'.st.lastAckSent = tc.st.lastAckSent ∧
      tc'.lastSegmentMs = x.t ∧
      (records = true → ∃ v, x.d.tsVal = some v ∧
        tc'.st.tsRecent = v ∧ tc'.st.tsRecentValid = true ∧ tc'.lastRecordMs = x.t) ∧
      (records = false →
        tc'.st.tsRecent = tc.st.tsRecent ∧
        tc'.lastRecordMs = tc.lastRecordMs ∧
        (tc'.st.tsRecentValid = false → tsIdleLimitMs < x.t - tc'.lastRecordMs)) := by
  dsimp only
  have hps_none : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp [h] at hpeer ⊢
  have hstep : tsState a (p ++ [.received x]) = (rxEffect a (tsState a p) p x).2 := by
    unfold tsState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hstep, hts]
  unfold rxEffect
  simp only [hps_none, Bool.false_eq_true, ↓reduceIte, htsOn, hpaws]
  set st1 : TsState := if x.d.invalidate then { tc.st with tsRecentValid := false } else tc.st
  have hst1_recent : st1.tsRecent = tc.st.tsRecent := by
    dsimp only [st1]; split <;> rfl
  have hst1_las : st1.lastAckSent = tc.st.lastAckSent := by
    dsimp only [st1]; split <;> rfl
  have hst1_valid : st1.tsRecentValid = decide (x.t - tc.lastRecordMs ≤ tsIdleLimitMs) := by
    dsimp only [st1]
    rw [hinv]
    by_cases hidle : tsIdleLimitMs < x.t - tc.lastRecordMs
    · have hle_f : ¬ (x.t - tc.lastRecordMs ≤ tsIdleLimitMs) := by omega
      simp [hidle, hle_f]
    · have hle_t : x.t - tc.lastRecordMs ≤ tsIdleLimitMs := by omega
      have htv : tc.st.tsRecentValid = true := by
        cases hv : tc.st.tsRecentValid with
        | true => rfl
        | false => exact absurd (hvalid_imp hv) hidle
      simp [hidle, hle_t, htv]
  have hnot_valid : (!st1.tsRecentValid) = decide (tsIdleLimitMs < x.t - tc.lastRecordMs) := by
    rw [hst1_valid]
    by_cases hidle : tsIdleLimitMs < x.t - tc.lastRecordMs
    · have hle_f : ¬ (x.t - tc.lastRecordMs ≤ tsIdleLimitMs) := by omega
      simp [hidle, hle_f]
    · have hle_t : x.t - tc.lastRecordMs ≤ tsIdleLimitMs := by omega
      simp [hidle, hle_t]
  cases htv : x.d.tsVal with
  | none =>
    simp only [paws, pawsRecords, hno_rst, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.true_and, Bool.and_false]
    refine ⟨by simp, _, rfl, hst1_las, by simp, fun h => by simp at h, fun _ => ⟨hst1_recent, rfl, fun hval => ?_⟩⟩
    dsimp only at hval ⊢
    rw [hst1_valid, decide_eq_false_iff_not] at hval; omega
  | some v =>
    unfold paws pawsRecords
    simp only [hno_rst, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      hst1_recent, hst1_las]
    by_cases hpf : (lt32 v tc.st.tsRecent && decide (x.t - tc.lastRecordMs ≤ tsIdleLimitMs)) = true
    · obtain ⟨hltv, hle_idle⟩ := Bool.and_eq_true _ _ |>.mp hpf
      have hgt_f : decide (tsIdleLimitMs < x.t - tc.lastRecordMs) = false := by
        rw [decide_eq_true_eq] at hle_idle; rw [decide_eq_false_iff_not]; omega
      have hle_t : le32 tc.st.tsRecent v = false := by
        rw [lt32_nat, decide_eq_true_eq] at hltv
        rw [le32_nat, decide_eq_false_iff_not]
        have hv : v.toNat < 4294967296 := v.toBitVec.isLt
        have hr : tc.st.tsRecent.toNat < 4294967296 := tc.st.tsRecent.toBitVec.isLt
        have hne : v.toNat ≠ tc.st.tsRecent.toNat := by
          intro he
          rw [he, show tc.st.tsRecent.toNat + 4294967296 - tc.st.tsRecent.toNat = 4294967296 by omega] at hltv
          omega
        by_cases h1 : v.toNat < tc.st.tsRecent.toNat
        · rw [show tc.st.tsRecent.toNat + 4294967296 - v.toNat = 4294967296 + (tc.st.tsRecent.toNat - v.toNat) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hltv
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hltv
          rw [show v.toNat + 4294967296 - tc.st.tsRecent.toNat = 4294967296 + (v.toNat - tc.st.tsRecent.toNat) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hst1_valid, hnot_valid, hle_idle, hgt_f, hltv, hle_t, Bool.and_self, ↓reduceIte,
        Bool.not_true, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true]
      refine ⟨by simp, _, rfl, hst1_las, by simp, fun h => by simp at h, fun _ => ⟨hst1_recent, rfl, fun hval => ?_⟩⟩
      dsimp only at hval; rw [hst1_valid, hle_idle] at hval; cases hval
    · have hpf_f : (lt32 v tc.st.tsRecent && decide (x.t - tc.lastRecordMs ≤ tsIdleLimitMs)) = false :=
        Bool.eq_false_iff.mpr hpf
      have hcomm : (st1.tsRecentValid && lt32 v tc.st.tsRecent) = false := by
        rw [hst1_valid, Bool.and_comm]; exact hpf_f
      simp only [hpf_f, hcomm, hnot_valid, Bool.false_eq_true, ↓reduceIte]
      cases hin : x.d.inWindow with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.false_eq_true]
        refine ⟨by simp, _, rfl, hst1_las, by simp, fun h => by simp at h, fun _ => ⟨hst1_recent, rfl, fun hval => ?_⟩⟩
        dsimp only at hval ⊢; rw [hst1_valid, decide_eq_false_iff_not] at hval; omega
      | true =>
        have hnot_dec : (!decide (x.t - tc.lastRecordMs ≤ tsIdleLimitMs)) =
            decide (tsIdleLimitMs < x.t - tc.lastRecordMs) := by
          rw [← hst1_valid]; exact hnot_valid
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true, hst1_valid, hnot_dec]
        cases hrec : ((decide (tsIdleLimitMs < x.t - tc.lastRecordMs) || le32 tc.st.tsRecent v) &&
            le32 x.seg.header.seq tc.st.lastAckSent) with
        | true =>
          by_cases hcan : (x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack) = true
          · simp only [hcan, Bool.and_true, ↓reduceIte]
            refine ⟨by simp, _, rfl, by simp, by simp,
              fun _ => ⟨v, by simp, by simp, by simp, by simp⟩, fun h => by simp at h⟩
          · have hcan_f : (x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack) = false :=
              Bool.eq_false_iff.mpr hcan
            simp only [hcan_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp, _, rfl, hst1_las, by simp, fun h => by simp at h,
              fun _ => ⟨hst1_recent, rfl, fun hval => ?_⟩⟩
            dsimp only at hval ⊢; rw [hst1_valid, decide_eq_false_iff_not] at hval; omega
        | false =>
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp, _, rfl, hst1_las, by simp, fun h => by simp at h,
            fun _ => ⟨hst1_recent, rfl, fun hval => ?_⟩⟩
          dsimp only at hval ⊢; rw [hst1_valid, decide_eq_false_iff_not] at hval; omega

/-! ## `ActionOk`, `RttmOk`, `RecvOk`, and `ValidTraceUntimed` for open `.process` arrivals -/

theorem actionOk_process_open_nofin (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized)
    (hno_rst : x.seg.header.flags.rst = false)
    (hno_syn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hverd : x.d.verdict = .accept)
    (hin : x.d.inWindow = true)
    (hact : x.d.action = .process)
    (hack_ok : ackAction cfg.rfc5961Ack false (sndState a p).una (sndState a p).nxt
      (cfg.maxSndWndCap.getD (sndState a p).maxWnd) x.seg.header.ack = .process) :
    ActionOk cfg a p x := by
  have hne_sr : (Phase.synchronized == Phase.synReceived) = false := rfl
  unfold ActionOk
  simp only [hph, hno_rst, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  right
  simp only [hverd, hin, ↓reduceIte, Bool.false_eq_true, false_and, reduceCtorEq]
  unfold SyncedActionOk
  simp only [hph, hne_sr, hno_rst, hno_syn, hack, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, Bool.false_and, false_and]
  rw [hact, hack_ok]

theorem actionOk_process_zeroWnd_open (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized)
    (hno_rst : x.seg.header.flags.rst = false)
    (hno_syn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hverd : x.d.verdict = .outsideWindow)
    (hin : x.d.inWindow = false)
    (hwnd0 : x.d.rcvWnd = 0)
    (hseq : x.seg.header.seq = x.d.rcvNxt)
    (hact : x.d.action = .process)
    (hack_ok : ackAction cfg.rfc5961Ack false (sndState a p).una (sndState a p).nxt
      (cfg.maxSndWndCap.getD (sndState a p).maxWnd) x.seg.header.ack = .process) :
    ActionOk cfg a p x := by
  have hne_sr : (Phase.synchronized == Phase.synReceived) = false := rfl
  have hsync : SyncedActionOk cfg a p x x.d.action := by
    unfold SyncedActionOk
    simp only [hph, hne_sr, hno_rst, hno_syn, hack, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Bool.false_and, false_and]
    rw [hact, hack_ok]
  unfold ActionOk
  simp only [hph, hno_rst, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  right
  simp only [hverd, hin, hwnd0, hno_rst, hno_syn, hseq, Bool.false_eq_true, ↓reduceIte,
    false_and, true_and, false_or, reduceCtorEq]
  by_cases hurg : x.seg.header.flags.urg = true
  · simp only [hurg, ↓reduceIte]; exact hsync
  · simp only [hurg, ↓reduceIte]
    exact Or.inr ⟨Or.inl trivial, hsync⟩

theorem rttmOk_open (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false)
    (hsamp : ∀ sample, x.d.rttSampleTicks = some sample →
      x.d.action = .process ∧ x.seg.header.flags.ack = true ∧
      x.seg.header.flags.rst = false ∧ tsOkNow a p = true ∧
      acksNew a p x = true ∧
      ∃ q ∈ x.seg.tsValues, x.d.tsVal = some q.1 ∧
        sample = cfg.tsValue net x.seg.header.dstPort x.seg.header.srcPort x.t - q.2) :
    RttmOk net cfg a p x := by
  unfold RttmOk
  cases hs : x.d.rttSampleTicks with
  | none => trivial
  | some sample =>
    obtain ⟨hact, hack, hnrst, hts, han, hq⟩ := hsamp sample hs
    have hts' : tsOkNow a (p ++ [.received x]) = tsOkNow a p := by
      obtain ⟨hps, hpss, -, hos, -, -⟩ := nonSyn_observers_snoc_rx a p x hno_syn
      unfold tsOkNow handshakeSeen
      rw [hps, hpss, hos]
    exact ⟨hact, hack, hnrst, by rw [hts']; exact hts, han, hq⟩

theorem recvOk_process_open_nofin (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (x : Rx) (rs : ReceiveState)
    (hph : phase a p = .synchronized)
    (hno_rst : x.seg.header.flags.rst = false)
    (hno_syn : x.seg.header.flags.syn = false)
    (hdec : Received net x.bytes (.accept x.seg))
    (hrst_echo : x.d.rstEcho = none)
    (hts_in : PawsTsInput (tsOkNow a p) x.seg x.d.tsVal)
    (hverd_eq : x.d.verdict = (rxEffect a (tsState a p) p x).1)
    (hinv : InvalidateOk a p x)
    (hrq : ReceiveQueueOk a p x)
    (hrttm : RttmOk net cfg a p x)
    (hact_ok : ActionOk cfg a p x)
    (hce_only : x.d.ceHonored = true → x.ce = true)
    (hce_req : x.ce = true → x.d.verdict = .accept → x.seg.data ≠ [] →
      ecnRequired p = true → x.d.ceHonored = true)
    (hrs : receiveState a p = some rs)
    (hrn : x.d.rcvNxt = rs.next)
    (hin_ok : InWindowOk { rcvNxt := x.d.rcvNxt, rcvWnd := x.d.rcvWnd, sentAcks := sentAcks a p }
      x.seg x.d.inWindow)
    (hwnd_lt : x.d.rcvWnd < 65536 * 2 ^ rcvShiftNow a p) :
    RecvOk net cfg a p x := by
  have hsy : synced a p = true := by unfold synced; rw [hph]
  have hhs_false : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn Segment.isInitialSyn Segment.isSynAck
    simp [hno_syn]
  have hdisc_false : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false := by
    unfold discardsSyn; simp [hno_syn]
  unfold RecvOk
  simp only [hsy, hno_rst, hhs_false, hdisc_false, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, true_implies, false_implies]
  refine ⟨hdec, hrst_echo, hts_in, Or.inl hverd_eq, hinv, hrq, hrttm, hact_ok,
    fun hce => ⟨hce_only hce, trivial, trivial⟩,
    trivial,
    hin_ok,
    by unfold RcvNxtOk; rw [hrs]; exact hrn,
    hwnd_lt,
    fun hce hv _ hne hecn => hce_req hce hv hne hecn⟩

theorem validTraceUntimed_snoc_process_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hno_syn : x.seg.header.flags.syn = false)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have hag0 : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid
  have hag1 := (agreedOk_snoc_process_open net.version (cfgOf secret).rcvShiftWanted p x a
    hno_syn hsettled hag0).1
  have hev : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨hag1,
     hend,
     (fun h => by rw [hnar] at h; cases h),
     (fun h => by rw [hnpa] at h; cases h),
     (fun h => by rw [hnla] at h; cases h),
     (fun h => by rw [hntw] at h; cases h),
     hrecv⟩
  exact validTraceUntimed_snoc_received hvalid hports
    (fun cap hc => by rw [hcap_none] at hc; cases hc) htime hev

#print axioms inWindowOk_of_remainingWindow_le
#print axioms effectiveRcvWnd_eq_of_remainingWindow_le
#print axioms sentAcks_inRange_of_remainingWindow_le
#print axioms tsState_lastRecord_le_lastSegment
#print axioms pawsTsInput_head
#print axioms invalidateOk_of_sync
#print axioms rxEffect_and_tsState_snoc_sync_tsOff
#print axioms rxEffect_and_tsState_snoc_sync_tsOn
#print axioms actionOk_process_open_nofin
#print axioms actionOk_process_zeroWnd_open
#print axioms rttmOk_open
#print axioms recvOk_process_open_nofin
#print axioms validTraceUntimed_snoc_process_open

end TcpLayerTopDataProcRecvOk
