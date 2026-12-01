import TcpLayerTopHandshakeIcmpTrace
import TcpProtoSpec.SendStream

/-! # Pure `TcpProtoSpec` endpoint-trace preservation for `SYN-SENT` / `SYN-RECEIVED` tick transitions

100% pure `TcpProtoSpec` (ZERO dependence on Aeneas or `TcpLayerTopInv`):

* `congestionNow_none_of_not_established`: before `ESTABLISHED`, no `.congestion` entry can exist.
* `validTraceUntimed_snoc_closed_timeout`: `ValidTraceUntimed` under `p ++ [.closed t .timeout]`.
* `endpointTraceUntimed_tick_userTimeoutClose`: `[.wire (.closed t .timeout), .report t .userTimeout]`.
* `endpointTraceUntimed_tick_r2Close`: `[.timerExpired t, .wire (.closed t .timeout), .report t .aborted]`.
* `endpointTraceUntimed_tick_rtoOnly`: `[.timerExpired t]`.
* `endpointTraceUntimed_tick_rtoR1Off`: `[.timerExpired t, .negativeAdvice t]`.
* `endpointTraceUntimed_tick_rtoR1On`: `[.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]`.
* `RowMatchesInc` trace-update equations (`proj`, `rtoAfter`, `reducedThisWindow`, `dupAcks`,
  `inRecovery`, `lossEpisode`, `congestionNow`, `lastCall`, `sendStream`, `receivedStream`,
  `written`, `sentNew`, `sentOnce`, `connectionLive`, `listening`, `listens`, `entries`).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickTrace

/-! ## General suffix list helpers -/

theorem getElem?_append_lt {α : Type} {xs suf : List α} {i : Nat} (hi : i < xs.length) :
    (xs ++ suf)[i]? = xs[i]? :=
  List.getElem?_append_left hi

theorem take_append_le {α : Type} (xs suf : List α) {k : Nat} (hk : k ≤ xs.length) :
    (xs ++ suf).take k = xs.take k :=
  List.take_append_of_le_length hk

theorem lt_of_getElem?_append_not_mem {α : Type} {xs suf : List α} {x : α} {i : Nat}
    (hi : (xs ++ suf)[i]? = some x) (hnm : x ∉ suf) :
    i < xs.length := by
  by_cases hlt : i < xs.length
  · exact hlt
  · exfalso
    rw [List.getElem?_append_right (by omega)] at hi
    exact hnm (List.mem_of_getElem? hi)

theorem prefixes_append {α : Type} (xs suf : List α) :
    prefixes (xs ++ suf) = prefixes xs ++ (prefixes suf).map (fun pe => (xs ++ pe.1, pe.2)) := by
  induction suf using List.reverseRecOn with
  | nil => simp [prefixes, prefixesAux]
  | append_singleton init e ih =>
    rw [← List.append_assoc, prefixes_snoc, ih, prefixes_snoc, List.map_append, List.map_singleton,
      List.append_assoc]

theorem forall_prefixes_append {α : Type} {P : List α × α → Prop} {xs suf : List α}
    (hxs : ∀ pe ∈ prefixes xs, P pe)
    (hsuf : ∀ pe ∈ prefixes suf, P (xs ++ pe.1, pe.2)) :
    ∀ pe ∈ prefixes (xs ++ suf), P pe := by
  intro pe hpe
  rw [prefixes_append, List.mem_append, List.mem_map] at hpe
  rcases hpe with h | ⟨q, hq, rfl⟩
  · exact hxs pe h
  · exact hsuf q hq

theorem inResponse_append_le {M : Type} (tr suf : List (Entry M)) {i k : Nat}
    (hk : k ≤ tr.length) :
    inResponse (tr ++ suf) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro h j hj
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_append_lt (by omega)] at this
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_append_lt (by omega)]

theorem reactionEnd_append_nonReaction {M : Type} (tr : List (Entry M)) (e0 : Entry M)
    (tail : List (Entry M)) (hnr : e0.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ e0 :: tail) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := by omega
  rw [List.drop_append_of_le_length hle]
  rw [takeWhile_append_cons_false Entry.isReaction (tr.drop (j + 1)) tail e0 hnr]

theorem rtoAtReaction_append_nonReaction {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e0 : Entry M) (tail : List (Entry M)) (hnr : e0.isReaction = false)
    {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ e0 :: tail) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_append_nonReaction tr e0 tail hnr hi,
    take_append_le tr (e0 :: tail) (reactionEnd_le_length tr hi)]

theorem range_filter_append_false {n m : Nat} {p : Nat → Bool}
    (h : ∀ k, n ≤ k → k < n + m → p k = false) :
    (List.range (n + m)).filter p = (List.range n).filter p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, List.range_succ, List.filter_append]
    simp only [List.filter_cons, h (n + m) (by omega) (by omega), Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil]
    exact ih (fun k hk1 hk2 => h k hk1 (by omega))

theorem maxSmssInRange_append_lt {M : Type} (tr suf : List (Entry M))
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ suf) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  rw [List.length_append]
  rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_append_lt hklt]

/-! ## Monotonicity of `established` and absence of `.congestion` before `ESTABLISHED` -/

private theorem peerSyn_isSome_append (p q : List Event)
    (h : (peerSyn p).isSome = true) : (peerSyn (p ++ q)).isSome = true := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hp : (List.filterMap Event.rx? p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => simp [hp] at h
  | some _ => simp

theorem established_mono (a : Agreed) (p q : List Event)
    (h : established a p = true) : established a (p ++ q) = true := by
  unfold established at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨peerSyn_isSome_append p q h.1, TcpProtoSpec.SendStream.sndState_synAcked_append a p q h.2⟩

private theorem no_congestion_of_not_established {M : Type} {a : Agreed}
    {tr : List (Entry M)}
    (hcr : ∀ pe ∈ prefixes tr, match pe.2 with
      | .congestion _ c => CongestionStepOk a pe.1 (congestionNow pe.1) c
      | .idleRestart _ _ => (congestionNow pe.1).isSome = true
      | _ => True)
    (hnest : established a (proj tr) = false) :
    ∀ e ∈ tr, ∀ t c, e ≠ Entry.congestion t c ∧ e ≠ Entry.idleRestart t c := by
  induction tr using List.reverseRecOn with
  | nil => intro e he; cases he
  | append_singleton pre e ih =>
    have hproj_app : proj (pre ++ [e]) = proj pre ++ proj [e] := by
      unfold proj; rw [List.filterMap_append]
    have hnest_pre : established a (proj pre) = false := by
      cases h : established a (proj pre) with
      | false => rfl
      | true =>
        have h1 := established_mono a (proj pre) (proj [e]) h
        rw [← hproj_app, hnest] at h1; cases h1
    have hcr_pre : ∀ pe ∈ prefixes pre, match pe.2 with
        | .congestion _ c => CongestionStepOk a pe.1 (congestionNow pe.1) c
        | .idleRestart _ _ => (congestionNow pe.1).isSome = true
        | _ => True := fun pe hpe =>
      hcr pe (by rw [prefixes_snoc, List.mem_append]; exact Or.inl hpe)
    have hno_pre := ih hcr_pre hnest_pre
    have hcnow_none : congestionNow pre = none := by
      unfold congestionNow
      rw [List.filterMap_eq_nil_iff.mpr (fun x hx => by
        have hxm : x ∈ pre := List.mem_reverse.mp hx
        cases x with
        | congestion t c => exact absurd rfl (hno_pre _ hxm t c).1
        | idleRestart t c => exact absurd rfl (hno_pre _ hxm t c).2
        | _ => rfl)]
      rfl
    have hlast := hcr (pre, e) (by rw [prefixes_snoc, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
    intro x hx t c
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hno_pre x h t c
    · refine ⟨fun hxeq => ?_, fun hxeq => ?_⟩
      · subst hxeq
        dsimp only at hlast
        rw [hcnow_none] at hlast
        have hest_true : established a (proj pre) = true := hlast.1
        rw [hnest_pre] at hest_true; cases hest_true
      · subst hxeq
        dsimp only at hlast
        rw [hcnow_none] at hlast
        cases hlast

theorem congestionNow_none_of_not_established {M : Type} {lcfg : LocalConfig} {p : RtoProfile}
    {net : Network} {a : Agreed} {tr : List (Entry M)}
    (hcr : CongestionRecordsOk lcfg p net a tr)
    (hnest : established a (proj tr) = false) (i : Nat) :
    congestionNow (tr.take i) = none := by
  have steps : ∀ pe ∈ prefixes tr, match pe.2 with
      | .congestion _ c => CongestionStepOk a pe.1 (congestionNow pe.1) c
      | .idleRestart _ _ => (congestionNow pe.1).isSome = true
      | _ => True := by
    intro pe mem
    obtain ⟨history, entry⟩ := pe
    have ok := hcr.1 (history, entry) mem
    cases entry with
    | congestion _ _ => exact ok.1
    | idleRestart _ _ =>
      dsimp only at ok
      obtain ⟨pc, hpc, _⟩ := ok
      dsimp only
      rw [hpc]
      rfl
    | _ => exact True.intro
  have hno := no_congestion_of_not_established steps hnest
  unfold congestionNow
  rw [List.filterMap_eq_nil_iff.mpr (fun x hx => by
    have hxm : x ∈ tr := List.mem_of_mem_take (List.mem_reverse.mp hx)
    cases x with
    | congestion t c => exact absurd rfl (hno _ hxm t c).1
    | idleRestart t c => exact absurd rfl (hno _ hxm t c).2
    | _ => rfl)]
  rfl

/-! ## Non-event entry invariance (`proj`, `transmissions`, `stalledSince`, `reached`, `thresholds`, `rtoAfter`) -/

theorem proj_snoc_none {M : Type} (tr : List (Entry M)) (e : Entry M) (he : e.event? = none) :
    proj (tr ++ [e]) = proj tr := by
  unfold proj
  rw [List.filterMap_append]
  simp [he]

theorem outstanding_of_earliestOutstanding {a : Agreed} {p : List Event} {y : UInt32}
    (h : earliestOutstanding a p = some y) :
    outstanding (sndState a p) y = true := by
  unfold earliestOutstanding at h
  dsimp only at h
  split at h
  · rename_i hcond
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    unfold outstanding inRange32
    simp only [hcond.1, Bool.true_and]
    have hval : SerialArithmetic.Valid SerialArithmetic.tcpBits (sndState a p).una.toNat := by
      unfold SerialArithmetic.Valid SerialArithmetic.tcpBits SerialArithmetic.modulus
      exact ⟨by decide, (sndState a p).una.toBitVec.isLt⟩
    have hdist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (sndState a p).una.toNat (sndState a p).una.toNat = some 0 := by
      unfold SerialArithmetic.distance SerialArithmetic.tcpBits SerialArithmetic.modulus
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hval, hval⟩ h)]
      congr 1; omega
    rw [hdist]
    have hne : (sndState a p).nxt - (sndState a p).una ≠ 0 := by
      intro hz
      have hbv := congrArg UInt32.toBitVec hz
      rw [UInt32.toBitVec_sub, UInt32.toBitVec_zero] at hbv
      have heq : (sndState a p).nxt.toBitVec = (sndState a p).una.toBitVec := by
        rw [← BitVec.sub_add_cancel (sndState a p).nxt.toBitVec (sndState a p).una.toBitVec,
          hbv, BitVec.zero_add]
      exact hcond.2 (UInt32.eq_of_toBitVec_eq heq).symm
    have hpos : 0 < ((sndState a p).nxt - (sndState a p).una).toNat := by
      by_contra h0
      have h0' : ((sndState a p).nxt - (sndState a p).una).toNat = 0 := by omega
      exact hne (UInt32.toNat_inj.mp h0')
    simpa using hpos
  · cases h

theorem transmissions_snoc_none {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : e.event? = none) (hns : ∀ x m, e ≠ .sent x m) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    transmissions a (tr ++ [e]) y = transmissions a tr y := by
  unfold transmissions
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x m => exact absurd rfl (hns x m)
  | _ => dsimp only; rw [proj_snoc_none tr _ he, hout]; rfl

theorem stalledSince_snoc_none {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : e.event? = none) (hns : ∀ x m, e ≠ .sent x m) (hnr : ∀ x m, e ≠ .received x m) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [e]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x m => exact absurd rfl (hns x m)
  | received x m => exact absurd rfl (hnr x m)
  | _ => dsimp only; rw [proj_snoc_none tr _ he, hout]; rfl

theorem probeTransmissions_snoc_none {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : e.event? = none) (hns : ∀ x m, e ≠ .sent x m) (hnr : ∀ x m, e ≠ .received x m) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [e]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x m => exact absurd rfl (hns x m)
  | received x m => exact absurd rfl (hnr x m)
  | _ => dsimp only; rw [proj_snoc_none tr _ he, hout]; rfl

theorem effectiveTransmissions_snoc_none {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : e.event? = none) (hns : ∀ x m, e ≠ .sent x m) (hnr : ∀ x m, e ≠ .received x m) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    effectiveTransmissions a (tr ++ [e]) y = effectiveTransmissions a tr y := by
  unfold effectiveTransmissions
  rw [proj_snoc_none tr e he, probeTransmissions_snoc_none a tr e he hns hnr y hout,
    transmissions_snoc_none a tr e he hns y hout]

private theorem deferredRtoOrigin_snoc_none {M : Type} (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (he : e.event? = none)
    (hnD : ∀ t y syn, e ≠ .lowerDeferred t y syn) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | received x m => cases he
  | wire ev => cases ev <;> cases he
  | lowerDeferred t y syn => exact (hnD t y syn rfl).elim
  | _ => rfl

private theorem ordinaryRtoStallSince_snoc_none {M : Type} (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (he : e.event? = none)
    (hns : ∀ x m, e ≠ .sent x m) (hnr : ∀ x m, e ≠ .received x m)
    (hnD : ∀ t y syn, e ≠ .lowerDeferred t y syn) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
  unfold ordinaryRtoStallSince
  rw [deferredRtoOrigin_snoc_none a tr e he hnD, stalledSince_snoc_none a tr e he hns hnr y hout]

theorem reached_snoc_none {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : e.event? = none) (hns : ∀ x m, e ≠ .sent x m) (hnr : ∀ x m, e ≠ .received x m)
    (hnt : ∀ t, e ≠ .timerExpired t) (hnD : ∀ t y syn, e ≠ .lowerDeferred t y syn)
    (y : UInt32) (now : Nat) (th : Threshold)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    reached a (tr ++ [e]) y now th = reached a tr y now th := by
  have origin := deferredRtoOrigin_snoc_none a tr e he hnD
  have position : earliestRtoPosition a (tr ++ [e]) = earliestRtoPosition a tr := by
    unfold earliestRtoPosition
    rw [proj_snoc_none tr e he, origin]
  have htime : retransmissionTimeouts a (tr ++ [e]) y = retransmissionTimeouts a tr y := by
    rw [retransmissionTimeouts_snoc_other a tr y e hnt hnr, position]
    by_cases hy : earliestRtoPosition a tr = some y
    · simp [hy]
    · simp [hy, retransmissionTimeouts_of_no_position a tr y hy]
  have helapsed (ms : Nat) :
      reached a (tr ++ [e]) y now (.elapsed ms) = reached a tr y now (.elapsed ms) := by
    unfold reached rtoStallSince rtoProbeSince
    rw [proj_snoc_none tr e he, probeTransmissions_snoc_none a tr e he hns hnr y hout, origin,
      ordinaryRtoStallSince_snoc_none a tr e he hns hnr hnD y hout]
  induction th with
  | count n =>
    unfold reached
    rw [effectiveTransmissions_snoc_none a tr e he hns hnr y hout]
  | elapsed ms => exact helapsed ms
  | timeouts n => simp only [reached, htime]
  | timeoutsAndElapsed n ms =>
    rw [reached_timeoutsAndElapsed, reached_timeoutsAndElapsed, helapsed]
    simp only [reached, htime]
  | both b c ihb ihc => rw [reached_both, reached_both, ihb, ihc]

private theorem reached_snoc_timeout {M : Type} (a : Agreed) (tr : List (Entry M))
    (y : UInt32) (t : Nat) (r2 : Threshold)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    reached a (tr ++ [.timerExpired t]) y t r2 = r2ReachedAtTimeout a tr y t r2 := by
  induction r2 with
  | count n =>
    unfold r2ReachedAtTimeout reached
    rw [effectiveTransmissions_snoc_none a tr (.timerExpired t) rfl
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) y hout]
  | elapsed ms => exact reached_elapsed_snoc_timeout a tr y t ms hout
  | timeouts _ | timeoutsAndElapsed _ _ => rfl
  | both b c ihb ihc => rw [reached_both, ihb, ihc]; rfl

theorem lastCall_snoc_nonUser {M α : Type} (tr : List (Entry M)) (e : Entry M)
    (hnu : ∀ t c, e ≠ .user t c) (f : UserCall → Option α) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  cases e with
  | user t c => exact absurd rfl (hnu t c)
  | _ => simp

theorem settings_read_snoc_nonUser {M : Type} (defaults : Settings) (tr : List (Entry M))
    (e : Entry M) (hnu : ∀ t c, e ≠ .user t c) :
    Settings.read defaults (tr ++ [e]) = Settings.read defaults tr := by
  rw [Settings.read_append]
  apply Settings.read_of_noSettings
  intro entry member
  simp only [List.mem_singleton] at member
  subst entry
  cases e with
  | user t c => exact (hnu t c rfl).elim
  | _ => rfl

theorem thresholds_snoc_none {M : Type} (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (e : Entry M) (he : e.event? = none) (hnu : ∀ t c, e ≠ .user t c)
    (hnD : ∀ t y syn, e ≠ .lowerDeferred t y syn) (y : UInt32) :
    thresholds cfg a (tr ++ [e]) y = thresholds cfg a tr y := by
  unfold thresholds r2Now settingsNow
  rw [proj_snoc_none tr e he, settings_read_snoc_nonUser _ tr e hnu,
    deferredRtoOrigin_snoc_none a tr e he hnD]

theorem rtoAfter_snoc_timerExpired {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (heo : (earliestRtoPosition a tr).isSome = true) :
    let st := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { st with
        rto := match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto)
        backoffs := st.backoffs + 1
        shortSyn := st.shortSyn || ((awaitingSynAck a (proj tr) ||
          (deferredRtoOrigin a tr).any (·.syn)) && decide (st.rto < 3000)) } := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  rw [proj_snoc_none tr (.timerExpired t) rfl, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte, heo]
  rfl

theorem rtoAfter_snoc_neutral {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (he : e.event? = none)
    (hn1 : ∀ t r, e ≠ .rtt t r) (hn2 : ∀ t, e ≠ .rttCleared t) (hn3 : ∀ t, e ≠ .timerExpired t) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  cases e with
  | rtt t r => exact absurd rfl (hn1 t r)
  | rttCleared t => exact absurd rfl (hn2 t)
  | timerExpired t => exact absurd rfl (hn3 t)
  | _ =>
    dsimp only
    rw [proj_snoc_none tr _ he, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## `ValidTraceUntimed` on `p ++ [.closed t .timeout]` -/

theorem validTraceUntimed_snoc_closed_timeout {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (hntw : timeWait a p = false) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t .timeout]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t .timeout) hTimes ht
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.closed t .timeout]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t .timeout t0
    rw [hfn]; exact h1
  · intro hne_syns
    rw [ourSyns_snoc_closed] at hne_syns
    exact hIsn hne_syns
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t .timeout]).take n = p ++ [Event.closed t .timeout] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hAckCnt.2 pe h
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl
    · exact hEvs pe h
    · refine ⟨agreedOk_snoc_closed net.version (cfgOf secret).rcvShiftWanted p t .timeout a hAg,
        hne, fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h _ => absurd h (by simp [hnla]),
        fun h _ => absurd h (by simp [hntw]),
        hntw⟩

/-! ## Unified tick suffix classification and core preservation theorem -/

inductive TickKind where
  | userTimeoutClose
  | r2Close
  | rtoOnly
  | rtoR1Off
  | rtoR1On
deriving DecidableEq

def TickKind.suffix (M : Type) (t : Nat) : TickKind → List (Entry M)
  | .userTimeoutClose => [.wire (.closed t .timeout), .report t .userTimeout]
  | .r2Close => [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]
  | .rtoOnly => [.timerExpired t]
  | .rtoR1Off => [.timerExpired t, .negativeAdvice t]
  | .rtoR1On => [.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]

private theorem tickKind_suffix_head {M : Type} (t : Nat) (k : TickKind) :
    ∃ e0 tail, k.suffix M t = e0 :: tail ∧ e0.isReaction = false := by
  cases k <;> exact ⟨_, _, rfl, rfl⟩

private theorem tickKind_forall_mem {M : Type} {t : Nat} {k : TickKind} {P : Entry M → Prop}
    (h1 : P (.wire (.closed t .timeout))) (h2 : P (.report t .userTimeout))
    (h3 : P (.timerExpired t)) (h4 : P (.report t .aborted))
    (h5 : P (.negativeAdvice t)) (h6 : P (.report t .excessiveRetransmission)) :
    ∀ e ∈ k.suffix M t, P e := by
  intro e he
  cases k <;> simp only [TickKind.suffix, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl; exact h1; exact h2
  · rcases he with rfl | rfl | rfl; exact h3; exact h1; exact h4
  · rcases he with rfl; exact h3
  · rcases he with rfl | rfl; exact h3; exact h5
  · rcases he with rfl | rfl | rfl; exact h3; exact h5; exact h6

private theorem tickKind_mem_time {M : Type} {t : Nat} {k : TickKind} {e : Entry M}
    (he : e ∈ k.suffix M t) : e.time = t :=
  tickKind_forall_mem (P := fun x => x.time = t) rfl rfl rfl rfl rfl rfl e he

private theorem tickKind_not_mem_misc {M : Type} (t : Nat) (k : TickKind) :
    (∀ x m, Entry.sent x m ∉ k.suffix M t) ∧
    (∀ x m, Entry.received x m ∉ k.suffix M t) ∧
    (∀ ti c, Entry.user ti c ∉ k.suffix M t) ∧
    (∀ ti c er, Entry.refused ti c er ∉ k.suffix M t) ∧
    (∀ ti ie, Entry.icmp ti ie ∉ k.suffix M t) ∧
    (∀ ti y, Entry.lossDetected ti y ∉ k.suffix M t) ∧
    (∀ ti cv, Entry.congestion ti cv ∉ k.suffix M t) ∧
    (∀ ti r, Entry.rtt ti r ∉ k.suffix M t) ∧
    (∀ ti, Entry.rttCleared ti ∉ k.suffix M t) ∧
    (∀ ti, Entry.wire (.cwndReduced ti) ∉ k.suffix M t) ∧
    (∀ ti cl, cl ≠ .timeout → Entry.wire (.closed ti cl) ∉ k.suffix M t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases k <;> simp [TickKind.suffix] <;> try (intro _ _ hne _; exact hne)

private theorem tickKind_proj {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind) :
    proj (tr ++ k.suffix M t) =
      match k with
      | .userTimeoutClose | .r2Close => proj tr ++ [.closed t .timeout]
      | .rtoOnly | .rtoR1Off | .rtoR1On => proj tr := by
  cases k <;> simp [TickKind.suffix, proj, List.filterMap_append, Entry.event?, List.filterMap]

private theorem endpointTraceUntimed_and_noPending_tick
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat) (kind : TickKind)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hnab : (kind = .userTimeoutClose ∨ kind = .r2Close) → tr.any Entry.abortCall = false)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ kind.suffix M t)))
    (hut_close : kind = .userTimeoutClose →
      probesAnswered a (proj tr) = false ∧
      ∃ ms y f, userTimeoutNow tr = some ms ∧ earliestOutstanding a (proj tr) = some y ∧
        stalledSince a tr y = some f ∧ f + ms ≤ t)
    (hr2_close : kind = .r2Close →
      userTimeoutExpiredAt a tr t = false ∧
      probesAnswered a (proj tr) = false ∧
      ∃ y r2, earliestOutstanding a (proj tr) = some y ∧
        (thresholds cfg a tr y).2 = some r2 ∧ r2ReachedAtTimeout a tr y t r2 = true ∧
        (awaitingSynAck a (proj tr) = true → ∀ f, ordinaryRtoStallSince a tr y = some f → f + 180000 ≤ t))
    (hrto_live : (kind = .rtoOnly ∨ kind = .rtoR1Off ∨ kind = .rtoR1On) →
      userTimeoutExpiredAt a tr t = false ∧
      (∀ y, earliestRtoPosition a tr = some y →
        ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
        probesAnswered a (proj tr) = true))
    (hr1_on : kind = .rtoR1On →
      ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        reached a (tr ++ [.timerExpired t]) y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ kind.suffix M t) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ kind.suffix M t) reopened := by
  let suf := kind.suffix M t
  let tr' := tr ++ suf
  obtain ⟨e0, tail, hsuf_eq, hnr0⟩ := tickKind_suffix_head (M := M) t kind
  have hmisc := tickKind_not_mem_misc (M := M) t kind
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    dsimp only [tr', suf]; rw [tickKind_proj]
    cases kind <;> simp [txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    dsimp only [tr', suf]; rw [tickKind_proj]
    cases kind <;> simp [rxs_snoc_closed]
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr' j = reactionEnd tr j := fun j hj => by
    dsimp only [tr', suf]; rw [hsuf_eq]
    exact reactionEnd_append_nonReaction tr e0 tail hnr0 hj
  have hrto_re_eq : ∀ j, j < tr.length → rtoAtReaction cfg.rto a tr' j = rtoAtReaction cfg.rto a tr j := fun j hj => by
    dsimp only [tr', suf]; rw [hsuf_eq]
    exact rtoAtReaction_append_nonReaction cfg.rto a tr e0 tail hnr0 hj
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hno_cong := congestionNow_none_of_not_established hCongRec hnest
  have htriv_suf : ∀ {P : List (Entry M) × Entry M → Prop},
      (∀ pe ∈ prefixes tr, P pe) →
      (∀ pre, P (pre, .wire (.closed t .timeout))) →
      (∀ pre, P (pre, .report t .userTimeout)) →
      (∀ pre, P (pre, .timerExpired t)) →
      (∀ pre, P (pre, .report t .aborted)) →
      (∀ pre, P (pre, .negativeAdvice t)) →
      (∀ pre, P (pre, .report t .excessiveRetransmission)) →
      ∀ pe ∈ prefixes (tr ++ suf), P pe := fun {P} hxs h1 h2 h3 h4 h5 h6 =>
    forall_prefixes_append hxs (fun pe hpe => by
      have hmem : pe.2 ∈ suf := by
        have : ∀ (pre xs : List (Entry M)) q, q ∈ prefixesAux pre xs → q.2 ∈ xs := by
          intro pre xs
          induction xs generalizing pre with
          | nil => intro q hq; cases hq
          | cons a rest ih =>
            intro q hq
            simp only [prefixesAux, List.mem_cons] at hq
            rcases hq with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih _ _ h)
        exact this [] suf pe hpe
      exact tickKind_forall_mem (P := fun e => P (tr ++ pe.1, e))
        (h1 _) (h2 _) (h3 _) (h4 _) (h5 _) (h6 _) pe.2 hmem)
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hShape x h
      · exact tickKind_forall_mem (P := fun e => match e with
          | .wire (.sent _) => False | .wire (.received _) => False | _ => True)
          trivial trivial trivial trivial trivial trivial x h
    -- EntryTimesOk
    · intro i j hij x y hx hy
      by_cases hjlt : j < tr.length
      · rw [getElem?_append_lt (by omega)] at hx
        rw [getElem?_append_lt hjlt] at hy
        exact hTimes i j hij x y hx hy
      · rw [List.getElem?_append_right (by omega)] at hy
        have hy_t : y.time = t := tickKind_mem_time (List.mem_of_getElem? hy)
        rw [hy_t]
        by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hx
          exact ht x (List.mem_of_getElem? hx)
        · rw [List.getElem?_append_right (by omega)] at hx
          rw [tickKind_mem_time (List.mem_of_getElem? hx)]
    -- RttClearOk
    · exact htriv_suf hRttClear
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- RetransmitTimingOk
    · exact htriv_suf hRetxTim
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- TimeoutResendOk
    · intro i j t0 hij hi hne
      dsimp only
      intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hne hsack
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hlt
      rw [take_append_le tr suf (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_append_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.2.1 tk r)
      rw [getElem?_append_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_append_le tr suf (by omega)],
        by rwa [take_append_le tr suf (by omega)],
        by rwa [take_append_le tr suf (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · left
        exact ⟨i, s, n, hij, by rwa [getElem?_append_lt (by omega)],
          by rwa [take_append_le tr suf (by omega)],
          by rwa [take_append_le tr suf (by omega)], hr,
          by rwa [take_append_le tr suf (by omega)]⟩
      · right
        exact ⟨by rwa [take_append_le tr suf (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss
      rw [take_append_le tr suf (by omega)] at honce
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
    -- R1Ok
    · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss1
      rw [take_append_le tr suf (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_append_lt (by omega)])
            (by rwa [take_append_le tr suf (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_append_lt (by omega)]⟩, fun hron => ?_⟩
      rw [take_append_le tr suf (by omega)] at hron
      obtain ⟨k2, t2, hsame, hreach2, hk2⟩ := hrep hron
      have hk2_lt : k2 < j := hsame.elim (·.1) (·.1)
      exact ⟨k2, t2, sameR1Stall_of_take_eq a tr (tr ++ suf) y k2 j
        (take_append_le tr suf (Nat.le_of_lt hjlt)).symm hsame,
        by rwa [take_append_le tr suf (by omega)], by rwa [getElem?_append_lt (by omega)]⟩
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi hi1' y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 z n)
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
          have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
          obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
          rcases hk with hk | ⟨hph, hpo, hk⟩
          · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], Or.inl (by rwa [getElem?_append_lt hklt])⟩
          · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)],
              Or.inr ⟨by rwa [take_append_le tr suf (by omega)],
                by rwa [take_append_le tr suf (by omega)],
                by rwa [getElem?_append_lt hklt]⟩⟩
        · rw [List.getElem?_append_right (by omega)] at hi
          cases kind with
          | userTimeoutClose =>
            have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
          | r2Close =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · omega
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
                · have h2 : i - tr.length = 2 := by omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            exact ⟨tr.length + 1, t, inResponse_next tr' tr.length,
              Or.inl (by simp [tr', suf, TickKind.suffix, List.getElem?_append_right])⟩
          | rtoOnly | rtoR1Off | rtoR1On =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              by_cases h0 : i - tr.length = 0
              · omega
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
                · have h2 : i - tr.length = 2 := by
                    simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen; omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
              Entry.timerExpired.injEq] at hi
            subst ti
            rw [take_append_le tr suf (Nat.le_refl _), List.take_length] at heo hr2 hreach hpa
            have hpa_t := (hrto_live (by simp)).2 y heo r2 hr2 hreach
            rw [hpa_t] at hpa; cases hpa
    -- TimeoutCloseOk
    · intro i ti c hc hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)]
        rcases hTimClose i ti c hc hi with
          ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
        · have hjlt : j < i := lt_of_inResponse hir
          left
          refine ⟨j, te, y, r2, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], ?_⟩
          rw [take_append_le tr suf (by omega)]
          exact ⟨hpa, heo, hr2, hreach, hsyn⟩
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | userTimeoutClose =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · omega
            · have h1 : i - tr.length = 1 := by omega
              rw [h1] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
            Entry.wire.injEq, Event.closed.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
          exact Or.inr (Or.inl ⟨rfl, hut_close rfl⟩)
        | r2Close =>
          have hidx : i = tr.length + 1 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · omega
              · have h2 : i - tr.length = 2 := by omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          have hti : ti = t := by
            rw [show tr.length + 1 - tr.length = 1 by omega] at hi
            simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            exact hi.1.symm
          subst ti
          obtain ⟨-, hpa, y, r2, heo, hr2, hreach, hsyn⟩ := hr2_close rfl
          have hout := outstanding_of_earliestOutstanding heo
          have htk : tr'.take (tr.length + 1) = tr ++ [.timerExpired t] := by
            dsimp only [tr', suf, TickKind.suffix]
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp
          left
          refine ⟨tr.length, t, y, r2, inResponse_next tr' tr.length,
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right], ?_⟩
          rw [htk]; dsimp only
          have timerNotLower : ∀ t' y' syn, (Entry.timerExpired (Message := M) t) ≠
              .lowerDeferred t' y' syn := fun _ _ _ h => by cases h
          have synClock := ordinaryRtoStallSince_snoc_none a tr (.timerExpired t) rfl
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) timerNotLower y hout
          rw [proj_snoc_none tr (.timerExpired t) rfl, earliestRtoPosition_snoc_timer,
            thresholds_snoc_none cfg a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
              timerNotLower y,
            reached_snoc_timeout a tr y t r2 hout, synClock]
          exact ⟨hpa, by simp [earliestRtoPosition, heo], hr2, hreach, hsyn⟩
        | rtoOnly | rtoR1Off | rtoR1On =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
    -- KeepAliveOk
    · exact htriv_suf hKeepAlive
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- CongestionRecordsOk
    · refine ⟨htriv_suf hCongRec.1
          (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial),
        fun i ti hi hest hcs heo hprobe j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hcs heo hprobe
        rw [take_append_le tr suf (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo hprobe j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)], hcwnd,
          fun hnr => by
            rw [take_append_le tr suf (by omega)] at hnr ⊢
            exact hss2 hnr⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hacks hrec hlep hpc
        rw [take_append_le tr suf (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi
        rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hpc hss
        rw [take_append_le tr suf (by omega : i + 1 ≤ tr.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
      have hre_j := hre_eq j hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_j, maxSmssInRange_append_lt tr suf hhi_lt]
      rw [List.length_append]
      rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
    -- CwndBoundOk
    · exact htriv_suf hCwndBnd
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- EceTimerOk
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hmay hred hcv
        rw [take_append_le tr suf (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)],
          by rwa [hrto_re_eq i hilt]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        rw [take_append_le tr suf (by omega), hno_cong i] at hcv
        cases hcv
    -- EcnResponseOk
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hest hmay hcv hred
      rw [take_append_le tr suf (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_append_lt (by omega)],
        by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hcv hrec hect
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hect hflight hprobe
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect hflight hprobe j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 s n)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hest hmay hect hcv hred
        rw [take_append_le tr suf (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_append_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.1 ti)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_append_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_append_lt (by omega)],
            by rwa [take_append_le tr suf (by omega)], hlt, by rwa [take_append_le tr suf (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_append_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_append_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_append_lt (by omega)], h1, h2,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i x m hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]; exact hk⟩
      · have hne_to : cl ≠ .timeout := by rcases hfin with rfl | rfl <;> intro h <;> cases h
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti cl hne_to)
        rw [getElem?_append_lt hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- UrgentReportOk
    · intro i x m hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
    -- SendUrgentOk
    · exact htriv_suf hSendUrg
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- WindowUpdateBackedOk
    · intro i x m hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 x m)
      have hjlt : j < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hba hwu hall ⊢
      rw [take_append_le tr suf (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_append_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact htriv_suf hUserState
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.1 ti ci)
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hs x m h
            · exact absurd h (hmisc.1 x m)
          · rw [List.mem_append] at hx
            rcases hx with h | h
            · exact hr x m h
            · exact absurd h (hmisc.2.1 x m)
        · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
          rw [getElem?_append_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_append_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_append_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_append_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
        have hilt : i < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_append_lt (by omega)]⟩
    -- PushOk
    · intro hnf
      exact htriv_suf (hPush hnf)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- IcmpOk and IcmpPathMtuOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie' hi _ => ?_⟩, ?_⟩
      · have hilt : i < tr.length := lt_of_getElem?_append_not_mem hi (by
          cases kind <;> simp [suf, TickKind.suffix])
        rw [getElem?_append_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti ie')
        rw [getElem?_append_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_append_le tr suf (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie' hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie' hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_append_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_append_not_mem hk (hmisc.1 x m)
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_append_lt hklt] at hk
            rw [take_append_le tr suf (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_append_not_mem hk
              (hmisc.2.2.2.2.2.2.2.2.2.2 tk .abort (by intro h; cases h))
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_append_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_append_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie' hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hIcmpPmtu.append_neutral suf
        · intro i ti error entry
          exact hmisc.2.2.2.2.1 ti error (List.mem_of_getElem? entry)
        · intro i ti lim entry
          have member := List.mem_of_getElem? entry
          cases kind <;> simp [suf, TickKind.suffix] at member
    -- IpFieldsOk
    · exact htriv_suf hIpFields
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
      · exact TcpLayerTopHandshakeReclaim.property_append_of_snoc (P := fun q => RecoveryRoundOk a q cfg.rto) hLossRec.2.1
          (fun _ e member prior => recoveryRoundOk_snoc_nonSend prior ((fun x m eq => hmisc.1 x m (eq ▸ member))))
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        have hklt := lt_of_getElem?_append_not_mem hk (hmisc.2.2.2.2.2.2.1 tk cv)
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hklt] at hk
        rw [take_append_le tr suf (by omega)] at hrep
        rw [take_append_le tr suf (by omega)] at hcub hpc
        rw [hre_eq i hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_append_lt (by omega)])
          cases e' with
          | lossDetected _ _ | timerExpired _ => exact hm
          | congestion _ c' =>
            intro hre pc' hpc'
            rw [← hre_eq i hilt] at hre
            exact hm hre pc' (by rwa [take_append_le tr suf (by omega)])
          | _ => trivial
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x' m')
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
        have hi'lt : i' < tr.length := by omega
        rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hi'lt] at hi'; rw [getElem?_append_lt hjlt] at hj
        rw [take_append_le tr suf (by omega)] at hrep
        rw [take_append_le tr suf (by omega)] at hss
        rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
        have hre_j := hre_eq j hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_j] at hmid ⊢
        rw [maxSmssInRange_append_lt tr suf hhi_lt, List.length_append]
        rw [range_filter_append_false (fun k hk1 _ => by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_append_lt (by omega)])
          cases e' with
          | lossDetected _ _ | timerExpired _ => exact hm
          | congestion _ c' =>
            intro hre pc' hpc'
            rw [← hre_eq i hilt] at hre
            exact hm hre pc' (by rwa [take_append_le tr suf (by omega)])
          | _ => trivial
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.1 s n)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hss hep hmin
        rw [List.length_append]
        rw [range_filter_append_false (fun k hk1 _ => by
          have : tr'[k]? = suf[k - tr.length]? := List.getElem?_append_right hk1
          dsimp only [tr'] at this ⊢; rw [this]
          cases hs : suf[k - tr.length]? with
          | none => simp
          | some e =>
            cases e with
            | sent x0 m0 => exact absurd (List.mem_of_getElem? hs) (hmisc.1 x0 m0)
            | _ => simp)]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_append_lt hklt, take_append_le tr suf (by omega)]
    -- LocalAddressOk
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_append_lt hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_append_lt hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro x m hx
      rw [List.mem_append] at hx
      rcases hx with h | h
      · exact hRetRoute x m h
      · exact absurd h (hmisc.2.1 x m)
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact htriv_suf hSendData
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hSendAfter
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hFinAfter
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · apply forall_prefixes_append hAbortCall
      intro pe hpe hab
      cases kind with
      | userTimeoutClose =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl
        · rw [List.append_nil, hnab (Or.inl rfl)] at hab; cases hab
        · trivial
      | r2Close =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl
        · trivial
        · rw [List.any_append, hnab (Or.inr rfl)] at hab; simp [Entry.abortCall] at hab
        · trivial
      | rtoOnly =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl; trivial
      | rtoR1Off =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl <;> trivial
      | rtoR1On =>
        simp only [suf, TickKind.suffix, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
        rcases hpe with rfl | rfl | rfl <;> trivial
    · exact htriv_suf hRecvData
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_append_not_mem hi
        (hmisc.2.2.2.2.2.2.2.2.2.2 ti .abort (by intro h; cases h))
      rw [getElem?_append_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie', hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_append_lt (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_append_lt (by omega)], hrec,
          by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie', by rwa [getElem?_append_lt (by omega)], hhard,
          by rwa [take_append_le tr suf (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append_lt (by omega)],
          by rwa [take_append_le tr suf (by omega), take_append_le tr suf (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_append_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_append_lt (by omega)],
          by rwa [take_append_le tr suf (by omega)]⟩))))
    -- RefusedOk
    · exact htriv_suf hRefused
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_append_not_mem hi
          (hmisc.2.2.2.2.2.2.2.2.2.2 ti .userClose (by intro h; cases h))
        rw [getElem?_append_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
      · have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.1 ti .close)
        rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact htriv_suf hLossDet
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    · exact htriv_suf hSynReq
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (by omega)] at hexp
          have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt],
              fun j hij hjk x m => by rw [getElem?_append_lt (by omega)]; exact hns j hij hjk x m⟩
          · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
            have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
            exact ⟨k, tk, by rwa [inResponse_append_le tr suf (by omega)], by rwa [getElem?_append_lt hklt]⟩
        · rw [List.getElem?_append_right (by omega)] at hi
          cases kind with
          | userTimeoutClose =>
            have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
          | r2Close =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · omega
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
                · have h2 : i - tr.length = 2 := by omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
              Entry.timerExpired.injEq] at hi
            subst ti
            rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hr2_close rfl).1] at hexp
            cases hexp
          | rtoOnly | rtoR1Off | rtoR1On =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              by_cases h0 : i - tr.length = 0
              · omega
              · by_cases h1 : i - tr.length = 1
                · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
                · have h2 : i - tr.length = 2 := by
                    simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen; omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
              Entry.timerExpired.injEq] at hi
            subst ti
            rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hrto_live (by simp)).1] at hexp
            cases hexp
      · by_cases hilt : i < tr.length
        · rw [getElem?_append_lt hilt] at hi
          rw [take_append_le tr suf (by omega)] at hexp
          obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
          rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
          · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
          · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
              by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [inResponse_append_le tr suf (by omega)]⟩
        · rw [List.getElem?_append_right (by omega)] at hi
          cases kind with
          | userTimeoutClose =>
            have hidx : i = tr.length := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · omega
              · have h1 : i - tr.length = 1 := by omega
                rw [h1] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            exact ⟨tr.length + 1, t,
              by simp [tr', suf, TickKind.suffix, List.getElem?_append_right],
              Or.inl (inResponse_next tr' tr.length)⟩
          | r2Close =>
            have hidx : i = tr.length + 1 := by
              have hlen := (List.getElem?_eq_some_iff.mp hi).1
              simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
              by_cases h0 : i - tr.length = 0
              · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
              · by_cases h1 : i - tr.length = 1
                · omega
                · have h2 : i - tr.length = 2 := by omega
                  rw [h2] at hi; simp [suf, TickKind.suffix] at hi
            subst hidx
            have hti : ti = t := by
              rw [show tr.length + 1 - tr.length = 1 by omega] at hi
              simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
              exact hi.1.symm
            subst ti
            have htk : tr'.take (tr.length + 1) = tr ++ [.timerExpired t] := by
              dsimp only [tr', suf, TickKind.suffix]
              rw [List.take_append, List.take_of_length_le (by omega)]
              simp
            rw [htk] at hexp
            have hut_eq : userTimeoutNow (tr ++ [.timerExpired t]) = userTimeoutNow tr := by
              unfold userTimeoutNow
              rw [settings_read_snoc_nonUser {} tr (.timerExpired t) (fun _ _ h => nomatch h)]
            have hutf := (hr2_close rfl).1
            unfold userTimeoutExpiredAt at hexp hutf
            rw [proj_snoc_none tr (.timerExpired t) rfl, hut_eq] at hexp
            cases hms : userTimeoutNow tr with
            | none => simp [hms] at hexp
            | some ms =>
              cases heo : earliestOutstanding a (proj tr) with
              | none => simp [hms, heo] at hexp
              | some y =>
                have hout := outstanding_of_earliestOutstanding heo
                rw [hms, heo] at hexp hutf
                dsimp only at hexp hutf
                rw [stalledSince_snoc_none a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
                  (fun _ _ h => by cases h) y hout] at hexp
                rw [hutf] at hexp; cases hexp
          | rtoOnly | rtoR1Off | rtoR1On =>
            have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
    -- ReportSoundOk
    · intro i ti r hi
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
            by rwa [take_append_le tr suf (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          exact ⟨j, x, m, hji, by rwa [hre_eq j (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact,
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            uOff, by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie', hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie', by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], h1, h2, h3, h4,
            by rwa [take_append_le tr suf (by omega)]⟩
        | excessiveRetransmission =>
          rw [take_append_le tr suf (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_append_le tr suf (by omega)],
              by rwa [getElem?_append_lt (by omega)], by rwa [take_append_le tr suf (by omega)]⟩
        | abandoned n =>
          obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [getElem?_append_lt (by omega)], hact, hrstq,
            by rwa [take_append_le tr suf (by omega)],
            by rwa [take_append_le tr suf (by omega)]⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | userTimeoutClose =>
          have hidx : i = tr.length + 1 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · omega
          subst hidx
          rw [show tr.length + 1 - tr.length = 1 by omega] at hi
          simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨hpa, ms, y, f, hms, heo, hst, hle⟩ := hut_close rfl
          refine Or.inr ⟨tr.length, t, inResponse_next tr' tr.length,
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right], ?_⟩
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length]
          unfold userTimeoutExpiredAt
          simp [hpa, hms, heo, hst, hle]
        | r2Close =>
          have hidx : i = tr.length + 2 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · omega
          subst hidx
          rw [show tr.length + 2 - tr.length = 2 by omega] at hi
          simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact Or.inr (Or.inr (Or.inl ⟨tr.length + 1, t, inResponse_next tr' (tr.length + 1),
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right]⟩))
        | rtoOnly | rtoR1Off =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
        | rtoR1On =>
          have hidx : i = tr.length + 2 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · omega
          subst hidx
          rw [show tr.length + 2 - tr.length = 2 by omega] at hi
          simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.report.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨y, hout, hreach, hpa⟩ := hr1_on rfl
          have htk : tr'.take (tr.length + 2) = (tr ++ [.timerExpired t]) ++ [.negativeAdvice t] := by
            dsimp only [tr', suf, TickKind.suffix]
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp [List.append_assoc]
          refine ⟨y, ?_, ?_, ?_⟩
          · rw [htk, proj_snoc_none _ (.negativeAdvice t) rfl, proj_snoc_none _ (.timerExpired t) rfl]
            exact Or.inl hout
          · rw [htk]
            have hout1 : outstanding (sndState a (proj (tr ++ [.timerExpired t]))) y = true := by
              rw [proj_snoc_none tr (.timerExpired t) rfl]; exact hout
            rw [thresholds_snoc_none cfg a _ (.negativeAdvice t) rfl (fun _ _ h => by cases h)
                (fun _ _ _ h => by cases h) y,
              thresholds_snoc_none cfg a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
                (fun _ _ _ h => by cases h) y,
              reached_snoc_none a _ (.negativeAdvice t) rfl (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) (fun _ h => by cases h)
                (fun _ _ _ h => by cases h) y t _ hout1]
            exact hreach
          · rw [htk, proj_snoc_none _ (.negativeAdvice t) rfl, proj_snoc_none _ (.timerExpired t) rfl]
            exact hpa
    · exact timestampOfferOk_append
        (fun e member => ⟨fun x m same => (hmisc.1 x m (same ▸ member)).elim,
          fun x m same => hmisc.2.1 x m (same ▸ member)⟩) hTsOffer
    · exact TcpLayerTopHandshakeReclaim.property_append_of_snoc hChallenge
        (fun _ e member prior => ChallengeThrottleOk.snoc_nonReceive prior ((fun x m eq => hmisc.2.1 x m (eq ▸ member))))
    · exact TcpLayerTopHandshakeReclaim.property_append_of_snoc (P := fun q => IsnClockDrivenOk net (cfgOf secret) a q reopened) hIsn
        (fun _ e member prior => IsnClockDrivenOk.snoc_nonSend prior ((fun x m eq => hmisc.1 x m (eq ▸ member))))
  -- NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. reset recv
    · intro i x m hi hact
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      have := hNoReset i x m hi hact
      simp only [tr', List.length_append]; omega
    -- 2. closed finished/timeWaitDone
    · intro i ti cl hi hfin
      have hne_to : cl ≠ .timeout := by rcases hfin with rfl | rfl <;> intro h <;> cases h
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.2.2.2.2.2 ti cl hne_to)
      rw [getElem?_append_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin
      simp only [tr', List.length_append]; omega
    -- 3. urgent
    · intro i x m hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hn⟩
    -- 4. icmp
    · intro i ti ie' hi hsoft hinf hron
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.1 ti ie')
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hinf hron
      have := hNoIcmp i ti ie' hi hsoft hinf hron
      simp only [tr', List.length_append]; omega
    -- 5. user close
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.1 ti .close)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    -- 6. R2 timerExpired
    · intro i ti hi y heo r2 hr2 hreach hpa
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at heo hr2 hreach hpa
        have := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        simp only [tr', List.length_append]; omega
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | userTimeoutClose =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
        | r2Close =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · omega
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · have h2 : i - tr.length = 2 := by omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          simp [tr', suf, TickKind.suffix]
        | rtoOnly | rtoR1Off | rtoR1On =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            by_cases h0 : i - tr.length = 0
            · omega
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · have h2 : i - tr.length = 2 := by
                  simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen; omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
            Entry.timerExpired.injEq] at hi
          subst ti
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length] at heo hr2 hreach hpa
          have hpa_t := (hrto_live (by simp)).2 y heo r2 hr2 hreach
          rw [hpa_t] at hpa; cases hpa
    -- 7. lossDetected 1
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
    -- 8. repairs
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.1 x m)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hle⟩
    -- 9. lossDetected 2
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_append_not_mem hi (hmisc.2.2.2.2.2.1 ti y)
      rw [getElem?_append_lt hilt] at hi
      rw [take_append_le tr suf (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_eq i hilt], by rwa [getElem?_append_lt hklt], hpc, h1, h2, h3, h4⟩
    -- 10. RTT per RTT
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_append_not_mem hj (hmisc.2.1 x m)
      have hilt : i < tr.length := by omega
      rw [getElem?_append_lt hilt] at hi; rw [getElem?_append_lt hjlt] at hj
      rw [take_append_le tr suf (by omega)] at hss
      rw [take_append_le tr suf (by omega)] at honce
      rw [take_append_le tr suf (by omega), take_append_le tr suf (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr suf i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [hre_eq j hjlt], tk, r, by rwa [getElem?_append_lt hklt]⟩
    -- 11. userTimeout timerExpired
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        have := hNoUtExp i ti hi hexp
        simp only [tr', List.length_append]; omega
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | userTimeoutClose =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm
        | r2Close =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · omega
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · have h2 : i - tr.length = 2 := by omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
            Entry.timerExpired.injEq] at hi
          subst ti
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hr2_close rfl).1] at hexp
          cases hexp
        | rtoOnly | rtoR1Off | rtoR1On =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            by_cases h0 : i - tr.length = 0
            · omega
            · by_cases h1 : i - tr.length = 1
              · rw [h1] at hi; simp [suf, TickKind.suffix] at hi
              · have h2 : i - tr.length = 2 := by
                  simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen; omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          simp only [Nat.sub_self, suf, TickKind.suffix, List.getElem?_cons_zero, Option.some.injEq,
            Entry.timerExpired.injEq] at hi
          subst ti
          rw [take_append_le tr suf (Nat.le_refl _), List.take_length, (hrto_live (by simp)).1] at hexp
          cases hexp
    -- 12. userTimeout closed
    · intro i ti hi hexp
      by_cases hilt : i < tr.length
      · rw [getElem?_append_lt hilt] at hi
        rw [take_append_le tr suf (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_append_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_le tr suf (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_append_lt (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)],
            by rwa [inResponse_append_le tr suf (by omega)]⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        cases kind with
        | userTimeoutClose =>
          have hidx : i = tr.length := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · omega
            · have h1 : i - tr.length = 1 := by omega
              rw [h1] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          exact ⟨tr.length + 1, t,
            by simp [tr', suf, TickKind.suffix, List.getElem?_append_right],
            Or.inl (inResponse_next tr' tr.length)⟩
        | r2Close =>
          have hidx : i = tr.length + 1 := by
            have hlen := (List.getElem?_eq_some_iff.mp hi).1
            simp only [suf, TickKind.suffix, List.length_cons, List.length_nil] at hlen
            by_cases h0 : i - tr.length = 0
            · rw [h0] at hi; simp [suf, TickKind.suffix] at hi
            · by_cases h1 : i - tr.length = 1
              · omega
              · have h2 : i - tr.length = 2 := by omega
                rw [h2] at hi; simp [suf, TickKind.suffix] at hi
          subst hidx
          have hti : ti = t := by
            rw [show tr.length + 1 - tr.length = 1 by omega] at hi
            simp only [suf, TickKind.suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
            exact hi.1.symm
          subst ti
          have htk : tr'.take (tr.length + 1) = tr ++ [.timerExpired t] := by
            dsimp only [tr', suf, TickKind.suffix]
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp
          rw [htk] at hexp
          have hut_eq : userTimeoutNow (tr ++ [.timerExpired t]) = userTimeoutNow tr := by
            unfold userTimeoutNow
            rw [settings_read_snoc_nonUser {} tr (.timerExpired t) (fun _ _ h => nomatch h)]
          have hutf := (hr2_close rfl).1
          unfold userTimeoutExpiredAt at hexp hutf
          rw [proj_snoc_none tr (.timerExpired t) rfl, hut_eq] at hexp
          cases hms : userTimeoutNow tr with
          | none => simp [hms] at hexp
          | some ms =>
            cases heo : earliestOutstanding a (proj tr) with
            | none => simp [hms, heo] at hexp
            | some y =>
              have hout := outstanding_of_earliestOutstanding heo
              rw [hms, heo] at hexp hutf
              dsimp only at hexp hutf
              rw [stalledSince_snoc_none a tr (.timerExpired t) rfl (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) y hout] at hexp
              rw [hutf] at hexp; cases hexp
        | rtoOnly | rtoR1Off | rtoR1On =>
          have hm := List.mem_of_getElem? hi; simp [suf, TickKind.suffix] at hm

/-! ## Public tick trace preservation theorems -/

theorem endpointTraceUntimed_tick_userTimeoutClose
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hpa : probesAnswered a (proj tr) = false)
    (ms : Nat) (y : UInt32) (f : Nat)
    (hms : userTimeoutNow tr = some ms)
    (heo : earliestOutstanding a (proj tr) = some y)
    (hst : stalledSince a tr y = some f)
    (hle : f + ms ≤ t) :
    let tr' : List (Entry M) := tr ++ [.wire (.closed t .timeout), .report t .userTimeout]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened ∧
    NoPendingEndpointObligations cfg a tr' reopened ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ TickKind.userTimeoutClose.suffix M t)) := by
    rw [tickKind_proj]
    exact validTraceUntimed_snoc_closed_timeout cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst hnpab hnla hntw
  have hpair := endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .userTimeoutClose htr hno ht hnest (fun _ => hnab) hvalid'
    (fun _ => ⟨hpa, ms, y, f, hms, heo, hst, hle⟩)
    (fun h => by cases h) (fun h => by rcases h with h | h | h <;> cases h) (fun h => by cases h)
  have hproj : proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout]) =
      proj tr ++ [.closed t .timeout] := tickKind_proj tr t .userTimeoutClose
  have hend : ended (proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout])) = true := by
    rw [hproj]; exact ended_snoc_closed _ _ _
  have howed : owedReplies a (proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout])) = [] := by
    rw [hproj]; exact owedReplies_snoc_closed _ _ _ _
  have hpab : pendingAbort a (proj (tr ++ [.wire (.closed t .timeout), .report t .userTimeout])) = false := by
    rw [hproj]; exact pendingAbort_snoc_closed _ _ _ _
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

theorem endpointTraceUntimed_tick_r2Close
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hnla : lastAck a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hpa : probesAnswered a (proj tr) = false)
    (y : UInt32) (r2 : Threshold)
    (heo : earliestOutstanding a (proj tr) = some y)
    (hr2 : (thresholds cfg a tr y).2 = some r2)
    (hreach : r2ReachedAtTimeout a tr y t r2 = true)
    (hsyn : awaitingSynAck a (proj tr) = true → ∀ f, ordinaryRtoStallSince a tr y = some f → f + 180000 ≤ t) :
    let tr' : List (Entry M) := tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened ∧
    NoPendingEndpointObligations cfg a tr' reopened ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ TickKind.r2Close.suffix M t)) := by
    rw [tickKind_proj]
    exact validTraceUntimed_snoc_closed_timeout cfgOf secret net tolPpm a (proj tr) t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht) hne hnrst hnpab hnla hntw
  have hpair := endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .r2Close htr hno ht hnest (fun _ => hnab) hvalid'
    (fun h => by cases h) (fun _ => ⟨hutf, hpa, y, r2, heo, hr2, hreach, hsyn⟩)
    (fun h => by rcases h with h | h | h <;> cases h) (fun h => by cases h)
  have hproj : proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]) =
      proj tr ++ [.closed t .timeout] := tickKind_proj tr t .r2Close
  have hend : ended (proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted])) = true := by
    rw [hproj]; exact ended_snoc_closed _ _ _
  have howed : owedReplies a (proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted])) = [] := by
    rw [hproj]; exact owedReplies_snoc_closed _ _ _ _
  have hpab : pendingAbort a (proj (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted])) = false := by
    rw [hproj]; exact pendingAbort_snoc_closed _ _ _ _
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

theorem endpointTraceUntimed_tick_rtoOnly
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hnr2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.timerExpired t]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.timerExpired t]) reopened :=
  endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .rtoOnly htr hno ht hnest (fun h => by rcases h with h | h <;> cases h)
    (by rw [tickKind_proj]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hutf, hnr2⟩) (fun h => by cases h)

theorem endpointTraceUntimed_tick_rtoR1Off
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hnr2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t]) reopened :=
  endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .rtoR1Off htr hno ht hnest (fun h => by rcases h with h | h <;> cases h)
    (by rw [tickKind_proj]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hutf, hnr2⟩) (fun h => by cases h)

theorem endpointTraceUntimed_tick_rtoR1On
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hnest : established a (proj tr) = false)
    (hutf : userTimeoutExpiredAt a tr t = false)
    (hnr2 : ∀ y, earliestRtoPosition a tr = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = true)
    (hr1 : ∃ y, outstanding (sndState a (proj tr)) y = true ∧
      reached a (tr ++ [.timerExpired t]) y t (thresholds cfg a tr y).1 = true ∧
      probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission]) reopened :=
  endpointTraceUntimed_and_noPending_tick cfgOf secret net tolPpm cfg a tr reopened t
    .rtoR1On htr hno ht hnest (fun h => by rcases h with h | h <;> cases h)
    (by rw [tickKind_proj]; exact htr.2.2.2.2.1)
    (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨hutf, hnr2⟩) (fun _ => hr1)

/-! ## `RowMatchesInc` trace-update equations for live RTO suffixes -/

theorem proj_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    proj (tr ++ k.suffix M t) = proj tr := by
  rcases hk with rfl | rfl | rfl <;> exact tickKind_proj tr t _

theorem rtoAfter_tick_rto_live {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On)
    (heo : (earliestRtoPosition a tr).isSome = true) :
    let st := rtoAfter p a tr
    rtoAfter p a (tr ++ k.suffix M t) =
      { st with
        rto := match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto)
        backoffs := st.backoffs + 1
        shortSyn := st.shortSyn || ((awaitingSynAck a (proj tr) ||
          (deferredRtoOrigin a tr).any (·.syn)) && decide (st.rto < 3000)) } := by
  rcases hk with rfl | rfl | rfl
  · exact rtoAfter_snoc_timerExpired p a tr t heo
  · have h : tr ++ [Entry.timerExpired t, .negativeAdvice t] =
        (tr ++ [.timerExpired t]) ++ [.negativeAdvice t] := by simp
    dsimp only [TickKind.suffix]; rw [h]
    rw [rtoAfter_snoc_neutral p a _ (.negativeAdvice t) rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
    exact rtoAfter_snoc_timerExpired p a tr t heo
  · have h : tr ++ [Entry.timerExpired t, .negativeAdvice t, .report t .excessiveRetransmission] =
        ((tr ++ [.timerExpired t]) ++ [.negativeAdvice t]) ++ [.report t .excessiveRetransmission] := by simp
    dsimp only [TickKind.suffix]; rw [h]
    rw [rtoAfter_snoc_neutral p a _ (.report t .excessiveRetransmission) rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      rtoAfter_snoc_neutral p a _ (.negativeAdvice t) rfl
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
    exact rtoAfter_snoc_timerExpired p a tr t heo

theorem lastCall_tick_rto_live {M α : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) (f : UserCall → Option α) :
    lastCall (tr ++ k.suffix M t) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix]

theorem sendStream_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    sendStream (tr ++ k.suffix M t) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix]

theorem receivedStream_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    receivedStream (tr ++ k.suffix M t) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix]

theorem written_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    written (tr ++ k.suffix M t) = written tr := by
  unfold written; rw [sendStream_tick_rto_live tr t k hk]

theorem sentNew_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    sentNew a (tr ++ k.suffix M t) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_append, List.map_append, List.sum_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, prefixes, prefixesAux]

theorem reducedThisWindow_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    reducedThisWindow a (tr ++ k.suffix M t) = true := by
  have hlast : lastReductionOffset a (tr ++ k.suffix M t) = some (sentNew a tr) := by
    unfold lastReductionOffset
    rw [prefixes_append, List.foldl_append]
    rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, prefixes, prefixesAux]
  unfold reducedThisWindow
  rw [hlast, sentNew_tick_rto_live a tr t k hk]
  simp

theorem connectionLive_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    connectionLive a (tr ++ k.suffix M t) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_tick_rto_live tr t k hk, List.any_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, Entry.openCall]

theorem any_closeCall_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    (tr ++ k.suffix M t).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, Entry.closeCall]

theorem any_abortCall_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    (tr ++ k.suffix M t).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, Entry.abortCall]

theorem listening_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    listening (tr ++ k.suffix M t) = listening tr := by
  unfold listening
  rw [lastCall_tick_rto_live tr t k hk, proj_tick_rto_live tr t k hk]

theorem sentOnce_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (_hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ k.suffix M t) i s ↔ sentOnce a tr i s := by
  have hmisc := tickKind_not_mem_misc (M := M) t k
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by rw [List.length_append]; omega) hne z m (by rwa [getElem?_append_lt hj])
      (by rwa [take_append_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append_le tr _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt := lt_of_getElem?_append_not_mem hzj (hmisc.1 z m)
    rw [getElem?_append_lt hjlt] at hzj
    rw [take_append_le tr _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append_le tr _ (by omega)] at this)

end TcpLayerTopHandshakeTickTrace
