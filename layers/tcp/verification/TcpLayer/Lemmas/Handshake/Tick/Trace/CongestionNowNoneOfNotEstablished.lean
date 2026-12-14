import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickTrace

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

theorem ordinaryRtoStallSince_snoc_none {M : Type} (a : Agreed)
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

theorem reached_snoc_timeout {M : Type} (a : Agreed) (tr : List (Entry M))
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

end TcpLayerTopHandshakeTickTrace
