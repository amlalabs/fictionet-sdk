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

/-! # Logs longer by entries that send and take nothing

Lemmas on a log's suffix and prefixes, and `congestionNow_none_of_not_established`: before ESTABLISHED no congestion
window is logged. -/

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

private theorem deferredRtoOrigin_snoc_none {M : Type} (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (he : e.event? = none)
    (hnD : ∀ t y syn, e ≠ .lowerDeferred t y syn) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x m => cases he
  | received x m => cases he
  | wire ev => cases ev <;> cases he
  | lowerDeferred t y syn => exact (hnD t y syn rfl).elim
  | _ => rfl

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

end TcpLayerTopHandshakeTickTrace
