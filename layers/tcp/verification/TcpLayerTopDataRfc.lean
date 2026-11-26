import RfcFormTcpHost
import TcpLayerUser

/-! # Frozen RFC trace and host-log snoc preservation lemmas

Invariant-independent lemmas on `TcpProtoSpec` (`rfc/tcp`), `RfcFormTcp`, and
`RfcFormTcpHost`:
* `endpointTraceUntimed_snoc_send`, `endpointTraceUntimed_snoc_receive`,
  `endpointTraceUntimed_snoc_refused`: appending an accepted `SEND`, accepted
  `RECEIVE`, or refused `SEND`/`RECEIVE` entry preserves both
  `EndpointTraceUntimed` and `NoPendingEndpointObligations`.
* `recReads_snoc_last_nonWire`: appending a non-OPEN, non-addressed `.entry` to
  a record's last incarnation preserves `RecReads`.
* `hostReads_snoc_conn_nonWire`: appending `.conn nm ⟨none, none, .entry e⟩`
  for an existing record preserves `HostReads` (including `EvOk`,
  `IncHostOpenOk`, 4-tuple uniqueness, active-OPEN collision checks, and
  host-wide timestamp monotonicity).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfc

variable {Message : Type}

/-! ## Pure list, `proj`, `reactionEnd`, and `inResponse` snoc lemmas -/

theorem takeWhile_append_of_false {α : Type} (p : α → Bool) (l : List α) (x : α)
    (hx : p x = false) :
    (l ++ [x]).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp [List.takeWhile, hx]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases hpa : p a
    · rfl
    · simp only [ih]

theorem proj_append (xs ys : List (Entry Message)) :
    proj (xs ++ ys) = proj xs ++ proj ys := by
  unfold proj
  exact List.filterMap_append

theorem proj_snoc_none (tr : List (Entry Message)) (e : Entry Message)
    (he : e.event? = none) :
    proj (tr ++ [e]) = proj tr := by
  rw [proj_append]
  simp [proj, he]

theorem entries_append (xs ys : List (Ev Message)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [entries, ih]

theorem entries_snoc_entry (xs : List (Ev Message)) (e : Entry Message) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  rw [entries_append]; rfl

private theorem length_takeWhile_le {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp [List.takeWhile]
  | cons a t ih =>
    simp only [List.takeWhile, List.length_cons]
    cases p a
    · simp
    · simp only [List.length_cons]; omega

theorem reactionEnd_gt (tr : List (Entry Message)) (j : Nat) :
    j < reactionEnd tr j := by
  unfold reactionEnd; dsimp only; omega

theorem reactionEnd_le_length (tr : List (Entry Message)) (j : Nat) (hj : j < tr.length) :
    reactionEnd tr j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have htw := length_takeWhile_le Entry.isReaction (tr.drop (j + 1))
  rw [List.length_drop] at htw
  omega

theorem reactionEnd_snoc_nonReaction (tr : List (Entry Message)) (e : Entry Message)
    (j : Nat) (hj : j < tr.length) (hnr : e.isReaction = false) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] := by
    rw [List.drop_append_of_le_length (by omega)]
  rw [hdrop, takeWhile_append_of_false Entry.isReaction _ e hnr]

theorem inResponse_snoc_of_le (tr : List (Entry Message)) (e : Entry Message)
    (i k : Nat) (hk : k ≤ tr.length) :
    inResponse (tr ++ [e]) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj
    have h0 := h j hj
    rw [List.getElem?_append_left (by omega)] at h0
    exact h0
  · intro h j hj
    rw [List.getElem?_append_left (by omega)]
    exact h j hj

theorem range_filter_snoc_lt (n : Nat) (p : Nat → Bool) (hi : Nat)
    (hhi : hi < n) (hp : ∀ k, p k = true → k ≤ hi) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  have hfalse : p n = false := by
    cases hpn : p n with
    | false => rfl
    | true =>
      have := hp n hpn
      omega
  simp [hfalse]

theorem maxSmssInRange_snoc_of_lt (tr : List (Entry Message)) (e : Entry Message)
    (lo hi : Nat) (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  rw [List.length_append, List.length_singleton]
  have hflt : (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
      (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    range_filter_snoc_lt tr.length _ hi hhi (fun k hk => (of_decide_eq_true hk).2)
  rw [hflt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  rw [List.mem_filter] at hk
  have hle : k ≤ hi := (of_decide_eq_true hk.2).2
  rw [List.getElem?_append_left (by omega)]

theorem getElem?_snoc_lt {α : Type} {l : List α} {x : α} {k : Nat} (hk : k < l.length) :
    (l ++ [x])[k]? = l[k]? :=
  List.getElem?_append_left hk

theorem take_snoc_of_le {α : Type} {l : List α} {x : α} {k : Nat} (hk : k ≤ l.length) :
    (l ++ [x]).take k = l.take k :=
  List.take_append_of_le_length hk

theorem lt_length_of_getElem?_snoc_ne {α : Type} {l : List α} {x y : α} {k : Nat}
    (h : (l ++ [x])[k]? = some y) (hne : x ≠ y) :
    k < l.length ∧ l[k]? = some y := by
  by_cases hk : k < l.length
  · rw [List.getElem?_append_left hk] at h
    exact ⟨hk, h⟩
  · by_cases heq : k = l.length
    · subst heq
      simp at h
      exact absurd h hne
    · have hgt : (l ++ [x]).length ≤ k := by simp; omega
      rw [List.getElem?_eq_none hgt] at h
      cases h

/-! ## Master snoc theorem for `SEND` / `RECEIVE` / refused `SEND`/`RECEIVE` -/

/-- Predicate characterizing an accepted `SEND`, accepted `RECEIVE`, or refused
`SEND`/`RECEIVE` entry (non-wire, non-reaction, non-OPEN, non-CLOSE, non-ABORT). -/
def IsDataUserEntry (e : Entry Message) : Prop :=
  (∃ t d u p, e = .user t (.send d u p)) ∨
  (∃ t d, e = .user t (.receive d)) ∨
  (∃ t d u p err, e = .refused t (.send d u p) err) ∨
  (∃ t d err, e = .refused t (.receive d) err)

private theorem isDataUserEntry_event?_none {e : Entry Message} (h : IsDataUserEntry e) :
    e.event? = none := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

private theorem isDataUserEntry_isReaction_false {e : Entry Message} (h : IsDataUserEntry e) :
    e.isReaction = false := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

private theorem isDataUserEntry_not_sent {e : Entry Message} (h : IsDataUserEntry e)
    (x : Tx) (m : SendMore) : e ≠ .sent x m := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_received {e : Entry Message} (h : IsDataUserEntry e)
    (x : Rx) (m : RecvMore) : e ≠ .received x m := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_wire {e : Entry Message} (h : IsDataUserEntry e)
    (ev : Event) : e ≠ .wire ev := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_report {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (r : Report) : e ≠ .report t r := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_rtt {e : Entry Message} (h : IsDataUserEntry e)
    (t r : Nat) : e ≠ .rtt t r := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_timer {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) : e ≠ .timerExpired t := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_icmp {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (ic : IcmpError Message) : e ≠ .icmp t ic := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_loss {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (y : UInt32) : e ≠ .lossDetected t y := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_congestion {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (c : CongestionVars) : e ≠ .congestion t c := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

private theorem isDataUserEntry_not_close {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) : e ≠ .user t .close := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

/-- Appending any `IsDataUserEntry` entry preserves `NoPendingEndpointObligations`. -/
theorem noPending_snoc_dataUser {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hnp : NoPendingEndpointObligations cfg a tr reopened) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened := by
  have hnr := isDataUserEntry_isReaction_false he
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    have := h1 i x m hi' hact
    simp; omega
  · intro i t c hi hc
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
    have := h2 i t c hi' hc
    simp; omega
  · intro i x m hi hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := h3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · intro i t ic hi hsoft hfl hrep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_icmp he t ic)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t ic hi' hsoft hfl hrep
    simp; omega
  · intro i t hi hlive hph
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_close he t)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi' hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t hi y hy r2 hr2 hreach hpa
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t hi' y hy r2 hr2 hreach hpa
    simp; omega
  · intro i t y hi hep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_loss he t y)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t y hi' hep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i x m hi hrep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := h8 i x m hi' hrep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i t y hi
    dsimp only
    intro hcond
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_loss he t y)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := h9 i t y hi' hcond
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
  · intro i j s n x m hij hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hocc
    rw [take_snoc_of_le (by omega)] at hocc
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t, r, hk⟩ := h10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · intro i t hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t hi' hexp
    simp; omega
  · intro i t hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi' hexp
    have hltk : k < tr.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
      cases hk
    refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩

/-- Core preservation lemma: appending an `IsDataUserEntry` entry `e` to a valid
endpoint trace with `NoPendingEndpointObligations` preserves `EndpointTraceUntimed`
as soon as `e` satisfies timestamp monotonicity and the 4 single-entry user-call
checks (`UserCallsStateOk`, `SendAfterCloseOk`, `ReceiveDataOk`, `RefusedOk`). -/
theorem endpointTraceUntimed_snoc_dataUser {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (he : IsDataUserEntry e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ e.time)
    (huserState : match e with
      | .user _ c =>
        let live := connectionLive a tr reopened = true
        let closing := tr.any Entry.closeCall = true
        match c with
        | .openActive .. => ¬ live ∨ listening tr = true
        | .openPassive .. => ¬ live
        | .send .. => live ∧ ¬ closing ∧ listening tr = false
        | .receive _ =>
          live ∧ ((peerFinSeq a (proj tr)).isNone = true ∨
            (receivedStream tr).length < rcvdData a (proj tr))
        | .close => live ∧ ¬ (closing ∧ (peerFinSeq a (proj tr)).isSome = true)
        | .abort | .status => live
        | _ => True
      | _ => True)
    (hsendAfterClose : match e with
      | .user _ (.send _ _ _) => tr.any Entry.closeCall = false
      | _ => True)
    (hrecvData : match e with
      | .user _ (.receive d) =>
        let p := proj tr
        let before := (receivedStream tr).length
        before + d.length ≤ rcvdData a p ∧
        ∀ i < d.length, (peerOctets a p)[before + i]? = some (some (d.getD i 0)) ∧
          (before + i, d.getD i 0) ∈ acceptedBytes a p
      | _ => True)
    (hrefused : match e with
      | .refused _ c err =>
        let live := connectionLive a tr reopened = true
        let closing := tr.any Entry.closeCall = true
        match err, c with
        | .insufficientResources, .openActive .. => ¬ live ∨ listening tr = true
        | .insufficientResources, .openPassive .. => ¬ live
        | .insufficientResources, .send .. => live ∧ ¬ closing ∧ listening tr = false
        | .insufficientResources, .receive .. => live ∧ (peerFinSeq a (proj tr)).isNone = true
        | .connectionClosing, .send .. | .connectionClosing, .close => live ∧ closing
        | .connectionClosing, .receive .. =>
          live ∧ (peerFinSeq a (proj tr)).isSome = true ∧
          (receivedStream tr).length = rcvdData a (proj tr)
        | .connectionDoesNotExist, .openActive .. | .connectionDoesNotExist, .openPassive .. => False
        | .connectionDoesNotExist, _ => ¬ live
        | .connectionAlreadyExists, .openActive .. => live ∧ listening tr = false
        | .connectionAlreadyExists, .openPassive .. => live ∧ listening tr = false
        | .remoteSocketUnspecified, .send .. | .remoteSocketUnspecified, .openPassive .. =>
          listening tr = true
        | .remoteSocketUnspecified, .openActive .. => net.remoteUnspecified = true
        | .invalidRemote, .openActive _ b _ => b = true ∨ net.remoteInvalid = true
        | _, _ => False
      | _ => True) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isDataUserEntry_event?_none he)
  have hnr : e.isReaction = false := isDataUserEntry_isReaction_false he
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer⟩
  rcases hnp with ⟨hnp1, hnp2, hnp3, hnp4, hnp5, hnp6, hnp7, hnp8, hnp9, hnp10, hnp11, hnp12⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 2. EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x y hi hj
    · by_cases heqj : j = tr.length
      · subst heqj
        simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime x (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 5. ValidTraceUntimed
  · rw [hproj]; exact hValid
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]; refine ⟨hRttClear, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]; refine ⟨hRetrans, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 8. TimeoutResendOk
  · intro i j t hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y, n, hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t hij hi hout x m hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  -- 9. RttSamplesOk
  · intro k t r hk
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (isDataUserEntry_not_rtt he t r)
    obtain ⟨j, x, m, hjk, htrig, hno, hacks, hsrc⟩ := hRttSamples k t r hk'
    refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno
    · rw [take_snoc_of_le (by omega)]; exact hacks
    · rcases hsrc with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
      · left
        refine ⟨i, s, n, hij, ?_, ?_, ?_, hdt, ?_⟩
        · rw [getElem?_snoc_lt (by omega)]; exact hi
        · rw [take_snoc_of_le (by omega)]; exact hss
        · rw [take_snoc_of_le (by omega)]; exact hocc
        · rw [take_snoc_of_le (by omega)]; exact hok
      · right
        exact ⟨by rw [take_snoc_of_le (by omega)]; exact hts_on, ts_i, ts_s, ts_n, hts_lt,
          by rw [getElem?_snoc_lt (by omega)]; exact hts_at, hts_r, hts_ts⟩
  -- 10. RttPerRttOk (discharged via hnp10!)
  · intro i j s n x m hij _ hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hocc
    rw [take_snoc_of_le (by omega)] at hocc
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t, r, hk⟩ := hnp10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 11. R1Ok
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he z n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
      intro k hk1 hk2 w o hk hssk
      exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        (by rw [take_snoc_of_le (by omega)]; exact hssk)
    obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj' hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
    obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
    have hk2lt : k2 < tr.length := by have := h2s.1; omega
    refine ⟨k2, t2, ⟨h2s.1, ?_, ?_⟩, by rw [take_snoc_of_le (by omega : k2 ≤ tr.length)]; exact h2r,
      by rw [getElem?_snoc_lt hk2lt]; exact hk2⟩
    · intro l hkl hlj
      rw [take_snoc_of_le (by omega : l ≤ tr.length),
        take_snoc_of_le (by omega : j ≤ tr.length)]
      exact h2s.2.1 l hkl hlj
    · intro l r m hkl hlj hl ha hp
      rw [getElem?_snoc_lt (by omega)] at hl
      rw [take_snoc_of_le (by omega : l ≤ tr.length),
        take_snoc_of_le (by omega : l + 1 ≤ tr.length)]
      exact h2s.2.2 l r m hkl hlj hl ha hp
  -- 12. R2Ok
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y hocc hout r2 hr2
    · intro i t hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      have hi1 := hnp6 i t hi' y hy r2 hr2 hreach hpa
      obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t hi' hi1 y hy r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)⟩
      · have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hph,
                  by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
                  by rw [getElem?_snoc_lt hltk]; exact hk⟩⟩
  -- 13. TimeoutCloseOk
  · intro i t c hc hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t c hc hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- 14. KeepAliveOk
  · unfold KeepAliveOk; rw [forall_snoc]; refine ⟨hKeepAlive, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 15. CongestionRecordsOk
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_⟩
    · rw [forall_snoc]; refine ⟨hCongRec.1, ?_⟩
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
    · intro i t hi hest hcn hout j x m hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ := hCongRec.2.1 i t hi hest hcn hout j x m hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ := hCongRec.2.2 i x m hi hacks hrec hep pc hpc j s n hij hj' hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
  -- 16. CaPerRttOk
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    have hre_eq := reactionEnd_snoc_nonReaction tr e j hltj hnr
    have hre_le := reactionEnd_le_length tr j hltj
    have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
    have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
    dsimp only
    rw [hre_eq, maxSmssInRange_snoc_of_lt tr e i (reactionEnd tr j - 1) hhi_lt,
      List.length_append, List.length_singleton]
    have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) =
        (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) :=
      range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
    rw [hflt]
    refine Nat.le_trans (Nat.le_of_eq ?_) (hCaPerRtt i j s n x m hij hi hj' hss hocc)
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_filter] at hk
    have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
    rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
  -- 17. CwndBoundOk
  · unfold CwndBoundOk; rw [forall_snoc]; refine ⟨hCwndBound, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 18. EceTimerOk
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le := reactionEnd_le_length tr i hlti
      refine ⟨k, t, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t hik hk hno
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (isDataUserEntry_not_timer he t)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t hik hk' hno'
      have hre_le := reactionEnd_le_length tr i hlti
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
  -- 19. EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  -- 20. CwndReducedOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi hest hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t hi hest hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t hi'
      refine ⟨j, hji, ?_, ?_⟩
      · intro k hk1 hk2 t' hk
        rw [getElem?_snoc_lt (by omega)] at hk
        exact hmid k hk1 hk2 t' hk
      · rcases hwhy with ⟨t', c, pc, hj, hcn, hcw, hndef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, hact, hece, hecn, hred⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hndef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hece,
            by rw [take_snoc_of_le (by omega)]; exact hecn,
            by rw [take_snoc_of_le (by omega)]; exact hred⟩))
  -- 21. CloseReportOk
  · intro i _
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
      have hi1 := hnp1 i x m hi' hact
      obtain ⟨k, t, hresp, hk⟩ := (hCloseRep i hi1).1 x m hi' hact
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk, take_snoc_of_le (Nat.le_of_lt hlti)]; exact hk⟩
    · intro t c hi hc
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
      have hi1 := hnp2 i t c hi' hc
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t c hi' hc
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 22. UrgentReportOk (discharged via hnp3!)
  · intro i x m hi _ hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := hnp3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]; refine ⟨hSendUrg, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 24. WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_sent he x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
      intro k hk1 hk2 y o hk
      exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t n hji hj hack hnsyn hnrst hmid'
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]
    refine ⟨hUserState, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact huserState
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        obtain ⟨ha, hb, hc⟩ := hOpen.1 i t c hi
        refine ⟨?_, ?_, hc⟩
        · intro l hl
          obtain ⟨hnl, hs, hr⟩ := ha l hl
          refine ⟨hnl, ?_, ?_⟩
          · intro x m hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact hs x m hmem
            · simp only [List.mem_singleton] at hmem
              exact absurd hmem.symm (isDataUserEntry_not_sent he x m)
          · intro x m hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact hr x m hmem
            · simp only [List.mem_singleton] at hmem
              exact absurd hmem.symm (isDataUserEntry_not_received he x m)
        · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
          obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
          have hnosyn' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false := by
            intro k hk1 hk2 y n hk
            exact hnosyn k hk1 hk2 y n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
          obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
          exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
            fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
      · by_cases heqi : i = tr.length
        · subst heqi; simp at hi; subst hi
          rcases he with ⟨_, _, _, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, _, _, _, h0⟩ | ⟨_, _, _, h0⟩
          · cases h0
            exact ⟨fun _ h => (by rcases h with ⟨_, _, h1⟩ | h1 <;> cases h1),
              fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
          · cases h0
            exact ⟨fun _ h => (by rcases h with ⟨_, _, h1⟩ | h1 <;> cases h1),
              fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
          · cases h0
          · cases h0
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i t c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]; refine ⟨hPush hpf, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 28. IcmpOk
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      obtain ⟨_, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_report he t _)
      exact hIcmp.1 i t c hi'
    · intro i t ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_icmp he t ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        have hi1 := hnp4 i t ic hi' hsoft hfl hrep
        obtain ⟨t', ht'⟩ := (hIcmp.2 i t ic hi' hi1).1 hsoft hfl hrep
        exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          obtain ⟨hs1, hs2⟩ := (hIcmp.2 i t ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨?_, ?_⟩
          · intro x m hk hrst
            rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs1 x m hk hrst
          · intro t' hk
            rw [getElem?_snoc_lt hltk] at hk
            exact hs2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => (by simp at hk; exact absurd hk (isDataUserEntry_not_sent he x m)),
              fun t' hk => (by simp at hk; exact absurd hk (isDataUserEntry_not_wire he _))⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]; refine ⟨hIpFields, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t y hi _ hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_loss he t y)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t y hi' hep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i j s n x m ep hij hi hj hss hep hocc
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_received he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.1 i j s n x m ep hij hi hj' hss hep hocc)
      congr 1
      rw [range_filter_snoc_lt tr.length _ (j - 1) (by omega) (fun k hk => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; omega)]
      apply List.filter_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk), take_snoc_of_le (Nat.le_of_lt hlti)]
    · intro i x m hi hrep _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := hnp8 i x m hi' hrep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (isDataUserEntry_not_congestion he t c)
      have hlti : i < tr.length := by
        have := reactionEnd_gt (tr ++ [e]) i
        omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr] at hrek
      rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hj1 hj2 e' hj
        have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hre) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k t c hrek hk' hcub hmid' pc hpc
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_received he x' m')
      have hlti : i < tr.length := by omega
      have hlti' : i' < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt hlti'] at hi'
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
      have hre_eq := reactionEnd_snoc_nonReaction tr e j hltj hnr
      have hre_le := reactionEnd_le_length tr j hltj
      have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
      rw [hre_eq] at hmid ⊢
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hk1 hk2 e' hk
        have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | congestion _ c' =>
          intro hre pc' hpc'
          exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hre) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      rw [maxSmssInRange_snoc_of_lt tr e i' (reactionEnd tr j - 1) hhi_lt,
        List.length_append, List.length_singleton]
      have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) =
          (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) :=
        range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
      rw [hflt]
      refine Nat.le_trans (Nat.le_of_eq ?_)
        (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc hmid')
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · intro i t y hi _
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_loss he t y)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hnp9 i t y hi' hcond
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hr
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_sent he s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hr
      rw [List.length_append, List.length_singleton]
      refine Nat.le_trans (Nat.le_of_eq ?_)
        (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hr)
      congr 1
      rw [List.range_succ, List.filter_append, List.filter_singleton]
      have hlast_eq : (tr ++ [e])[tr.length]? = some e := by
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rw [hlast_eq]
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        (simp only [Bool.and_false, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, List.append_nil];
         apply List.filter_congr; intro k hk; rw [List.mem_range] at hk;
         rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)])
  -- 31. LocalAddressOk
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_sent he x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun y n hi => hs y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun y n hi => hr y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  -- 32. ReturnRouteFromOptionOk
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem
      exact absurd hmem.symm (isDataUserEntry_not_received he x m)
  -- 33. SendDataOk
  · unfold SendDataOk; rw [forall_snoc]; refine ⟨hSendData, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 34. SendAfterCloseOk
  · unfold SendAfterCloseOk; rw [forall_snoc]; refine ⟨hSendAfterClose, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact hsendAfterClose
  -- 35. FinAfterCloseOk
  · unfold FinAfterCloseOk; rw [forall_snoc]; refine ⟨hFinAfterClose, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 36. AbortCallOk
  · unfold AbortCallOk; rw [forall_snoc]; refine ⟨hAbortCall, ?_⟩
    intro _
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 37. ReceiveDataOk
  · unfold ReceiveDataOk; rw [forall_snoc]; refine ⟨hRecvData, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact hrecvData
  -- 38. AbortCloseOk
  · intro i t hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
    rw [hproj, take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t hi' with
      ⟨j, hji, t', hj⟩ | ⟨j, hji, t', bs, err, hj, hrx, htx, hrxs⟩ |
      ⟨j, hji, t', ic, hj, hh, hfl⟩ | ⟨j, hji, t', hj, hlen⟩ | ⟨j, hji, t', hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩
    · exact Or.inr (Or.inl ⟨j, hji, t', bs, err, by rw [getElem?_snoc_lt (by omega)]; exact hj, hrx, htx, hrxs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, t', ic, by rw [getElem?_snoc_lt (by omega)]; exact hj, hh,
        by rw [take_snoc_of_le (by omega)]; exact hfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlen⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, by rw [take_snoc_of_le (by omega)]; exact hab⟩))))
  -- 39. RefusedOk
  · unfold RefusedOk; rw [forall_snoc]; refine ⟨hRefused, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, err, rfl⟩ | ⟨_, _, err, rfl⟩
    · trivial
    · trivial
    · cases err <;> exact hrefused
    · cases err <;> exact hrefused
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_close he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hnp5 i t hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t hi' hlive hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, t', hresp, hk⟩ := ha hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨k, t', hresp, hk⟩ := hb hq (hi2 hq)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 41. LossDetectedOk
  · unfold LossDetectedOk; rw [forall_snoc]; refine ⟨hLossDet, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]; refine ⟨hSynReq, ?_⟩
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  -- 43. UserTimeoutOk
  · refine ⟨?_, ?_⟩
    · intro i t hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := hnp11 i t hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t hi' hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · obtain ⟨k, t', hresp, hk⟩ := hb hi2
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      obtain ⟨k, t', hk, hresp⟩ := hnp12 i t hi' hexp
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
      rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
      · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
          by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
  -- 44. ReportSoundOk
  · intro i t r hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_report he t r)
    have hsound := hRepSound i t r hi'
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, c, hresp, hj, hc⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hc⟩
    | aborted =>
      rcases hsound with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
        ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
      · have hji := lt_of_inResponse hresp
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
    | refused =>
      obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
        by rw [take_snoc_of_le (by omega)]; exact hph⟩
    | closing =>
      obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hph,
        by rw [take_snoc_of_le (by omega)]; exact hq⟩
    | urgent n =>
      obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hsound
      exact ⟨j, x, m, hji, by rw [reactionEnd_snoc_nonReaction tr e j (by omega) hnr]; exact hire,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
        by rw [take_snoc_of_le (by omega)]; exact hest,
        by rw [take_snoc_of_le (by omega)]; exact hfin,
        uOff, by rw [take_snoc_of_le (by omega)]; exact hu,
        by rw [take_snoc_of_le (by omega)]; exact hlt,
        by rw [take_snoc_of_le (by omega)]; exact hup,
        by rw [take_snoc_of_le (by omega)]; exact hn⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hsound
      have hji := lt_of_inResponse hresp
      exact ⟨j, ti, ic, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj, h1, h2, h3, h4,
        by rw [take_snoc_of_le (by omega)]; exact h5⟩
    | excessiveRetransmission =>
      rw [take_snoc_of_le (Nat.le_of_lt hlti)]
      exact hsound
    | userTimeout =>
      rcases hsound with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inl ⟨j, te, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hexp⟩
      · have hji := lt_of_inResponse hresp
        exact Or.inr ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hexp⟩
  -- 45. TimestampOfferOk
  · refine timestampOfferOk_snoc (fun x m hx => ?_) (fun x m hx => ?_) hTsOffer
    all_goals
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hx

/-! ## `RecReads` and `HostReads` snoc preservation for data user calls -/

private theorem lastCall_snoc_none {α : Type} (tr : List (Entry Message))
    (f : UserCall → Option α) (e : Entry Message)
    (he : (match e with | .user _ c => f c | _ => none) = none) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  cases e with
  | user t c => dsimp only at he ⊢; rw [he]
  | _ => rfl

theorem listens_snoc_dataUser (l : List (Ev Message)) (e : Entry Message)
    (he : IsDataUserEntry e) :
    listens (l ++ [.entry e]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  rw [lastCall_snoc_none]
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem incAt_append_last_snoc (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (k : Nat) (hk : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [{ last with own := last.own ++ [ev] }]) k =
      (incAt (init ++ [last]) k).map (fun c => if k < (init.map fun d => d.own).flatten.length then c else { last with own := last.own ++ [ev] }) := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hk ⊢
    unfold incAt
    have hlt1 : k < (last.own ++ [ev]).length := by simp; omega
    have hnot0 : ¬ (k < 0) := Nat.not_lt_zero k
    simp only [hk, hlt1, hnot0, ↓reduceIte, Option.map_some]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hk ⊢
    unfold incAt
    by_cases hka : k < a.own.length
    · have hlt : k < a.own.length + (List.map (fun d => d.own) t).flatten.length := by omega
      simp only [hka, hlt, ↓reduceIte, Option.map_some]
    · simp only [hka, ↓reduceIte]
      have hsub := ih (k - a.own.length) (by omega)
      rw [hsub]
      by_cases hlt : k < a.own.length + (List.map (fun d => d.own) t).flatten.length
      · have hlt' : k - a.own.length < (List.map (fun d => d.own) t).flatten.length := by omega
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ (k - a.own.length < (List.map (fun d => d.own) t).flatten.length) := by omega
        simp only [hlt, hlt', ↓reduceIte]

private theorem incAt_append_last_tail (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt
    simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

theorem incAt_append_last_at_end (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) :
    incAt (init ++ [{ last with own := last.own ++ [ev] }])
      ((init.map fun c => c.own).flatten.length + last.own.length) =
    some { last with own := last.own ++ [ev] } := by
  induction init with
  | nil =>
    simp [incAt]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    unfold incAt
    have hge : ¬ (a.own.length + (List.map (fun c => c.own) t).flatten.length + last.own.length < a.own.length) := by omega
    simp only [hge, ↓reduceIte]
    have hsub : a.own.length + (List.map (fun c => c.own) t).flatten.length + last.own.length - a.own.length =
        (List.map (fun c => c.own) t).flatten.length + last.own.length := by omega
    rw [hsub]
    exact ih

theorem current_append_last_snoc_le (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (k : Nat)
    (hk : k ≤ (init.map fun c => c.own).flatten.length + last.own.length) :
    let cs := init ++ [last]
    let cs' := init ++ [{ last with own := last.own ++ [ev] }]
    (current cs' k).map (fun p => (p.1.pair, p.1.agreed, p.2)) =
    (current cs k).map (fun p => (p.1.pair, p.1.agreed, p.2)) := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hk ⊢
    simp only [current, Option.map_some]
    rw [List.take_append_of_le_length hk]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hk ⊢
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at hk ⊢
      unfold current
      by_cases hka : k < a.own.length
      · simp [hka]
      · simp only [hka, ↓reduceIte, current, Option.map_some]
        rw [List.take_append_of_le_length (by omega)]
    | cons b t' =>
      simp only [List.cons_append]
      unfold current
      by_cases hka : k < a.own.length
      · simp [hka]
      · simp only [hka, ↓reduceIte]
        exact ih (k - a.own.length) (by omega)

theorem current_append_last_snoc_end (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) :
    current (init ++ [{ last with own := last.own ++ [ev] }])
      ((init.map fun c => c.own).flatten.length + last.own.length + 1) =
    some ({ last with own := last.own ++ [ev] }, last.carried ++ (last.own ++ [ev])) := by
  induction init with
  | nil =>
    simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length + 1 < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length + 1 - a.own.length = (last.own ++ [ev]).length := by simp; omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length + 1 < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length + 1 - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length + 1 := by omega
      rw [hsub]
      exact ih

theorem stateOf_append_last_snoc_le (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (k : Nat) (aw : Option (Lookup.Awaits Address))
    (hk : k ≤ (init.map fun c => c.own).flatten.length + last.own.length) :
    stateOf (init ++ [{ last with own := last.own ++ [ev] }]) k aw =
    stateOf (init ++ [last]) k aw := by
  have hcur := current_append_last_snoc_le init last ev k hk
  dsimp only at hcur
  unfold stateOf
  cases h1 : current (init ++ [{ last with own := last.own ++ [ev] }]) k <;>
    cases h2 : current (init ++ [last]) k
  · rfl
  · rw [h1, h2] at hcur; simp at hcur
  · rw [h1, h2] at hcur; simp at hcur
  · rw [h1, h2] at hcur
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
    rcases hcur with ⟨hp, ha, hl⟩
    dsimp only
    rw [hp, ha, hl]

theorem stateOf_append_last_snoc_end (init : List (Inc Message)) (last : Inc Message)
    (e : Entry Message) (he : IsDataUserEntry e) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry e] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h2 : current (init ++ [last]) n = some (last, last.carried ++ last.own) := by
    induction init with
    | nil => simp [n, current]
    | cons a t ih =>
      simp only [n, List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
      cases t with
      | nil =>
        simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
        unfold current
        have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
        simp only [hge, ↓reduceIte, current]
        have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
        rw [hsub, List.take_length]
      | cons b t' =>
        simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
        unfold current
        have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
        simp only [hge, ↓reduceIte]
        have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
            (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
        rw [hsub]
        exact ih
  have h1 := current_append_last_snoc_end init last (.entry e)
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
  have hlis : listens (last.carried ++ (last.own ++ [.entry e])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]
    exact listens_snoc_dataUser (last.carried ++ last.own) e he
  have hao : activeOpen (last.carried ++ (last.own ++ [.entry e])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]
    unfold activeOpen
    rw [entries_snoc_entry]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [lastCall, List.filterMap_append]
  simp only [hproj, hlis, hao]

private theorem linked_snoc_last {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, hns.imp (fun h => hst.trans h) (fun ⟨h1, h2⟩ => ⟨h1, hst.trans h2⟩), ?_⟩, trivial⟩
      rw [hst]
      cases h : last.start
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar]; exact hmat
      · rw [h] at hmat; rw [hcar, hag]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

private theorem incReopens_snoc_last {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      have := hre.1 hs net hnet
      simpa only [hproto] using this
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · have := hre.1 hs net hnet
          unfold resumedOwn at this ⊢
          simp only [List.map_cons, List.map_nil] at this ⊢
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte] at this ⊢
            rw [entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
            exact this
          · simp only [hres, ↓reduceIte] at this ⊢
            exact this
        · exact ih hre.2
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        exact ⟨hre.1, ih hre.2⟩

/-- Appending an `IsDataUserEntry` entry (with `pair = none`, `opens = none`) to
a record's log and to its last incarnation preserves `RecReads`. -/
theorem recReads_snoc_last_dataUser {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (Tagged Message)}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [last]))
    (htime : ∀ x ∈ log, ∀ tx, x.ev.time = some tx → tx ≤ e.time)
    (hlast_ok : ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg) :
    RecReads cfgOf secret tolPpm cfg (log ++ [⟨none, none, .entry e⟩])
      (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  rcases hrec with ⟨hfirst, hlink, hpl, hre, hlast_end, hmap, hpw, htag, hall_ok⟩
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
  have hlen_log : log.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. first is fresh with carried = []
  · obtain ⟨c0, rest, hcs, hf, hc⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨{ last with own := last.own ++ [.entry e] }, [], rfl, hf, hc⟩
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨a, t ++ [{ last with own := last.own ++ [.entry e] }], rfl, hf, hc⟩
  -- 2. Linked
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last hlink rfl rfl rfl
  -- 3. PairsLinked
  · exact pairsLinked_snoc_last hpl
  -- 4. IncReopens
  · exact incReopens_snoc_last he hre
  -- 5. last ended → nextStart = .fresh
  · intro c hc hend
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hlast_is : (init ++ [last]).getLast? = some last := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have := hlast_end last hlast_is (by rw [← hproto]; exact hend)
    unfold nextStart at this ⊢
    simpa only [hproto] using this
  -- 6. log.map Tagged.ev = flatten own
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  -- 7. Pairwise time
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    simp only [Ev.time, Option.some.injEq] at htb; subst htb
    exact htime x hx ta hta
  -- 8. TagOk at every k
  · intro k x hk
    by_cases hlt : k < log.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨c, hinc, htok⟩ := htag k x hk
      have hinc' := incAt_append_last_snoc init last (.entry e) k (by omega)
      rw [hinc] at hinc'
      by_cases hlt_init : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        exact ⟨c, hinc', htok⟩
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        have hc_eq : c = last := by
          have := incAt_append_last_tail init last k hlt_init (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        rw [hc_eq] at htok
        exact ⟨{ last with own := last.own ++ [.entry e] }, hinc', htok⟩
    · by_cases heq : k = log.length
      · subst heq
        simp at hk; subst hk
        refine ⟨{ last with own := last.own ++ [.entry e] }, ?_, ?_⟩
        · rw [hlen_log]; exact incAt_append_last_at_end init last (.entry e)
        · refine ⟨fun _ h => (by cases h), fun h => ?_, ?_⟩
          · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
          · unfold Fits
            refine ⟨?_, ?_⟩
            · intro _ _ _ h
              rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
            · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · have : (log ++ [(⟨none, none, .entry e⟩ : Tagged Message)]).length ≤ k := by
          simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  -- 9. ∀ c ∈ cs', c.Ok
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hall_ok c (List.mem_append_left _ hc)
    · simp only [List.mem_singleton] at hc; subst hc
      exact hlast_ok

/-! ## `HostReads` snoc preservation for `.conn nm ⟨none, none, .entry e⟩` -/

theorem names_append (xs ys : List (HostEv Message)) :
    names (xs ++ ys) = names xs ++ names ys := by
  induction xs with
  | nil => rfl
  | cons a t ih => cases a <;> simp [names, ih]

theorem subLog_append (nm : Nat) (xs ys : List (HostEv Message)) :
    subLog nm (xs ++ ys) = subLog nm xs ++ subLog nm ys := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | conn n x =>
      simp only [List.cons_append, subLog]
      split <;> simp [ih]
    | _ => simp [subLog, ih]

private theorem mem_of_mem_subLog {n : Nat} {x : Tagged Message} {l : List (HostEv Message)}
    (hx : x ∈ subLog n l) : HostEv.conn n x ∈ l := by
  induction l with
  | nil => simp [subLog] at hx
  | cons a t ih =>
    cases a with
    | conn m y =>
      simp only [subLog] at hx
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hx)
      · simp only [hmn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

theorem awaitsAt_snoc_nonOpen (nm nm0 : Nat) (pre : List (HostEv Message))
    (x : Tagged Message) (hno : x.ev.isOpen = false) :
    awaitsAt nm (pre ++ [.conn nm0 x]) = awaitsAt nm pre := by
  unfold awaitsAt
  rw [subLog_append]
  by_cases heq : nm0 = nm
  · subst heq
    simp [subLog, hno]
  · simp [subLog, heq]

/-- Appending `.conn nm ⟨none, none, .entry e⟩` (where `e` is an `IsDataUserEntry`,
`nm` already appears in `log`, and `cs nm = init ++ [last]`) preserves `HostReads`
under the single-incarnation `Inc.Ok` update on `last`. -/
theorem hostReads_snoc_conn_dataUser {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ e.time)
    (hnot_tl : ended last.proto = true → nextStart last.toConn ≠ .listen)
    (hlast_ok : ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro ev cs'
  rcases hreads with ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlistUniq, htoListen, hpw⟩
  have hno : (Ev.entry e).isOpen = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hsub_len : (subLog nm log).length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hrec_nm.2.2.2.2.2.1
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  have hsub_le : ∀ i, i ≤ log.length → (subLog nm (log.take i)).length ≤ (subLog nm log).length := by
    intro i hi
    have hsplit : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
    conv_rhs => rw [hsplit, subLog_append, List.length_append]
    omega
  have hrecAt_le : ∀ i n, i ≤ log.length →
      recordAt cs' ((log ++ [ev]).take i) n = recordAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      exact stateOf_append_last_snoc_le init last (.entry e) (subLog n (log.take i)).length
        (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have htsAt_le : ∀ i n, i ≤ log.length →
      tsForNewAt cs' ((log ++ [ev]).take i) n = tsForNewAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      have hcur := current_append_last_snoc_le init last (.entry e) (subLog n (log.take i)).length
        (by have := hsub_le i hi; omega)
      dsimp only at hcur
      cases h1 : current (init ++ [{ last with own := last.own ++ [.entry e] }])
          (subLog n (log.take i)).length with
      | none =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rfl
        | some q => rw [h1, h2] at hcur; simp at hcur
      | some p =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [h1, h2] at hcur; simp at hcur
        | some q =>
          rw [h1, h2] at hcur
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨-, ha, hlog⟩ := hcur
          show timestampOfferNow p.1.agreed (entries p.2) =
            timestampOfferNow q.1.agreed (entries q.2)
          rw [ha, hlog]
    · simp only [cs', hn, ↓reduceIte]
  have hrecAt_end : ∀ n, recordAt cs' (log ++ [ev]) n = recordAt cs log n := by
    intro n
    unfold recordAt
    rw [awaitsAt_snoc_nonOpen n nm log ⟨none, none, .entry e⟩ hno]
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm, subLog_append]
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len]
      exact stateOf_append_last_snoc_end init last e he (awaitsAt n log)
    · simp only [cs', hn, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
  have hheld_le : ∀ i, i ≤ log.length → held cs' ((log ++ [ev]).take i) = held cs (log.take i) := by
    intro i hi
    unfold held
    have htk : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi
    have hrec_eq : ∀ n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n := fun n => by
      have h := hrecAt_le i n hi
      rwa [htk] at h
    rw [htk]
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ∀ n ∈ names (log ++ [ev]), RecReads
  · intro n hn
    rw [names_append] at hn
    simp only [ev, names, List.mem_append, List.mem_singleton] at hn
    by_cases heq : n = nm
    · subst heq
      simp only [cs', ↓reduceIte]
      rw [subLog_append]
      simp only [ev, subLog, ↓reduceIte]
      refine recReads_snoc_last_dataUser he hrec_nm ?_ hlast_ok
      intro x hx tx htx
      exact htime (.conn n x) (mem_of_mem_subLog hx) tx htx
    · have hn_log : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn_log
  -- 2. EvOk
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have h0 := hevok i e0 hi
      have hh : held cs' ((log ++ [ev]).take i) = held cs (log.take i) := hheld_le i (Nat.le_of_lt hlt)
      have hholds : ∀ n w, Holds cs' ((log ++ [ev]).take i) n w ↔ Holds cs (log.take i) n w := by
        intro n w; cases w <;> simp [Holds, hrecAt_le i n (Nat.le_of_lt hlt)]
      cases e0 with
      | conn n x =>
        simp only [EvOk] at h0 ⊢
        cases hx : x.ev with
        | entry en =>
          cases en with
          | received r m =>
            cases hp : x.pair with
            | none => simp only [hx, hp]
            | some p =>
              simp only [hx, hp] at h0 ⊢
              obtain ⟨w, hd, hho, hl⟩ := h0
              exact ⟨w, by rw [hh]; exact hd, (hholds n w).mpr hho,
                by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
          | icmp t ic =>
            simp only [hx] at h0 ⊢
            obtain ⟨p, h1, h2, hho, h3⟩ := h0
            exact ⟨p, h1, h2, (hholds n (.tcb p)).mpr hho, h3⟩
          | _ => simp only [hx]
        | dropped t s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
        | reset t s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
      | closed t a rep =>
        simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | listen t n a rep =>
        simp only [EvOk] at h0 ⊢
        obtain ⟨ha, hb, hc, l, hd, hho, hl⟩ := h0
        exact ⟨ha, hb, hc, l, by rw [hh]; exact hd, (hholds n (.listen l)).mpr hho,
          by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
      | ignored t a =>
        simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | discarded t src dst s err => exact h0
      | refused t l la why => exact h0
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 3a. IncHostOpenOk part 1 (passive OPEN)
  · intro i n x hi hpass j hji x' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n x hi hpass j hji x' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t, la, h0⟩ := hpass
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h0
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 3b. IncHostOpenOk part 2 (portInUse refusal)
  · intro i t l la hi
    have hlt : i < log.length := by
      by_contra hge
      by_cases heq : i = log.length
      · subst heq; simp at hi
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    obtain ⟨n, hn, c, evs, hcur, hend, hp1, hp2, hdisj⟩ := hopen2 i t l la hi
    by_cases heqn : n = nm
    · subst heqn
      have hcur_eq := current_append_last_snoc_le init last (.entry e)
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur
      rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [.entry e] }]) (subLog n (log.take i)).length with
      | none => rw [hcur'] at hcur_eq; simp at hcur_eq
      | some p =>
        rw [hcur'] at hcur_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur_eq
        rcases hcur_eq with ⟨hp_eq, ha_eq, hevs_eq⟩
        refine ⟨n, hn, p.1, p.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [cs', ↓reduceIte]; exact hcur'
        · rw [hevs_eq]; exact hend
        · rw [ha_eq, hevs_eq]; exact hp1
        · rw [ha_eq, hevs_eq]; exact hp2
        · rw [ha_eq, hevs_eq, hp_eq]; exact hdisj
    · exact ⟨n, hn, c, evs, by simp only [cs', heqn, ↓reduceIte]; exact hcur, hend, hp1, hp2, hdisj⟩
  -- 4. 4-tuple uniqueness
  · intro i n1 n2 p hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact huniq i n1 n2 p hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : p ∈ (recordAt cs (log.take log.length) n1).tcbs := by simpa [List.take_length] using h1
      have h2' : p ∈ (recordAt cs (log.take log.length) n2).tcbs := by simpa [List.take_length] using h2
      exact huniq log.length n1 n2 p hne h1' h2'
  -- 5. Active OPEN collision check
  · intro i n x t l b r p hi hx hp n' hne
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [hrecAt_le i n' (Nat.le_of_lt hlt)]
      apply hact i n x t l b r p hi hx _ n' hne
      rcases hp with hp | ⟨c, hinc, hcp⟩
      · exact Or.inl hp
      · rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinc
        by_cases heqn : n = nm
        · subst heqn
          simp only [cs', ↓reduceIte] at hinc
          have hsub_lt : (subLog n (log.take i)).length < (subLog n log).length := by
            have hsplit : log = log.take i ++ log[i]'(hlt) :: log.drop (i + 1) := by
              conv_lhs => rw [← List.take_append_drop i log]
              congr 1
              exact (List.getElem_cons_drop hlt).symm
            have hhi : log[i]'(hlt) = HostEv.conn n x := by
              have := List.getElem?_eq_getElem hlt; rw [hi] at this; exact (Option.some.inj this).symm
            conv_rhs => rw [hsplit, hhi, subLog_append]
            simp [subLog]
          have hinc_eq := incAt_append_last_snoc init last (.entry e)
            (subLog n (log.take i)).length (by omega)
          rw [hinc] at hinc_eq
          cases hinc0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
          | none => rw [hinc0] at hinc_eq; simp at hinc_eq
          | some c0 =>
            rw [hinc0] at hinc_eq
            simp only [Option.map_some, Option.some.injEq] at hinc_eq
            refine Or.inr ⟨c0, by rw [hcs_nm]; exact hinc0, ?_⟩
            by_cases hlt_i : (subLog n (log.take i)).length < (init.map fun d => d.own).flatten.length
            · simp only [hlt_i, ↓reduceIte] at hinc_eq; rw [← hinc_eq]; exact hcp
            · simp only [hlt_i, ↓reduceIte] at hinc_eq
              have hc0_eq : c0 = last := by
                have := incAt_append_last_tail init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hx
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 6. Listener uniqueness
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by simpa [List.take_length] using h1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by simpa [List.take_length] using h2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  -- 7. ToListenOk
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      simp only [ev, names, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl
      · exact h
      · exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [ev]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [ev]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [ev] k hk1 hkle]
      obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
      have hrec_m : ∀ n', recordAt cs' (log.take m) n' = recordAt cs (log.take m) n' := fun n' => by
        have h := hrecAt_le m n' hm
        rwa [take_snoc_of_le hm] at h
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
    by_cases heqn : n = nm
    · subst heqn
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs n)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [{ last with own := last.own ++ [Ev.entry e] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
          rw [foldl_own_length_eq, Nat.zero_add, hsub_len, hcs_nm,
            List.take_append_of_le_length (by omega)]
          have : ((init.take (idx + 1)).map fun x => x.own).flatten.length ≤
              (init.map fun x => x.own).flatten.length := by
            conv_rhs => rw [← List.take_append_drop (idx + 1) init]
            simp only [List.map_append, List.flatten_append, List.length_append]
            omega
          omega
        have h0 := htoListen n hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 hkle
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [{ last with own := last.own ++ [.entry e] }])[idx + 1]? = (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [.entry e] }])[idx + 1]? =
              some { last with own := last.own ++ [.entry e] } := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs n)[idx + 1]? = some last := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hproto_eq : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
          unfold Conn.proto Conn.log
          simp only [List.append_assoc, entries_append, entries, proj_append]
          simp [proj, isDataUserEntry_event?_none he]
        have hns_eq : nextStart ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).toConn =
            nextStart last.toConn := by
          unfold nextStart
          rw [show ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).toConn.proto =
            ({ last with own := last.own ++ [Ev.entry e] } : Inc Message).proto from rfl, hproto_eq]
        rw [hproto_eq] at hend
        rw [hns_eq] at hns
        exact absurd hns (hnot_tl hend)
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
        rw [foldl_own_length_eq, Nat.zero_add]
        have hm := congrArg List.length hrec_n.2.2.2.2.2.1
        simp only [List.length_map] at hm
        rw [hm]
        conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
        simp only [List.map_append, List.flatten_append, List.length_append]
        omega
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 hkle
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  -- 8. Host-wide timestamp monotonicity
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [ev, HostEv.time, Ev.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

#print axioms noPending_snoc_dataUser
#print axioms endpointTraceUntimed_snoc_dataUser
#print axioms recReads_snoc_last_dataUser
#print axioms hostReads_snoc_conn_dataUser

end TcpLayerTopDataRfc
