import TcpLayerTopDataReclaimCore

/-! # Universal `EndpointFinished` reclaim/abort suffix (`TcpLayerTopDataReclaim`)

Proves `endpoint_reclaim_finish`: ANY live TCP endpoint trace `tr` (with
`EndpointTraceUntimed`, `NoPendingEndpointObligations`, `AckDeadlinesOk`,
`ended = false`, `awaitingRstClose = false`, `pendingAbort = false`, ports and
local address fitting `p`, and every unacked past arrival still having
`t < rx.t + ackDelayMs`) can be extended at time `t` by a finite sequence of
`Own` entries (`.reclaimed t`, optional bare `<RST>`s when `abortMayRst = true`,
`.wire (.closed t c)`, and `.report t rep`) to achieve `EndpointFinished`,
`ended = true`, and `nextStart = .fresh`.
-/

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataReclaimCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataReclaim

variable {Message : Type}

/-! ## `SendMore` witness for `abortRstTx` -/

def abortRstMore (cfg : EndpointConfig) (localAddr : AddressesRoutes.Address)
    (tr : List (Entry Message)) : SendMore where
  diffserv := diffservNow cfg tr
  ttl := ttlNow cfg tr
  sourceRoute := match userRoute tr with
    | some r => some r
    | none => (returnRoutes tr).head?
  localAddress := localAddr

theorem abortRstMore_ipFields (cfg : EndpointConfig) (localAddr : AddressesRoutes.Address)
    (tr : List (Entry Message)) :
    (abortRstMore cfg localAddr tr).ttl = ttlNow cfg tr ∧
    match userRoute tr with
    | some r => (abortRstMore cfg localAddr tr).sourceRoute = some r
    | none =>
      openedPassively tr = true → returnRoutes tr ≠ [] →
        ∃ r ∈ returnRoutes tr, (abortRstMore cfg localAddr tr).sourceRoute = some r := by
  refine ⟨rfl, ?_⟩
  cases hur : userRoute tr with
  | some r => simp [abortRstMore, hur]
  | none =>
    intro _ hne
    cases hrr : returnRoutes tr with
    | nil => exact absurd hrr hne
    | cons r rest => exact ⟨r, List.mem_cons_self, by simp [abortRstMore, hur, hrr]⟩

/-! ## Unified single-step `EndpointTraceUntimed` preservation for reclaim/abort-RST/close -/

/-- The three non-reaction entries used by `endpoint_reclaim_finish`:
`.reclaimed t`, `.sent (abortRstTx ...) (abortRstMore ...)`, and
`.wire (.closed t c)` for `c ∈ {.abort, .finished, .timeWaitDone}`. -/
def IsReclaimStep (cfg : EndpointConfig) (net : Network) (p : Lookup.Pair Address)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat) (e : Entry Message) : Prop :=
  e = .reclaimed t ∨
  e = .sent (abortRstTx net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t)
            (abortRstMore cfg p.localSocket.address tr) ∨
  ∃ c, e = .wire (.closed t c) ∧ (c = .abort ∨ c = .finished ∨ c = .timeWaitDone)

private theorem rs_isReaction_false {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) : e.isReaction = false := by
  rcases he with rfl | rfl | ⟨c, rfl, _⟩ <;> rfl

private theorem rs_time {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) : e.time = t := by
  rcases he with rfl | rfl | ⟨c, rfl, _⟩ <;> rfl

private theorem rs_ne_received {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_timer {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .timerExpired t0 := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_rtt {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 r : Nat) :
    e ≠ .rtt t0 r := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_cong {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (c : CongestionVars) :
    e ≠ .congestion t0 c := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_loss {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (y : UInt32) :
    e ≠ .lossDetected t0 y := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_icmp {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t0 ic := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_report {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (rep : Report) :
    e ≠ .report t0 rep := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_user {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (c : UserCall) :
    e ≠ .user t0 c := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_cwr {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .wire (.cwndReduced t0) := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

private theorem rs_ne_timeout {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .wire (.closed t0 .timeout) := by
  rcases he with rfl | rfl | ⟨c, rfl, hc⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h; rcases hc with hc | hc | hc <;> cases hc

private theorem rs_ne_userClose {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .wire (.closed t0 .userClose) := by
  rcases he with rfl | rfl | ⟨c, rfl, hc⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h; rcases hc with hc | hc | hc <;> cases hc

private theorem rs_sent_rst {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) {x : Tx} {m : SendMore} (hx : e = .sent x m) :
    x = abortRstTx net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t ∧
    m = abortRstMore cfg p.localSocket.address tr := by
  rcases he with rfl | rfl | ⟨_, rfl, _⟩
  · cases hx
  · cases hx; exact ⟨rfl, rfl⟩
  · cases hx

private theorem mem_proj_of_mem_wire {tr : List (Entry Message)} {ev : Event}
    (h : Entry.wire ev ∈ tr) : ev ∈ proj tr :=
  List.mem_filterMap.mpr ⟨.wire ev, h, rfl⟩

private theorem abortRstTx_not_streamSend (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (a : Agreed) (p : List Event) :
    streamSend a p (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  simp [streamSend, hf]

private theorem abortRstTx_not_newData (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (a : Agreed) (p : List Event) :
    newData a p (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  have hdata := (abortRstTx_seg net sp dp seqNo t).2.2.1
  simp [newData, streamSend, hf, hdata]

private theorem abortRstTx_not_bareAck (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (a : Agreed) (p : List Event) :
    bareAck a p (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  simp [bareAck, hf]

private theorem abortRstTx_not_keepAlive (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (st : SndState) :
    keepAliveForm st (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  simp [keepAliveForm, hf]

theorem endpointTraceUntimed_snoc_reclaimStep {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hend : ended (proj tr) = false)
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [e])))
    (hloc_fits : ∀ y ∈ tr,
      (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
      (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address))
    (hopen_loc : ∀ (i t0 : Nat) (c : UserCall) (l : Address), tr[i]? = some (Entry.user t0 c) →
      ((∃ b r, c = UserCall.openActive (some l) b r) ∨
        c = UserCall.openPassive (some l)) →
      (∃ x m, e = Entry.sent x m) → p.localSocket.address = l)
    (hreclaimed_after_icmp :
      ((∃ x m, e = Entry.sent x m) ∨ e = Entry.wire (Event.closed t .abort)) →
      ∃ j < tr.length, ∃ t', tr[j]? = some (Entry.reclaimed t') ∧
        ∀ i ti ic, tr[i]? = some (Entry.icmp ti ic) → i < j)
    (habort_call_ok : tr.any Entry.abortCall = true →
      match e with
      | .sent x _ => x.seg.header.flags.rst = true
      | .received _ _ => False
      | .wire (.closed _ c) => c = .abort
      | _ => True) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened := by
  have hnr : e.isReaction = false := rs_isReaction_false he
  have hte : e.time = t := rs_time he
  rcases hnp with ⟨hnp1, hnp2, hnp3, hnp4, hnp5, hnp6, hnp7, hnp8, hnp9, hnp10, hnp11, hnp12⟩
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer, hChallenge, hIsn⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, hvalid',
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ShapeOk
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rcases he with rfl | rfl | ⟨c, rfl, _⟩ <;> trivial
  -- 2. EntryTimesOk
  · intro i j hij x y hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x y hi hj
    · by_cases heqj : j = tr.length
      · subst heqj; simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        rw [hte]; exact htime x (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 6. RttClearOk
  · unfold RttClearOk; rw [forall_snoc]; refine ⟨hRttClear, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
  -- 7. RetransmitTimingOk
  · unfold RetransmitTimingOk; rw [forall_snoc]; refine ⟨hRetrans, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only
      intro _ y hret
      simp [retransmits, abortRstTx_not_streamSend] at hret
    · trivial
  -- 8. TimeoutResendOk
  · intro i j t0 hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt hltj] at hj
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := by
        intro k hk1 hk2 r m' hk hact
        exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
      obtain ⟨k, y, n, hk1, hk2, hk, hss, hocc⟩ :=
        hTimeoutResend i j t0 hij hi hout x m hj hsack hmid' hltuna hdata hret z hz
      exact ⟨k, y, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
        by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
    · by_cases heqj : j = tr.length
      · subst heqj; simp at hj
        obtain ⟨rfl, _⟩ := rs_sent_rst he hj
        have hda := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).2.2.1
        exact absurd hda hdata
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 9. RttSamplesOk
  · intro k t0 r hk
    obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (rs_ne_rtt he t0 r)
    obtain ⟨j, x, m, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t0 r hk'
    refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig
    · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno
    · rw [take_snoc_of_le (by omega)]; exact hacks
    · rcases hdisj with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts, hticks⟩
      · left
        refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
          by rw [take_snoc_of_le (by omega)]; exact hss,
          by rw [take_snoc_of_le (by omega)]; exact hocc,
          hdt, by rw [take_snoc_of_le (by omega)]; exact hok⟩
      · right
        exact ⟨by rw [take_snoc_of_le (by omega)]; exact hts, hticks⟩
  -- 10. RttPerRttOk
  · intro i j s n x m hij hre hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rs_ne_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t0, r, hk⟩ := hnp10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t0, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  -- 11. R1Ok
  · intro i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt hltj] at hj
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss1
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss2 hreach hpa ⊢
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false := by
        intro k hk1 hk2 w o hk hssk
        exact hmid k hk1 hk2 w o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
          (by rw [take_snoc_of_le (by omega)]; exact hssk)
      obtain ⟨⟨k1, t1, hk1a, hk1b, hk1⟩, hrep⟩ := hR1 i j x m z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, hk1a, hk1b, by rw [getElem?_snoc_lt (by omega)]; exact hk1⟩, fun hron => ?_⟩
      obtain ⟨k2, t2, hk2a, hk2b, hk2⟩ := hrep hron
      have hltk2 : k2 < tr.length := Nat.lt_trans (hk2a.elim (·.1) (·.1)) hltj
      have hss_snoc := sameR1Stall_of_take_eq a tr (tr ++ [e]) y k2 j
        (take_snoc_of_le (Nat.le_of_lt hltj)).symm hk2a
      exact ⟨k2, t2, hss_snoc, by rw [take_snoc_of_le (Nat.le_of_lt hltk2)]; exact hk2b,
        by rw [getElem?_snoc_lt hltk2]; exact hk2⟩
    · by_cases heqj : j = tr.length
      · subst heqj; simp at hj
        obtain ⟨rfl, _⟩ := rs_sent_rst he hj
        rw [abortRstTx_not_streamSend] at hss2; cases hss2
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 12. R2Ok
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y hocc hout r2 hr2
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj
          obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          rw [abortRstTx_not_streamSend] at hss; cases hss
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i t0 hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_timer he t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      have hi1 := hnp6 i t0 hi' y hy r2 hr2 hreach hpa
      obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t0 hi' hi1 y hy r2 hr2 hreach hpa
      have hltk : k < tr.length := by
        rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
      rcases hk with hk | ⟨hp, hpo, hk⟩
      · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
      · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
          by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 13. TimeoutCloseOk
  · intro i t0 cause hcause hi
    have hne_c : e ≠ .wire (.closed t0 cause) := by
      intro heq
      rcases he with rfl | rfl | ⟨c, rfl, hc⟩
      · cases heq
      · cases heq
      · rcases hcause with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> cases heq
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi hne_c
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t0 cause hcause hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- 14. KeepAliveOk
  · unfold KeepAliveOk; rw [forall_snoc]; refine ⟨hKeepAlive, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only; intro hka; rw [abortRstTx_not_keepAlive] at hka; cases hka
    · trivial
  -- 15. CongestionRecordsOk
  · unfold CongestionRecordsOk; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [forall_snoc]; refine ⟨hCongRec.1, ?_⟩
      rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
    · intro i t0 hi hest hcn hout hprobe j x m hij hj hss hdata
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hcn hout hprobe ⊢
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
        obtain ⟨k, t', c, hk1, hk2, hk, hcw, hss2⟩ := hCongRec.2.1 i t0 hi hest hcn hout hprobe j x m hij hj hss hdata
        exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw, hss2⟩
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          have hda := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).2.2.1
          exact absurd hda hdata
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hacks hrec hep hpc
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
        obtain ⟨k, t', c, hk1, hk2, hk, hcw⟩ := hCongRec.2.2.1 i x m hi hacks hrec hep pc hpc j s n hij hj hss hdata
        exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hcw⟩
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          have hda := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).2.2.1
          exact absurd hda hdata
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i ti lim hi pc hpc hcap j x m hij hj hss hdata
      by_cases hltj : j < tr.length
      · have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [getElem?_snoc_lt hltj] at hj
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hpc
        rw [take_snoc_of_le (by omega : i + 1 ≤ tr.length)] at hcap
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
        obtain ⟨k, tk, c, hik, hkj, hk⟩ := hCongRec.2.2.2 i ti lim hi pc hpc hcap j x m hij hj hss hdata
        exact ⟨k, tk, c, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · by_cases heqj : j = tr.length
        · subst j
          simp at hj
          obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          exact (hdata (abortRstTx_seg net p.localSocket.port p.remoteSocket.port
            (sndState a (proj tr)).nxt t).2.2.1).elim
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj
          cases hj
  -- 16. CaPerRttOk
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rs_ne_received he x m)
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
    intro k hk; rw [List.mem_filter] at hk
    have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
    rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
  -- 17. CwndBoundOk
  · unfold CwndBoundOk; rw [forall_snoc]; refine ⟨hCwndBound, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only; intro hss; rw [abortRstTx_not_streamSend] at hss; cases hss
    · trivial
  -- 18. EceTimerOk
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
        obtain ⟨k, t0, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
        refine ⟨k, t0, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
        have hre_le := reactionEnd_le_length tr i hlti
        unfold rtoAtReaction at hdt ⊢
        rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
        exact hdt
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          simp [newOctets, abortRstTx_not_streamSend] at hnew
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i x m hi hact hece hecn hred c hcn hcw k t0 hik hk hno
      have hltk := ecnHoldExpiry_snoc_lt hk (by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> rfl)
      have hk' := hk
      rw [getElem?_snoc_lt hltk] at hk'
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t0 hik hk' hno'
      have hre_le := reactionEnd_le_length tr i hlti
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr, take_snoc_of_le hre_le]
      exact hdt
  -- 19. EcnResponseOk
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt hltj] at hj
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
      obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
        hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
      exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
    · by_cases heqj : j = tr.length
      · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
        have hda := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).2.2.1
        exact absurd hda hdata
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 20. CwndReducedOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t0 c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
        obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t0 c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
        exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          rw [abortRstTx_not_newData] at hnew; cases hnew
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i t0 hi hest hect hflight hprobe j x m hij hj hnsyn hnew hnpb
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect hflight hprobe
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
        obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t0 hi hest hect hflight hprobe j x m hij hj hnsyn hnew hnpb
        exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          rw [abortRstTx_not_newData] at hnew; cases hnew
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
        rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
        obtain ⟨k, t', hk1, hk2, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
        exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          rw [abortRstTx_not_newData] at hnew; cases hnew
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_cwr he t0)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t0 hi'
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
  · intro i hi_lt
    have hlti : i < tr.length := by simp at hi_lt; omega
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      rw [getElem?_snoc_lt hlti] at hi
      have hi1 := hnp1 i x m hi hact
      obtain ⟨k, t0, hresp, hk⟩ := (hCloseRep i hi1).1 x m hi hact
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t0, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk, take_snoc_of_le (by omega)]; exact hk⟩
    · intro t0 c hi hc
      rw [getElem?_snoc_lt hlti] at hi
      have hi1 := hnp2 i t0 c hi hc
      obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t0 c hi hc
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
        by rw [getElem?_snoc_lt hltk]; exact hk⟩
  -- 22. UrgentReportOk
  · intro i x m hi hre hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t0, n, hik, hkre, hk, hn⟩ := hnp3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t0, n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  -- 23. SendUrgentOk
  · unfold SendUrgentOk; rw [forall_snoc]; refine ⟨hSendUrg, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only
      have hf := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).1
      intro hurg; simp [hf] at hurg
    · trivial
  -- 24. WindowUpdateBackedOk
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
      rw [take_snoc_of_le (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
        intro k hk1 hk2 y o hk
        exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
      exact hWndUpd i x m hi hba hwu hall j t0 n hji hj hack hnsyn hnrst hmid'
    · by_cases heqi : i = tr.length
      · subst heqi; simp at hi; obtain ⟨rfl, _⟩ := rs_sent_rst he hi
        rw [abortRstTx_not_bareAck] at hba; cases hba
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 25. UserCallsStateOk
  · unfold UserCallsStateOk; rw [forall_snoc]; refine ⟨hUserState, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
  -- 26. OpenOk
  · refine ⟨?_, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_user he t0 c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t0 c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem
            obtain ⟨_, rfl⟩ := rs_sent_rst he hmem.symm
            show p.localSocket.address = l
            exact hopen_loc i t0 c l hi' hl ⟨_, _, hmem.symm⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (rs_ne_received he x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        by_cases hltj : j < tr.length
        · rw [getElem?_snoc_lt hltj] at hj
          have hnosyn' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false := by
            intro k hk1 hk2 y n hk
            exact hnosyn k hk1 hk2 y n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
          obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj hsyn hnosyn'
          exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
            fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
        · by_cases heqj : j = tr.length
          · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
            have hf := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).1
            simp [hf] at hsyn
          · have : (tr ++ [e]).length ≤ j := by simp; omega
            rw [List.getElem?_eq_none this] at hj; cases hj
    · intro i t0 c err hi l b r hc0 hinv j x m hij hj hsyn
      by_cases hltj : j < tr.length
      · rw [getElem?_snoc_lt hltj] at hj
        have hlti : i < tr.length := by omega
        rw [getElem?_snoc_lt hlti] at hi
        obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t0 c err hi l b r hc0 hinv j x m hij hj hsyn
        exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
      · by_cases heqj : j = tr.length
        · subst heqj; simp at hj; obtain ⟨rfl, _⟩ := rs_sent_rst he hj
          have hf := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).1
          simp [Segment.isInitialSyn, Segment.isSyn, hf] at hsyn
        · have : (tr ++ [e]).length ≤ j := by simp; omega
          rw [List.getElem?_eq_none this] at hj; cases hj
  -- 27. PushOk
  · unfold PushOk; intro hpf; rw [forall_snoc]; refine ⟨hPush hpf, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only; intro hss _; simp [newOctets, abortRstTx_not_streamSend] at hss
    · trivial
  -- 28. IcmpOk
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i t0 c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_report he t0 (.icmp false 4 c))
      exact hIcmp.1.1 i t0 c hi'
    · intro i t0 ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_icmp he t0 ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        have hi1 := hnp4 i t0 ic hi' hsoft hfl hrep
        obtain ⟨t', ht'⟩ := (hIcmp.1.2 i t0 ic hi' hi1).1 hsoft hfl hrep
        exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          have hs := (hIcmp.1.2 i t0 ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨fun x m hk hact => ?_, fun t' hk => ?_⟩
          · rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs.1 x m hk hact
          · rw [getElem?_snoc_lt hltk] at hk
            exact hs.2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => ?_, fun t' hk => ?_⟩
            · simp at hk
              obtain ⟨j, hjl, trc, hj, hij⟩ := hreclaimed_after_icmp (Or.inl ⟨x, m, hk⟩)
              obtain ⟨trp, rep, hrep⟩ := hmid j (hij i t0 ic hi') hjl
              rw [getElem?_snoc_lt hjl, hj] at hrep; cases hrep
            · simp at hk
              have hteq : t' = t := by
                have := congrArg Entry.time hk; simp [hte] at this; exact this.symm
              subst hteq
              obtain ⟨j, hjl, trc, hj, hij⟩ := hreclaimed_after_icmp (Or.inr hk)
              obtain ⟨trp, rep, hrep⟩ := hmid j (hij i t0 ic hi') hjl
              rw [getElem?_snoc_lt hjl, hj] at hrep; cases hrep
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
    · exact hIcmp.2.append_neutral [e]
        (fun i ti ie => by cases i <;> simp [rs_ne_icmp he])
        (fun i ti lim => by
          cases i <;> simp
          rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> simp)
  -- 29. IpFieldsOk
  · unfold IpFieldsOk; rw [forall_snoc]; refine ⟨hIpFields, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · exact abortRstMore_ipFields cfg p.localSocket.address tr
    · trivial
  -- 30. LossRecoveryOk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t0 y hi hre hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_loss he t0 y)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp7 i t0 y hi' hep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · exact recoveryRoundOk_snoc_noStreamSend hLossRec.2.1 (fun x m h => by
        obtain ⟨rfl, _⟩ := rs_sent_rst he h
        exact abortRstTx_not_streamSend _ _ _ _ _ _ _)
    · intro i x m hi hrep _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_received he x m)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hnp8 i x m hi' hrep
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t0 c hrek hk hcub hmid pc hpc
      obtain ⟨hltk, hk'⟩ := lt_length_of_getElem?_snoc_ne hk (rs_ne_cong he t0 c)
      have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [reactionEnd_snoc_nonReaction tr e i hlti hnr] at hrek
      rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hj1 hj2 e' hj
        have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
            (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k t0 c hrek hk' hcub hmid' pc hpc
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (rs_ne_received he x' m')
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
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hk1 hk2 e' hk
        have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          exact hm (by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hle) pc'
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
      intro k hk; rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · intro i t0 y hi hre
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_loss he t0 y)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hnp9 i t0 y hi' hcond
      have hre_le := reactionEnd_le_length tr i hlti
      exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
        by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
        rw [List.length_append, List.length_singleton]
        refine Nat.le_trans (Nat.le_of_eq ?_) (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        congr 1
        rw [List.range_succ, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, take_snoc_of_le (Nat.le_refl _), List.take_length]
        rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;>
          (simp only [abortRstTx_not_streamSend, Bool.and_false, Bool.false_and,
             Bool.false_eq_true, ↓reduceIte, List.append_nil];
           apply List.filter_congr; intro k hk; rw [List.mem_range] at hk;
           rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)])
      · by_cases heqi : i = tr.length
        · subst heqi; simp at hi
          obtain ⟨rfl, _⟩ := rs_sent_rst he hi
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length, abortRstTx_not_streamSend] at hss
          cases hss
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
  -- 31. LocalAddressOk
  · intro i j x m hij hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt hltj] at hj
      have hlti : i < tr.length := by omega
      obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj
      exact ⟨fun w n hi => hs w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
        fun w n hi => hr w n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
    · by_cases heqj : j = tr.length
      · subst heqj; simp at hj
        obtain ⟨_, rfl⟩ := rs_sent_rst he hj
        refine ⟨fun w n hi => ?_, fun w n hi => ?_⟩
        · rw [getElem?_snoc_lt hij] at hi
          exact ((hloc_fits _ (List.mem_of_getElem? hi)).1 w n rfl).symm
        · rw [getElem?_snoc_lt hij] at hi
          exact ((hloc_fits _ (List.mem_of_getElem? hi)).2 w n rfl).symm
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  -- 32. ReturnRouteOk
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem
      exact absurd hmem.symm (rs_ne_received he x m)
  -- 33. SendDataOk
  · unfold SendDataOk; rw [forall_snoc]; refine ⟨hSendData, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only; intro hss; rw [abortRstTx_not_streamSend] at hss; cases hss
    · trivial
  -- 34. SendAfterCloseOk
  · unfold SendAfterCloseOk; rw [forall_snoc]; refine ⟨hSendAfterClose, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
  -- 35. FinAfterCloseOk
  · unfold FinAfterCloseOk; rw [forall_snoc]; refine ⟨hFinAfterClose, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · dsimp only; intro hfin
      have hf := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t).1
      simp [hf] at hfin
    · trivial
  -- 36. AbortCallOk
  · unfold AbortCallOk; rw [forall_snoc]; exact ⟨hAbortCall, habort_call_ok⟩
  -- 37. ReceiveDataOk
  · unfold ReceiveDataOk; rw [forall_snoc]; refine ⟨hRecvData, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
  -- 38. AbortCloseOk (no .closed in tr since ended = false!)
  · intro i t0 hi
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      exact False.elim (not_mem_closed_of_ended_false hend t0 .abort (mem_proj_of_mem_wire (List.mem_of_getElem? hi)))
    · by_cases heqi : i = tr.length
      · subst heqi; simp at hi
        have hteq : t0 = t := by
          have := congrArg Entry.time hi; simp [hte] at this; exact this.symm
        subst hteq
        obtain ⟨j, hjl, t', hj, _⟩ := hreclaimed_after_icmp (Or.inr hi)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hjl, t', by rw [getElem?_snoc_lt hjl]; exact hj⟩))))
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 39. RefusedOk
  · unfold RefusedOk; rw [forall_snoc]; refine ⟨hRefused, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
  -- 40. CloseCallOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_userClose he t0)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t0 hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t0 hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_user he t0 .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hnp5 i t0 hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t0 hi' hlive hph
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
    rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> trivial
  -- 42. SynRequiresOpenOk
  · unfold SynRequiresOpenOk; rw [forall_snoc]; refine ⟨hSynReq, ?_⟩
    rcases he with rfl | rfl | ⟨_, rfl, _⟩
    · trivial
    · have flags := (abortRstTx_seg net p.localSocket.port p.remoteSocket.port
          (sndState a (proj tr)).nxt t).1
      simp [Segment.isInitialSyn, Segment.isSyn, flags]
    · trivial
  -- 43. UserTimeoutOk
  · refine ⟨?_, ?_⟩
    · intro i t0 hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_timer he t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := hnp11 i t0 hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t0 hi' hexp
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
    · intro i t0 hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_timeout he t0)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      obtain ⟨k, t', hk, hresp⟩ := hnp12 i t0 hi' hexp
      have hltk : k < tr.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
      refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
      rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
      · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
          by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
  -- 44. ReportSoundOk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t0 r hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (rs_ne_report he t0 r)
      have hsound := hRepSound i t0 r hi'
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
      | abandoned n =>
        obtain ⟨j, x, m, hresp, hj, hact, hrstq, hposq, hleq⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hrstq,
          by rw [take_snoc_of_le (by omega)]; exact hposq,
          by rw [take_snoc_of_le (by omega)]; exact hleq⟩
    · apply timestampOfferOk_snoc _ (fun x m h => (rs_ne_received he x m h).elim) hTsOffer
      intro x m h
      obtain ⟨rfl, _⟩ := rs_sent_rst he h
      rw [Segment.isSynAck, (abortRstTx_seg net p.localSocket.port p.remoteSocket.port
        (sndState a (proj tr)).nxt t).1]
      rfl
    · exact hChallenge.snoc_nonReceive (rs_ne_received he)
    · intro fresh pe member
      rw [prefixes_snoc, List.mem_append] at member
      rcases member with old | added
      · exact hIsn fresh pe old
      · rw [List.mem_singleton] at added
        subst pe
        rcases he with rfl | rfl | ⟨_, rfl, _⟩
        · trivial
        · exact fun h => by
            rw [(abortRstTx_seg net p.localSocket.port p.remoteSocket.port
              (sndState a (proj tr)).nxt t).1] at h
            cases h
        · trivial

/-! ## `NoPendingEndpointObligations` preservation across `.reclaimed`, `.sent abortRstTx`, `.closed .abort`, `.report` -/

private theorem noPending_snoc_nonClosed_nonSoft {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hnr : e.isReaction = false)
    (hne_rx : ∀ x m, e ≠ .received x m)
    (hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c))
    (hne_ic : ∀ t0 ic, ic.soft = true → e ≠ .icmp t0 ic)
    (hne_us : ∀ t0 c, e ≠ .user t0 c)
    (hne_tm : ∀ t0, e ≠ .timerExpired t0)
    (hne_ld : ∀ t0 y, e ≠ .lossDetected t0 y) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened := by
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_rx x m)
    have := h1 i x m hi' hact; simp; omega
  · intro i t0 c hi hc
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_cl t0 c)
    have := h2 i t0 c hi' hc; simp; omega
  · intro i x m hi hact
    dsimp only
    intro hest hfin uOff hu hlt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_rx x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hlt hup ⊢
    obtain ⟨k, t0, n, hik, hkre, hk, hn⟩ := h3 i x m hi' hact hest hfin uOff hu hlt hup
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t0, n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · intro i t0 ic hi hsoft hfl hrep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_ic t0 ic hsoft)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi' hsoft hfl hrep; simp; omega
  · intro i t0 hi hlive hph
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_us t0 .close)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi' hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t0 hi y hy r2 hr2 hreach hpa
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_tm t0)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t0 hi' y hy r2 hr2 hreach hpa; simp; omega
  · intro i t0 y hi hep
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_ld t0 y)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t0 y hi' hep
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i x m hi hrep
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_rx x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h8 i x m hi' hrep
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i t0 y hi
    dsimp only
    intro hcond
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_ld t0 y)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := h9 i t0 y hi' hcond
    have hre_le := reactionEnd_le_length tr i hlti
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlti hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
  · intro i j s n x m hij hi hj hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (hne_rx x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj' hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · intro i t0 hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_tm t0)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi' hexp; simp; omega
  · intro i t0 hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (hne_cl t0 .timeout)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi' hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩

theorem noPending_snoc_nonClosed {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hnr : e.isReaction = false)
    (hne_rx : ∀ x m, e ≠ .received x m)
    (hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c))
    (hne_ic : ∀ t0 ic, e ≠ .icmp t0 ic)
    (hne_us : ∀ t0 c, e ≠ .user t0 c)
    (hne_tm : ∀ t0, e ≠ .timerExpired t0)
    (hne_ld : ∀ t0 y, e ≠ .lossDetected t0 y) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened :=
  noPending_snoc_nonClosed_nonSoft hnp hnr hne_rx hne_cl
    (fun t0 ic _ => hne_ic t0 ic) hne_us hne_tm hne_ld

/-- A non-soft ICMP arrival creates no pending soft-error report obligation. -/
theorem noPending_snoc_nonSoftIcmp {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (t : Nat) (ie : IcmpError Message) (hsoft : ie.soft = false) :
    NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie]) reopened := by
  refine noPending_snoc_nonClosed_nonSoft hnp rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) ?_
    (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
  intro t0 ic soft same
  cases same
  rw [hsoft] at soft
  cases soft

#print axioms abortRstMore_ipFields
#print axioms endpointTraceUntimed_snoc_reclaimStep
#print axioms noPending_snoc_nonClosed

end TcpLayerTopDataReclaim
