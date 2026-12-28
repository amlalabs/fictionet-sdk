import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataReclaimCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataReclaim

variable {Message : Type}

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
  e = .sent (abortRstTx net p.localSocket.port p.remoteSocket.port (emptySeq a (proj tr)) t)
            (abortRstMore cfg p.localSocket.address tr) ∨
  ∃ c, e = .wire (.closed t c) ∧ (c = .abort ∨ c = .finished ∨ c = .timeWaitDone)

theorem rs_isReaction_false {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) : e.isReaction = false := by
  rcases he with rfl | rfl | ⟨c, rfl, _⟩ <;> rfl

theorem rs_time {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) : e.time = t := by
  rcases he with rfl | rfl | ⟨c, rfl, _⟩ <;> rfl

theorem rs_ne_received {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_timer {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .timerExpired t0 := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_rtt {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 r : Nat) :
    e ≠ .rtt t0 r := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_cong {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (c : CongestionVars) :
    e ≠ .congestion t0 c := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_loss {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (y : UInt32) :
    e ≠ .lossDetected t0 y := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_icmp {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t0 ic := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_report {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (rep : Report) :
    e ≠ .report t0 rep := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_user {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) (c : UserCall) :
    e ≠ .user t0 c := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_cwr {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .wire (.cwndReduced t0) := by rcases he with rfl | rfl | ⟨_, rfl, _⟩ <;> intro h <;> cases h

theorem rs_ne_timeout {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .wire (.closed t0 .timeout) := by
  rcases he with rfl | rfl | ⟨c, rfl, hc⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h; rcases hc with hc | hc | hc <;> cases hc

theorem rs_ne_userClose {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) (t0 : Nat) :
    e ≠ .wire (.closed t0 .userClose) := by
  rcases he with rfl | rfl | ⟨c, rfl, hc⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h; rcases hc with hc | hc | hc <;> cases hc

theorem rs_sent_rst {cfg : EndpointConfig} {net : Network} {p : Lookup.Pair Address}
    {a : Agreed} {tr : List (Entry Message)} {t : Nat} {e : Entry Message}
    (he : IsReclaimStep cfg net p a tr t e) {x : Tx} {m : SendMore} (hx : e = .sent x m) :
    x = abortRstTx net p.localSocket.port p.remoteSocket.port (emptySeq a (proj tr)) t ∧
    m = abortRstMore cfg p.localSocket.address tr := by
  rcases he with rfl | rfl | ⟨_, rfl, _⟩
  · cases hx
  · cases hx; exact ⟨rfl, rfl⟩
  · cases hx

theorem mem_proj_of_mem_wire {tr : List (Entry Message)} {ev : Event}
    (h : Entry.wire ev ∈ tr) : ev ∈ proj tr :=
  List.mem_filterMap.mpr ⟨.wire ev, h, rfl⟩

theorem abortRstTx_not_streamSend (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (a : Agreed) (p : List Event) :
    streamSend a p (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  simp [streamSend, hf]

theorem abortRstTx_not_newData (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (a : Agreed) (p : List Event) :
    newData a p (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  have hdata := (abortRstTx_seg net sp dp seqNo t).2.2.1
  simp [newData, streamSend, hf, hdata]

theorem abortRstTx_not_bareAck (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (a : Agreed) (p : List Event) :
    bareAck a p (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  simp [bareAck, hf]

theorem abortRstTx_not_keepAlive (net : Network) (sp dp : UInt16) (seqNo : UInt32) (t : Nat)
    (st : SndState) :
    keepAliveForm st (abortRstTx net sp dp seqNo t).seg = false := by
  have hf := (abortRstTx_seg net sp dp seqNo t).1
  simp [keepAliveForm, hf]

/-! ## `NoPendingEndpointObligations` preservation across `.reclaimed`, `.sent abortRstTx`, `.closed .abort`, `.report` -/

private theorem lt_or_eq_of_getElem?_snoc {tr : List (Entry Message)} {e y : Entry Message}
    {i : Nat} (h : (tr ++ [e])[i]? = some y) :
    (i < tr.length ∧ tr[i]? = some y) ∨ (i = tr.length ∧ e = y) := by
  by_cases lt : i < tr.length
  · exact Or.inl ⟨lt, by rwa [getElem?_snoc_lt lt] at h⟩
  · have bound := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at bound
    obtain rfl : i = tr.length := by omega
    exact Or.inr ⟨rfl, by simpa using h⟩

private theorem noPending_snoc_nonClosed_nonSoft {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hnr : e.isReaction = false)
    (hne_rx : ∀ x m, e ≠ .received x m)
    (hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c))
    (hne_ic : ∀ t0 ic, ic.soft = true → e ≠ .icmp t0 ic)
    (hne_us : ∀ t0 c, e ≠ .user t0 c)
    (hne_tm : ∀ t0, e ≠ .timerExpired t0)
    (probe : ∀ t0, e = .probeExpired t0 →
      (probePutOff a tr = false → ∀ r2, (windowThresholds cfg tr).2 = some r2 →
        windowProbesReached a (tr ++ [.probeExpired t0]) t0 r2 = true →
        windowProbesAnswered a tr = true) ∧
      userTimeoutExpiredAt a tr t0 = false)
    (hne_ld : ∀ t0 y, e ≠ .lossDetected t0 y) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened (cookie := cookie) := by
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, hpr, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i t0 hi r2 hr2 hreach hpa
    by_cases hlt : i < tr.length
    swap
    · rcases hi with ⟨hi, counts⟩ | ⟨hi, -⟩
      · obtain ⟨rfl, same⟩ := (lt_or_eq_of_getElem?_snoc hi).resolve_left fun old => hlt old.1
        subst same
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at counts hr2 hpa
        rw [List.take_of_length_le (by simp)] at hreach
        rw [(probe t0 rfl).1 counts r2 hr2 hreach] at hpa
        cases hpa
      · exact absurd (lt_length_of_getElem?_snoc_ne hi (hne_tm t0)).1 hlt
    rw [probeTimedOut_append hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hr2 hpa
    rw [take_snoc_of_le (Nat.succ_le_of_lt hlt)] at hreach
    have := hpr i t0 hi r2 hr2 hreach hpa; simp; omega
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
  · intro i j s n x m hij hi hj hck hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (hne_rx x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj' hck hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · intro i t0 hi hexp
    have hlt : i < tr.length := by
      rcases hi with hi | hi
      · exact (lt_length_of_getElem?_snoc_ne hi (hne_tm t0)).1
      · rcases lt_or_eq_of_getElem?_snoc hi with ⟨hlt, -⟩ | ⟨rfl, same⟩
        · exact hlt
        · subst same
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
            (probe t0 rfl).2] at hexp
          cases hexp
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi hexp; simp; omega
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

theorem noPending_snoc_nonClosed {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hnr : e.isReaction = false)
    (hne_rx : ∀ x m, e ≠ .received x m)
    (hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c))
    (hne_ic : ∀ t0 ic, e ≠ .icmp t0 ic)
    (hne_us : ∀ t0 c, e ≠ .user t0 c)
    (hne_tm : ∀ t0, e ≠ .timerExpired t0)
    (hne_ld : ∀ t0 y, e ≠ .lossDetected t0 y)
    (hne_pr : ∀ t0, e ≠ .probeExpired t0 := by intro _ h; cases h) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened (cookie := cookie) :=
  noPending_snoc_nonClosed_nonSoft hnp hnr hne_rx hne_cl
    (fun t0 ic _ => hne_ic t0 ic) hne_us hne_tm (fun t0 same => absurd same (hne_pr t0)) hne_ld

/-- An expiry of the probes' timer leaves nothing to do when neither R2 nor the user
timeout is reached at it. -/
theorem noPending_snoc_probeExpired {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (notR2 : probePutOff a tr = false → ∀ r2, (windowThresholds cfg tr).2 = some r2 →
      windowProbesReached a (tr ++ [.probeExpired t]) t r2 = true →
      windowProbesAnswered a tr = true)
    (notExpired : userTimeoutExpiredAt a tr t = false) :
    NoPendingEndpointObligations cfg a (tr ++ [.probeExpired t]) reopened (cookie := cookie) :=
  noPending_snoc_nonClosed_nonSoft hnp rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ same => by cases same; exact ⟨notR2, notExpired⟩) (fun _ _ h => by cases h)

/-- A non-soft ICMP arrival creates no pending soft-error report obligation. -/
theorem noPending_snoc_nonSoftIcmp {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (t : Nat) (ie : IcmpError Message) (hsoft : ie.soft = false) :
    NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie]) reopened (cookie := cookie) := by
  refine noPending_snoc_nonClosed_nonSoft hnp rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) ?_
    (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
  intro t0 ic soft same
  cases same
  rw [hsoft] at soft
  cases soft

#print axioms abortRstMore_ipFields
#print axioms noPending_snoc_nonClosed

end TcpLayerTopDataReclaim
