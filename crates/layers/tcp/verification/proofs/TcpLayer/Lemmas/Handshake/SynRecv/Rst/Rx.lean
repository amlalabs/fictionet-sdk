import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished

/-! # The bad-ACK arrival itself (`RxAction.replyRst`), read by each observer

The arrival half of `CallsEv.connRstOwe`: a `.received x` with
`x.d.action = .replyRst` is not processed (RFC 9293 §3.10.7.3 / §3.10.7.4: the
reset is formed and sent, the segment is dropped), so it ends nothing, makes no
user call, and leaves the settings, the listening state and the open
connection as they were. With `IsNonProcessReply` (`.replyAck`,
`.dropSilent`) these are `TcpLayerTopDataArriveRfcCore`'s; here for
`.replyRst`:

* `ended_snoc_replyRst_rx`, `awaitingRstClose_snoc_replyRst_rx`;
* `settings_observers_snoc_replyRst`, `connectionLive_snoc_replyRst`;
* `noPendingEndpointObligations_snoc_replyRst`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataArriveRfcCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstRx

variable {Message : Type}

theorem ended_snoc_replyRst_rx (p : List Event) (x : Rx) (hact : x.d.action = .replyRst) :
    ended (p ++ [.received x]) = ended p := by
  rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hact]; simp

theorem awaitingRstClose_snoc_replyRst_rx (p : List Event) (x : Rx) (hact : x.d.action = .replyRst) :
    awaitingRstClose (p ++ [.received x]) = false := by
  rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl

theorem settings_observers_snoc_replyRst (cfg : EndpointConfig)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore) (hact : x.d.action = .replyRst) :
    nagleOn cfg (tr ++ [.received x m]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.received x m]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.received x m]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.received x m]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.received x m]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.received x m]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.received x m]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.received x m]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.received x m]) = openedPassively tr ∧
    listening (tr ++ [.received x m]) = listening tr ∧
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [.received x m]) f = lastCall tr f :=
    fun f => TcpLayerTopHandshakePreEstRxTrace.lastCall_snoc_rx tr x m f
  have readSettings (defaults : Settings) :
      Settings.read defaults (tr ++ [.received x m]) = Settings.read defaults tr :=
    TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser defaults tr (.received x m)
      (fun _ _ impossible => nomatch impossible)
  simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow, ttlNow,
    settingsNow, readSettings, openedPassively, hlc, true_and]
  refine ⟨?_, ?_, ?_⟩
  · unfold listening
    rw [hlc, proj_snoc_received, ended_snoc_replyRst_rx _ _ hact,
        peerSyn_snoc_nonProcess _ _ hne, ourSyns_snoc_received]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

theorem connectionLive_snoc_replyRst (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .replyRst) :
    connectionLive a (tr ++ [.received x m]) reopened = connectionLive a tr reopened := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  unfold connectionLive
  rw [proj_snoc_received, ended_snoc_replyRst_rx _ _ hact, phase_snoc_nonProcess _ _ _ hne,
    List.any_append]
  simp [Entry.openCall]

private theorem outstanding_lt32_una_false (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding inRange32 at hout
  simp only [Bool.and_eq_true, Option.any_eq_true] at hout
  have hf := hflt hout.1
  obtain ⟨d, hd, hdlt⟩ := hout.2
  have hy : y.toNat < 4294967296 := y.toBitVec.isLt
  have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
  simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
    SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
    and_self, ↓reduceIte, Option.some.injEq] at hd
  rw [TcpLayerArrive.lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

theorem noPendingEndpointObligations_snoc_replyRst {cookie : Bool}    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (x : Rx) (m : RecvMore) (h : x.d.action = .replyRst)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie) := by
  have hne : x.d.action ≠ .process := by rw [h]; decide
  have hne_rst : x.d.action ≠ .reset := by rw [h]; decide
  have hnr : (Entry.received x m : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h6p, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x' m' hi hact
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      have := h1 i x' m' hi hact; simp; omega
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne_rst
  · intro i t c hi hc
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    have := h2 i t c hi hc; simp; omega
  · intro i x' m' hi hact
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      dsimp only
      rw [take_snoc_of_le (Nat.le_of_lt hlt)]
      intro hest hfin uOff hu hlt_u hup
      obtain ⟨k, t, n, hik, hkr, hk, hn⟩ := h3 i x' m' hi hact hest hfin uOff hu hlt_u hup
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
        by rw [getElem?_snoc_lt hkl]; exact hk, hn⟩
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne
  · intro i t e hi hs hinf hrep
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinf hrep
    have := h4 i t e hi hs hinf hrep; simp; omega
  · intro i t hi hlive hph
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t hi y heo r2 hr2 hreach hpa
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at heo hr2 hreach hpa
    have := h6 i t hi y heo r2 hr2 hreach hpa; simp; omega
  · intro i t hi r2 hr2 hreach hpa
    have hlt := hi.expired.elim (fun hi => (lt_length_of_getElem?_snoc_ne hi nofun).1)
      fun hi => (lt_length_of_getElem?_snoc_ne hi nofun).1
    replace hi := (probeTimedOut_append hlt).mp hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hr2 hpa
    rw [take_snoc_of_le (Nat.succ_le_of_lt hlt)] at hreach
    have := h6p i t hi r2 hr2 hreach hpa; simp; omega
  · intro i t y hi hnone
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hnone ⊢
    obtain ⟨k, t', c, hik, hkr, hk, hss⟩ := h7 i t y hi hnone
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
      by rw [getElem?_snoc_lt hkl]; exact hk, hss⟩
  · intro i x' m' hi hrep
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
      obtain ⟨k, t, c, hik, hkr, hk, hcw⟩ := h8 i x' m' hi hrep
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
        by rw [getElem?_snoc_lt hkl]; exact hk, hcw⟩
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi
      rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hrep
      rw [(cong_observers_snoc_nonProcess a tr x m hne).2.2.2.2.1] at hrep; cases hrep
  · intro i t y hi
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    dsimp only
    intro hcond
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkr, hk, hpc, h1', h2', h3', h4'⟩ := h9 i t y hi hcond
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
      by rw [getElem?_snoc_lt hkl]; exact hk, hpc, h1', h2', h3', h4'⟩
  · intro i j s n x' m' hij hi hj hck hss hso hout sample
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hlej : j ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hlej with hltj | heqj
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      rw [take_snoc_of_le (by omega)] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hout
      rw [take_snoc_of_le (by omega)] at hout
      have oldSample := (rttSamplingPossible_append a tr [.received x m] i j hltj).mp sample
      obtain ⟨k, hik, hkr, t, r, hk⟩ := h10 i j s n x' m' hij hi hj hck hss hso hout oldSample
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr j hltj)
      exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr _ j hltj hnr]; exact hkr,
        t, r, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · subst heqj; simp at hj; obtain ⟨rfl, rfl⟩ := hj
      rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hout
      have htake_full : (tr ++ [Entry.received x m]).take (tr.length + 1) = tr ++ [Entry.received x m] :=
        List.take_of_length_le (by simp)
      rw [htake_full, proj_snoc_received, sndState_snoc_nonProcess a (proj tr) x hne] at hout
      obtain ⟨y, _, hout_y, hlt_y⟩ := hout
      exact False.elim (outstanding_lt32_una_false _ y hflt hout_y hlt_y)
  · intro i t hi hut
    have hlt : i < tr.length := by
      rcases hi with hi | hi <;>
        exact (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
    have := h11 i t hi hut; simp; omega
  · intro i t hi hut
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi hut
    have hkl : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, t', by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
    rcases hresp with h1' | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr _ i k (Nat.le_of_lt hkl)]; exact h1')
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr _ j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr _ j k (Nat.le_of_lt hkl)]; exact hr2⟩

#print axioms settings_observers_snoc_replyRst
#print axioms noPendingEndpointObligations_snoc_replyRst

end TcpLayerTopHandshakeSynRecvRstRx
