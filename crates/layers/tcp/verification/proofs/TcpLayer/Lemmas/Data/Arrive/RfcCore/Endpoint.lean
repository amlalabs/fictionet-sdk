import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Log.ProbeTimedOut

/-! # TcpLayerTopDataArriveRfcCore: endpoint-level observers of Entry.received and pending endpoint obligations -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## Endpoint-level observers (`Entry.received x m`) -/

theorem stream_calls_snoc_rx {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    sendStream (tr ++ [.received x m]) = sendStream tr ∧
    written (tr ++ [.received x m]) = written tr ∧
    sentNew a (tr ++ [.received x m]) = sentNew a tr ∧
    receivedStream (tr ++ [.received x m]) = receivedStream tr := by
  have hss : sendStream (tr ++ [.received x m]) = sendStream tr := by
    unfold sendStream; simp [List.filterMap_append]
  refine ⟨hss, ?_, ?_, ?_⟩
  · unfold written; rw [hss]
  · unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  · unfold receivedStream; simp [List.filterMap_append]

theorem acksNew_false_of_ne_process (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    acksNew a p x = false := by
  unfold acksNew
  rw [sndState_snoc_nonProcess a p x hne]
  exact lt32_self_false _

theorem isDuplicateAck_false_of_ne_process (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem cong_observers_snoc_nonProcess {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) :
    congestionNow (tr ++ [.received x m]) = congestionNow tr ∧
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.received x m]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.received x m]) = lossEpisode a tr ∧
    repairs a tr x = false ∧
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  have han := acksNew_false_of_ne_process a (proj tr) x hne
  have hdup := isDuplicateAck_false_of_ne_process a (proj tr) x hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold congestionNow; simp
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [han, hdup]
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [han]
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [han, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases (List.foldl _ (none, none) (prefixes tr)) with
    | mk o1 o2 =>
      cases o1 <;> cases o2 <;> simp [han]
  · unfold repairs; cases (lossEpisode a tr).1 <;> simp [han]
  · unfold reducedThisWindow
    have hlo : lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
      unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
    have hao : ackedStreamOffset a (proj (tr ++ [.received x m])) = ackedStreamOffset a (proj tr) := by
      rw [proj_snoc_received]
      unfold ackedStreamOffset
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [sndStep_nonProcess a _ (proj tr) x hne, lt32_self_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    rw [hlo, hao, (stream_calls_snoc_rx a tr x m).2.2.1]

theorem settings_observers_snoc_rx {Message : Type} (cfg : EndpointConfig)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore) (hact : IsNonProcessReply x.d.action) :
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
  have settingsRead (defaults : Settings) :
      Settings.read defaults (tr ++ [.received x m]) = Settings.read defaults tr := by
    rw [Settings.read_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn settingsNow; rw [settingsRead]
  · unfold cubicOn; rw [settingsRead]
  · unfold r2Now settingsNow; rw [settingsRead]
  · unfold userTimeoutNow; rw [settingsRead]
  · unfold keepAliveNow settingsNow; rw [settingsRead]
  · unfold reportsOn settingsNow; rw [settingsRead]
  · unfold diffservNow settingsNow; rw [settingsRead]
  · unfold ttlNow settingsNow; rw [settingsRead]
  · unfold openedPassively; rw [lastCall_snoc_rx]
  · unfold listening
    rw [lastCall_snoc_rx, proj_snoc_received, ended_snoc_nonProcessReply _ _ hact,
        peerSyn_snoc_nonProcess _ _ (isNonProcessReply_ne_process hact), ourSyns_snoc_received]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

theorem listens_snoc_rx {Message : Type} (l : List (Ev Message)) (x : Rx) (m : RecvMore) :
    listens (l ++ [.entry (.received x m)]) = listens l := by
  unfold listens; rw [entries_snoc_entry, lastCall_snoc_rx]

theorem connectionLive_snoc_nonProcessReply {Message : Type} (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (h : IsNonProcessReply x.d.action) :
    connectionLive a (tr ++ [.received x m]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_received, ended_snoc_nonProcessReply _ _ h,
      phase_snoc_nonProcess _ _ _ (isNonProcessReply_ne_process h), List.any_append]
  simp [Entry.openCall]

theorem outstanding_lt32_una_false (st : SndState) (y : UInt32)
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
  rw [lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none := by
  have htxs_s : ∀ (ys : List Event) (t : Tx), txs (ys ++ [.sent t]) = txs ys ++ [t] := fun ys t => by
    simp [txs, Event.tx?]
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    have hxs : ourSyns xs = [] := by
      unfold ourSyns at h ⊢
      cases e with
      | sent t =>
        rw [htxs_s, List.map_append, List.filter_append] at h
        exact (List.append_eq_nil_iff.mp h).1
      | received _ => rwa [txs_snoc_received] at h
      | closed t0 c0 =>
        have : txs (xs ++ [.closed t0 c0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | cwndReduced t0 =>
        have : txs (xs ++ [.cwndReduced t0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathMtuReduced t0 m0 =>
        have : txs (xs ++ [.pathMtuReduced t0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathMtuConfirmed t0 m0 =>
        have : txs (xs ++ [.pathMtuConfirmed t0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathProbeRequested t0 s0 m0 =>
        have : txs (xs ++ [.pathProbeRequested t0 s0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | closeRequested t0 =>
        have : txs (xs ++ [.closeRequested t0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (sndStep a (sndState a xs) (xs, e)).iss = none
    have hi := ih hxs
    cases e with
    | sent t =>
      have hns : t.seg.isSyn = false := by
        unfold ourSyns at h
        rw [htxs_s, List.map_append, List.filter_append] at h
        have h2 := (List.append_eq_nil_iff.mp h).2
        cases hsyn : t.seg.isSyn
        · rfl
        · simp [hsyn] at h2
      unfold sndStep
      by_cases hr : t.seg.header.flags.rst = true
      · simp [hr, hi]
      · simp [hr, hi, hns]
    | received r =>
      unfold sndStep
      simp only [hi, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ =>
      exact hi

theorem noPendingEndpointObligations_snoc_nonProcessReply {cookie : Bool} {Message : Type}
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (x : Rx) (m : RecvMore) (h : IsNonProcessReply x.d.action)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie) := by
  have hne := isNonProcessReply_ne_process h
  have hne_rst : x.d.action ≠ .reset := by rcases h with h | h <;> simp [h]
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
    have hlt := hi.expired.elim (fun hi => (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1)
      fun hi => (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [probeTimedOut_append hlt] at hi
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
  · intro i j s n x' m' hij hi hj hck hss hso hout hsample
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hlej : j ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hlej with hltj | heqj
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      rw [take_snoc_of_le (by omega)] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hout
      rw [take_snoc_of_le (by omega)] at hout
      have sampled := (rttSamplingPossible_append a tr [_] i j hltj).mp hsample
      obtain ⟨k, hik, hkr, t, r, hk⟩ := h10 i j s n x' m' hij hi hj hck hss hso hout sampled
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

end TcpLayerTopDataArriveRfcCore
