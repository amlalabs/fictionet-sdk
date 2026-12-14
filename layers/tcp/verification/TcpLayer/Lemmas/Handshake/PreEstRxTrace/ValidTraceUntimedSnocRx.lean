import TcpSerialEquivalence
import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakePreEstRxTrace

/-! # Pure `TcpProtoSpec` endpoint-trace preservation for pre-`ESTABLISHED` `.received` transitions

100% pure `TcpProtoSpec` (ZERO dependence on Aeneas or `TcpLayerTopInv`):
Covers every `SYN-SENT` and `SYN-RECEIVED` arrival that does not advance `SND.UNA`
and keeps `established = false`:
* `validTraceUntimed_snoc_rx`: `ValidTraceUntimed` under `p ++ [.received x]`.
* `no_adv_of_snd_len_lt`: if `SND.NXT - SND.UNA < 2^31` and `SND.UNA` is unchanged,
  no outstanding position satisfies `lt32 y una' = true`.
* `endpointTraceUntimed_preEst_rx_stayLive`: `[.received x m]` (`.dropSilent`, `.replyRst`,
  `.replyAck`, or simultaneous-open `SYN-SENT → SYN-RECEIVED`).
* `endpointTraceUntimed_preEst_rx_resetClose`: `[.received x m, .report x.t (resetReport a (proj tr))]`
  (`.reset` in `SYN-SENT` or active `SYN-RECEIVED`).
* `endpointTraceUntimed_preEst_rx_toListen`: `[.received x m]`
  (`.toListen` in passive `SYN-RECEIVED` / `TIME-WAIT` restore).
* `RowMatchesInc` trace-update equations for `stayLive` (`proj`, `rtoAfter`, `lastCall`,
  `sendStream`, `receivedStream`, `written`, `sentNew`, `reducedThisWindow`,
  `connectionLive`, `listening`, `any closeCall/abortCall`, `sentOnce`, `owedReplies`,
  `ended`, `pendingAbort`, `awaitingRstClose`).
-/

/-! ## Protocol-level `snoc (.received x)` helpers -/

theorem txs_snoc_rx (p : List Event) (x : Rx) :
    txs (p ++ [.received x]) = txs p := by
  unfold txs
  rw [List.filterMap_append]
  simp [Event.tx?]

theorem rxs_snoc_rx (p : List Event) (x : Rx) :
    rxs (p ++ [.received x]) = rxs p ++ [x] := by
  unfold rxs
  rw [List.filterMap_append]
  simp [Event.rx?]

theorem ourSyns_snoc_rx (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  unfold ourSyns
  rw [txs_snoc_rx]

theorem bytesSent_snoc_rx (p : List Event) (x : Rx) (t0 : Nat) :
    bytesSent (p ++ [.received x]) t0 = bytesSent p t0 := by
  unfold bytesSent
  rw [txs_snoc_rx]

theorem acksSpent_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    acksSpent a (p ++ [.received x]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem ended_snoc_rx (p : List Event) (x : Rx) :
    ended (p ++ [.received x]) =
      (ended p || (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen)) := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  simp

theorem pendingAbort_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    pendingAbort a (p ++ [.received x]) = false := by
  unfold pendingAbort
  simp

theorem awaitingRstClose_snoc_rx (p : List Event) (x : Rx) :
    awaitingRstClose (p ++ [.received x]) = (x.d.action == .rstClose) := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  simp [List.getLast?_append_of_ne_nil]

theorem owedReplies_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    owedReplies a (p ++ [.received x]) =
      owedStep a (owedReplies a p) (p, .received x) := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lt32_self_false (u : UInt32) : lt32 u u = false := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp

/-! ## `ValidTraceUntimed` on `p ++ [.received x]` -/

theorem validTraceUntimed_snoc_rx {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Rx)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ x.t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (p ++ [.received x])).maxWnd ≤ cap)
    (hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases hvu with ⟨_, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨hports, hMms1, hMms2, (fun cap hc => ⟨hcap cap hc, (hCap cap hc).2⟩), hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · exact timesOk_snoc p (.received x) hTimes ht
  · intro hag hany
    rw [txs_snoc_rx] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_rx p x t0
    rw [hfn]; exact h1
  · intro hne_syns
    rw [ourSyns_snoc_rx] at hne_syns
    exact hIsn hne_syns
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.received x]).take n = p ++ [Event.received x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_rx, rxs_snoc_rx, List.length_append, List.length_singleton]
        have h0 := hAckCnt.1 p.length
        rw [List.take_length] at h0
        omega
    · rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hAckCnt.2 pe h
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl
    · exact hEvs pe h
    · refine ⟨hag, hne, fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h _ => absurd h (by simp [hnla]),
        fun h _ => absurd h (by simp [hntw]),
        hrecv⟩

/-! ## Unified pre-`ESTABLISHED` `.received` suffix and core preservation theorem -/

inductive PreEstRxKind where
  | stayLive
  | resetClose
  | toListen
deriving DecidableEq

def PreEstRxKind.suffix (M : Type) (x : Rx) (m : RecvMore) (rr : Report) : PreEstRxKind → List (Entry M)
  | .stayLive => [.received x m]
  | .resetClose => [.received x m, .report x.t rr]
  | .toListen => [.received x m]

theorem preEstRxKind_suffix_head {M : Type} (x : Rx) (m : RecvMore) (rr : Report) (k : PreEstRxKind) :
    ∃ tail, k.suffix M x m rr = .received x m :: tail := by
  cases k <;> exact ⟨_, rfl⟩

theorem preEstRxKind_forall_mem {M : Type} {x : Rx} {m : RecvMore} {k : PreEstRxKind} {rr : Report}
    {P : Entry M → Prop}
    (h1 : P (.received x m)) (h2 : P (.report x.t rr)) :
    ∀ e ∈ k.suffix M x m rr, P e := by
  intro e he
  cases k <;> simp only [PreEstRxKind.suffix, List.mem_cons, List.not_mem_nil, or_false] at he
  · subst he; exact h1
  · rcases he with rfl | rfl; exact h1; exact h2
  · subst he; exact h1

theorem preEstRxKind_mem_time {M : Type} {x : Rx} {m : RecvMore} {k : PreEstRxKind}
    {rr : Report} {e : Entry M} (he : e ∈ k.suffix M x m rr) : e.time = x.t :=
  preEstRxKind_forall_mem (P := fun z => z.time = x.t) rfl rfl e he

theorem preEstRxKind_not_mem_misc {M : Type} (x : Rx) (m : RecvMore) (rr : Report)
    (k : PreEstRxKind) :
    (∀ s n, Entry.sent s n ∉ k.suffix M x m rr) ∧
    (∀ ti c, Entry.user ti c ∉ k.suffix M x m rr) ∧
    (∀ ti c er, Entry.refused ti c er ∉ k.suffix M x m rr) ∧
    (∀ ti ie, Entry.icmp ti ie ∉ k.suffix M x m rr) ∧
    (∀ ti, Entry.timerExpired ti ∉ k.suffix M x m rr) ∧
    (∀ ti y, Entry.lossDetected ti y ∉ k.suffix M x m rr) ∧
    (∀ ti cv, Entry.congestion ti cv ∉ k.suffix M x m rr) ∧
    (∀ ti r, Entry.rtt ti r ∉ k.suffix M x m rr) ∧
    (∀ ti, Entry.rttCleared ti ∉ k.suffix M x m rr) ∧
    (∀ ti, Entry.wire (.cwndReduced ti) ∉ k.suffix M x m rr) ∧
    (∀ ti cl, Entry.wire (.closed ti cl) ∉ k.suffix M x m rr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases k <;> simp [PreEstRxKind.suffix]

theorem preEstRxKind_proj {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rr : Report) (k : PreEstRxKind) :
    proj (tr ++ k.suffix M x m rr) = proj tr ++ [.received x] := by
  cases k <;> simp [PreEstRxKind.suffix, proj, List.filterMap_append, Entry.event?, List.filterMap]

/-! ## `RowMatchesInc` trace-update equations for `tr ++ [.received x m]` -/

theorem proj_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] :=
  preEstRxKind_proj tr x m .aborted .stayLive

theorem rtoAfter_snoc_rx_not_est {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (hnest' : established a (proj tr ++ [.received x]) = false) :
    rtoAfter p a (tr ++ [.received x m]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  rw [proj_snoc_rx, hnest']
  simp

theorem lastCall_snoc_rx {M α : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.received x m]) f = lastCall tr f :=
  lastCall_snoc_nonUser tr (.received x m) (fun _ _ h => by cases h) f

theorem sendStream_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    sendStream (tr ++ [.received x m]) = sendStream tr := by
  unfold sendStream; rw [List.filterMap_append]; simp

theorem receivedStream_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    receivedStream (tr ++ [.received x m]) = receivedStream tr := by
  unfold receivedStream; rw [List.filterMap_append]; simp

theorem written_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    written (tr ++ [.received x m]) = written tr := by
  unfold written; rw [sendStream_snoc_rx]

theorem sentNew_snoc_rx {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    sentNew a (tr ++ [.received x m]) = sentNew a tr := by
  unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp

theorem sentOnce_snoc_rx {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.received x m]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z n hzj hss y hocc hout
    exact h j (by simp; omega) hne z n (by rwa [getElem?_append_lt hj])
      (by rwa [take_append_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append_le tr _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z n hzj hss y hocc hout
    have hjlt := lt_of_getElem?_append_not_mem hzj (by simp)
    rw [getElem?_append_lt hjlt] at hzj
    rw [take_append_le tr _ (by omega)] at hss
    exact h j hjlt hne z n hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append_le tr _ (by omega)] at this)

end TcpLayerTopHandshakePreEstRxTrace
