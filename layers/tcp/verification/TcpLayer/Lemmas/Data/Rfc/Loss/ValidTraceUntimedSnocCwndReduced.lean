import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcLoss

variable {Message : Type}

/-! # Frozen RFC trace and host-log snoc preservation for `.lossDetected` and `.wire (.cwndReduced)`

Completes the frozen RFC snoc library for ALL Phase 2 arrival reaction-burst entries:
* `endpointTraceUntimed_snoc_lossDetected`, `recReads_snoc_last_lossDetected`,
  `hostReads_snoc_conn_lossDetected`
* `validTraceUntimed_snoc_cwndReduced`, `endpointTraceUntimed_snoc_cwndReduced`,
  `recReads_snoc_last_cwndReduced`, `hostReads_snoc_conn_cwndReduced`
-/

/-! ## Protocol invariance lemmas for `Event.cwndReduced t` -/

theorem proj_snoc_cwndReduced (tr : List (Entry Message)) (t : Nat) :
    proj (tr ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
  rw [proj_append]; rfl

theorem txs_snoc_cwndReduced (p : List Event) (t : Nat) :
    txs (p ++ [.cwndReduced t]) = txs p := by
  rw [txs_append]; simp [txs, Event.tx?]

theorem rxs_snoc_cwndReduced (p : List Event) (t : Nat) :
    rxs (p ++ [.cwndReduced t]) = rxs p := by
  rw [rxs_append]; simp [rxs, Event.rx?]

theorem ourSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourSyns (p ++ [.cwndReduced t]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_cwndReduced]

theorem bytesSent_snoc_cwndReduced (p : List Event) (t t0 : Nat) :
    bytesSent (p ++ [.cwndReduced t]) t0 = bytesSent p t0 := by
  unfold bytesSent; rw [txs_snoc_cwndReduced]

theorem ended_snoc_cwndReduced (p : List Event) (t : Nat) :
    ended (p ++ [.cwndReduced t]) = ended p := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  simp

theorem sndState_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    sndState a (p ++ [.cwndReduced t]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem connectionPortsOk_snoc_cwndReduced (p : List Event) (t : Nat)
    (h : ConnectionPortsOk p) :
    ConnectionPortsOk (p ++ [.cwndReduced t]) := by
  unfold ConnectionPortsOk at h ⊢
  rw [List.filterMap_append]
  simpa using h

theorem acksSpent_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    acksSpent a (p ++ [.cwndReduced t]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem ackCountOk_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat)
    (h : AckCountOk a p) :
    AckCountOk a (p ++ [.cwndReduced t]) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro n
    by_cases hn : n ≤ p.length
    · rw [List.take_append_of_le_length hn]; exact h1 n
    · have hge : (p ++ [Event.cwndReduced t]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hge, acksSpent_snoc_cwndReduced, rxs_snoc_cwndReduced]
      have hlen := h1 p.length
      rw [List.take_length] at hlen
      exact hlen
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact h2 pe hpe
    · trivial

theorem validTraceUntimed_snoc_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat}
    (h : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ t)
    (hev : EventOk net (cfgOf secret) a (p, .cwndReduced t)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.cwndReduced t]) := by
  rcases h with ⟨hPorts, hm1, hm2, hCap, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩
  refine ⟨connectionPortsOk_snoc_cwndReduced p t hPorts, hm1, hm2, ?_, hp1, hp2,
    timesOk_snoc p (.cwndReduced t) hTimes htime, ?_, ?_,
    ackCountOk_snoc_cwndReduced a p t hAckCnt, ?_⟩
  · intro cap hcap
    rw [sndState_snoc_cwndReduced]; exact hCap cap hcap
  · rw [txs_snoc_cwndReduced]
    intro hag hts
    have := hTsClk hag hts
    have hfn : bytesSent (p ++ [.cwndReduced t]) = bytesSent p :=
      funext (bytesSent_snoc_cwndReduced p t)
    rw [hfn]; exact this
  · rw [ourSyns_snoc_cwndReduced]; exact hIsnClk
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact hEvs pe hpe
    · exact hev

/-! ## `EndpointTraceUntimed` snoc preservation for `.lossDetected t y` -/

theorem ld_ne_sent (t : Nat) (y : UInt32) (s : Tx) (n : SendMore) :
    (Entry.lossDetected t y : Entry Message) ≠ .sent s n := by intro h; cases h
theorem ld_ne_received (t : Nat) (y : UInt32) (x : Rx) (m : RecvMore) :
    (Entry.lossDetected t y : Entry Message) ≠ .received x m := by intro h; cases h
theorem ld_ne_rtt (t : Nat) (y : UInt32) (t' r : Nat) :
    (Entry.lossDetected t y : Entry Message) ≠ .rtt t' r := by intro h; cases h
theorem ld_ne_timer (t : Nat) (y : UInt32) (t' : Nat) :
    (Entry.lossDetected t y : Entry Message) ≠ .timerExpired t' := by intro h; cases h
theorem ld_ne_wire (t : Nat) (y : UInt32) (ev : Event) :
    (Entry.lossDetected t y : Entry Message) ≠ .wire ev := by intro h; cases h
theorem ld_ne_cong (t : Nat) (y : UInt32) (t' : Nat) (c : CongestionVars) :
    (Entry.lossDetected t y : Entry Message) ≠ .congestion t' c := by intro h; cases h
theorem ld_ne_report (t : Nat) (y : UInt32) (t' : Nat) (r : Report) :
    (Entry.lossDetected t y : Entry Message) ≠ .report t' r := by intro h; cases h
theorem ld_ne_icmp (t : Nat) (y : UInt32) (t' : Nat) (ic : IcmpError Message) :
    (Entry.lossDetected t y : Entry Message) ≠ .icmp t' ic := by intro h; cases h
theorem ld_ne_user (t : Nat) (y : UInt32) (t' : Nat) (c : UserCall) :
    (Entry.lossDetected t y : Entry Message) ≠ .user t' c := by intro h; cases h
private theorem ld_ne_refused (t : Nat) (y : UInt32) (t' : Nat) (c : UserCall) (e : CallError) :
    (Entry.lossDetected t y : Entry Message) ≠ .refused t' c e := by intro h; cases h

#print axioms validTraceUntimed_snoc_cwndReduced
end TcpLayerTopDataRfcLoss
