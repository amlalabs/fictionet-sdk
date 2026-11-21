import TcpProtoSpec.PeerLog

/-!
# The deletions the RFC makes are made

Two deletions in RFC 9293 are steps of the processing, not choices:

* LAST-ACK, §3.10.7.4: "If our FIN is now acknowledged, delete the TCB,
  enter the CLOSED state, and return."
* TIME-WAIT, §3.10.8: "If the time-wait timeout expires on a connection,
  delete the TCB, enter the CLOSED state, and return." The timer runs 2 MSL
  (MUST-13), restarted by the peer's retransmitted FIN (§3.10.7.4).

Before `EventOk` and `ValidFinishedTrace` said so, a side that did nothing
there met the spec: the log of `Satisfiable.conn` cut before its deletion
(TIME-WAIT, never deleted) and the peer's log `PeerLog.peerConn` cut before
its deletion (LAST-ACK, FIN acknowledged, never deleted) were both
`ValidFinishedTrace`, and so was an endless run idling in TIME-WAIT. Now:

* `timeWait_silent_not_finished`, `lastAck_silent_not_finished`: each cut
  log is still correct (`ValidTrace`), but not finished.
* `timeWait_idle_invalid`: an entry other than the deletion 2 MSL after the
  timer started is not a correct next entry.
* `lastAck_idle_invalid`: after the FIN is acknowledged in LAST-ACK, an
  entry other than the deletion is not a correct next entry.
* The whole logs, with their deletions, stay finished
  (`Satisfiable.conn_finished`, `PeerLog.peerConn_finished`).
-/

namespace TcpProtoSpec.Deletion

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.HandshakeRun
  TcpProtoSpec.PeerLog

/-- The active side's log up to TIME-WAIT, without the deletion. -/
def twLog : List Event := conn.take 10

/-- The passive side's log up to the acknowledgment of its FIN in LAST-ACK,
without the deletion. -/
def laLog : List Event := peerConn.take 10

/-- **Do nothing in TIME-WAIT.** The log that reaches TIME-WAIT and stops is
correct, but it is not finished: the time-wait timeout must still delete
the connection (§3.10.8). -/
theorem timeWait_silent_not_finished :
    timeWait agreed twLog = true ∧ ended twLog = false ∧
    ValidTrace exWireCfgOf 0 exNet 0 agreed twLog ∧
    ¬ValidFinishedTrace exWireCfgOf 0 exNet 0 agreed twLog := by
  refine ⟨by decide +kernel, by decide +kernel, Progress.validTrace_take 10 conn_valid, fun h => ?_⟩
  have := h.2.2.2.2
  revert this
  decide +kernel

/-- **Do nothing in LAST-ACK.** The log whose FIN is acknowledged in LAST-ACK
and that stops is correct, but it is not finished: the connection must be
deleted (§3.10.7.4). -/
theorem lastAck_silent_not_finished :
    lastAck peerAgreed laLog = true ∧ ourFinAcked peerAgreed laLog = true ∧ ended laLog = false ∧
    ValidTrace peerCfgOf 0 peerNet 0 peerAgreed laLog ∧
    ¬ValidFinishedTrace peerCfgOf 0 peerNet 0 peerAgreed laLog := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    Progress.validTrace_take 10 peerConn_valid, fun h => ?_⟩
  have := h.2.2.2.2
  revert this
  decide +kernel

/-- The time-wait timer of `twLog` started at 50 ms, when the peer's FIN was
taken. -/
theorem twLog_anchor : twAnchor agreed twLog = 50 := by decide +kernel

/-- **Idle past the time-wait timeout.** Any entry but the deletion, 2 MSL
after the timer started, is not a correct next entry of `twLog`: here the
congestion window reduction an idling endpoint would log. -/
theorem timeWait_idle_invalid :
    ¬ValidTrace exWireCfgOf 0 exNet 0 agreed (twLog ++ [.cwndReduced (50 + 2 * mslMs)]) := by
  intro hv
  have hev := hv.2.2.2.2.2.2.2.2.2.2.2 (twLog, .cwndReduced (50 + 2 * mslMs))
    (by rw [Progress.withPrefix_append]; simp)
  obtain ⟨_, h⟩ := hev.2.2.2.2.2.1 (by decide +kernel) (by rw [twLog_anchor]; simp [Event.time])
  cases h

/-- Before the timeout, the same entry is allowed: only the expiry of the
timer forbids it. -/
theorem timeWait_idle_before_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (twLog ++ [.cwndReduced (49 + 2 * mslMs)]) := by
  have hq : Progress.Quiet (.cwndReduced (49 + 2 * mslMs)) := ⟨rfl, rfl⟩
  have hv := Progress.validTrace_take 10 conn_valid
  refine Progress.validTrace_quiet hq hv ?_ ?_ ?_
  · intro x hx
    have : ∀ y ∈ twLog, y.time ≤ 51 := by decide +kernel
    have := this x (List.mem_of_getLast? hx)
    show x.time ≤ 49 + 2 * mslMs
    simp only [mslMs]
    omega
  · intro i r hi hn hlate
    have h := finishedAcks_of_acked agreed twLog (by decide +kernel) i r hi hn
    rcases h with ⟨k, t, hik, hk, ht, hacks⟩ | ⟨k, e, _, hk, _, hended⟩
    · exact ⟨k, t, hik, (List.getElem?_eq_some_iff.1 hk).1, hk, ht, hacks⟩
    · exfalso
      have hkl : k < 10 := (List.getElem?_eq_some_iff.1 hk).1
      have : ∀ k < 10, ended (twLog.take (k + 1)) = false := by decide +kernel
      rw [this k hkl] at hended
      cases hended
  · refine ⟨(Progress.agreedOk_quiet hq _ _ _ agreed).2 (Progress.agreedOk_of_valid hv), by decide +kernel,
      ?_, ?_, ?_, ?_, trivial⟩
    · intro h; exact absurd h (by decide +kernel)
    · intro h; exact absurd h (by decide +kernel)
    · intro h; exact absurd h (by decide +kernel)
    · intro _ h
      rw [twLog_anchor] at h
      simp [Event.time] at h

/-- **Idle after the last ACK.** Once its FIN is acknowledged in LAST-ACK,
the passive side's next entry is the deletion: the congestion window
reduction an idling endpoint would log, even at the same instant, is not a
correct next entry. -/
theorem lastAck_idle_invalid :
    ¬ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (laLog ++ [.cwndReduced 52]) := by
  intro hv
  have hev := hv.2.2.2.2.2.2.2.2.2.2.2 (laLog, .cwndReduced 52)
    (by rw [Progress.withPrefix_append]; simp)
  obtain ⟨_, h⟩ := hev.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
  cases h

#print axioms timeWait_silent_not_finished
#print axioms lastAck_silent_not_finished
#print axioms timeWait_idle_invalid
#print axioms timeWait_idle_before_valid
#print axioms lastAck_idle_invalid

end TcpProtoSpec.Deletion
