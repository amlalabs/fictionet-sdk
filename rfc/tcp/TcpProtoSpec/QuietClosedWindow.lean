import TcpProtoSpec.Mathlib
import TcpProtoSpec.Endpoint

/-!
# A closed window alone ends no connection

RFC 9293 3.8.6.1: a connection stays open while the peer keeps its window closed, "As long as the
receiving TCP peer continues to send acknowledgments in response to the probe segments".

Two logs of a host that gives a connection up with a timeout, 200 s after the peer closed its window:

* in `quiet_stays` nothing is outstanding and nothing waits;
* in `waiting_stays` five octets wait, and the host sent no probe that could have gone unanswered.

The log says that both timers ran out. `TimeoutCloseOk` refuses each: a timeout needs a segment or a
probe without an answer, or keep-alives.
-/

namespace TcpProtoSpec.QuietClosedWindow
open TcpProtoSpec

private def lp : UInt16 := 12345
private def rp : UInt16 := 80
private def agreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }
private def ecfg : EndpointConfig where
  rto := { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }
  r1 := .timeouts 3
  r2 := some (.elapsed 100000)
  r1Syn := .elapsed 3000
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000
private def sMore : SendMore := { diffserv := 0, ttl := 64, sourceRoute := none, localAddress := .v4 0x0a000001#32 }
private def rMore : RecvMore := { diffserv := 0, localAddress := .v4 0x0a000001#32, ipOptions := [] }
private def segment (sp dp : UInt16) (seq ack : UInt32) (flags : Nat) (window : UInt16) : Segment :=
  { header := { srcPort := sp, dstPort := dp, seq := seq, ack := ack, dataOffset := 5, reserved := 0,
                flags := Flags.ofNat flags, window := window, checksum := 0, urgent := 0 }
    options := [], data := [] }
private def sent (t : Nat) (seq ack : UInt32) (flags : Nat) : Entry Unit :=
  .sent { t := t, bytes := [], seg := segment lp rp seq ack flags 65535, ect := false
          loc := { rcvWnd := 65535, ipOptionSize := 0, sndUp := none, held := fun _ => false } } sMore
private def came (t : Nat) (seq ack : UInt32) (flags : Nat) (window : UInt16) : Entry Unit :=
  .received { t := t, bytes := [], arrival := { segment := segment rp lp seq ack flags window }
              d := { rcvNxt := 5001, rcvWnd := 65535, inWindow := true, tsVal := none, invalidate := false
                     verdict := .accept, action := .process, ceHonored := false, queued := [], rttSampleTicks := none } } rMore

/-- The connection opens, and the peer closes its window; nothing is outstanding or waits. -/
private def quiet : List (Entry Unit) :=
  [sent 0 1000 0 2, came 1 5000 1001 18 65535, sent 2 1001 5001 16, came 3 5001 1001 16 0]
/-- The same with five octets that wait, of which no probe went. -/
private def waiting : List (Entry Unit) := quiet ++ [.user 4 (.send [1, 2, 3, 4, 5] false false)]
/-- A host that gives up 200 s later, whatever timers it says ran out. -/
private def givesUp (log : List (Entry Unit)) : List (Entry Unit) :=
  log ++ [.timerExpired 200000, .probeExpired 200000, .wire (.closed 200000 .timeout)]

example : zeroWindowRegime agreed (proj quiet) = true ∧ earliestOutstanding agreed (proj quiet) = none ∧
    windowWaits agreed quiet = false ∧ (windowProbes agreed quiet).2.2 = none := by decide +kernel
example : zeroWindowRegime agreed (proj waiting) = true ∧ earliestOutstanding agreed (proj waiting) = none ∧
    windowWaits agreed waiting = true ∧ (windowProbes agreed waiting).2.2 = none := by decide +kernel

/-- In a log that is over at `n`, no prefix has an outstanding segment, an unanswered probe or keep-alives on, from `m` on. -/
private theorem no_timeout {log : List (Entry Unit)} {m n t : Nat}
    (closed : log[n]? = some (.wire (.closed t .timeout)))
    (own : ∀ j < n, j < m → ∀ te, log[j]? ≠ some (.timerExpired te) ∧ log[j]? ≠ some (.probeExpired te))
    (settled : ∀ k ≤ n, m ≤ k → earliestRtoPosition agreed (log.take k) = none ∧
      (windowProbes agreed (log.take k)).2.2 = none ∧ (keepAliveNow ecfg (log.take k)).1 = false ∧
      r2Now ecfg (log.take k) = some (.elapsed 100000))
    (inside : m ≤ n) : ¬ TimeoutCloseOk ecfg agreed log := by
  intro rule
  rcases rule n t .timeout (.inl rfl) closed with ⟨j, te, y, r2, near, at_, _, position, _⟩ |
    ⟨_, j, te, r2, near, timeout, _, _, limit, reached⟩ | ⟨_, _, _, _, _, _, position, _⟩ |
    ⟨_, _, _, _, _, _, first, _⟩ | ⟨_, _, _, alive, _⟩
  · have before := lt_of_inResponse near
    have late : m ≤ j := not_lt.mp fun early => (own j before early te).1 at_
    rw [(settled (j + 1) before (by omega)).1] at position; cases position
  · have before := lt_of_inResponse near
    have late : m ≤ j := not_lt.mp fun early => timeout.elim (fun e => (own j before early te).2 e.1)
      (fun e => (own j before early te).1 e.1)
    have facts := settled (j + 1) before (by omega)
    rw [windowThresholds, facts.2.2.2] at limit
    obtain rfl : Threshold.timeoutsAndElapsed 4 100000 = r2 := Option.some.inj limit
    simp [windowProbesReached, facts.2.1] at reached
  · rw [(settled n le_rfl inside).1] at position; cases position
  · rw [(settled n le_rfl inside).2.1] at first; cases first
  · rw [(settled n le_rfl inside).2.2.1] at alive; cases alive

theorem quiet_stays : ¬ TimeoutCloseOk ecfg agreed (givesUp quiet) :=
  no_timeout (m := 4) (n := 6) (t := 200000) rfl
    (by intro j _ early te; interval_cases j <;> exact ⟨nofun, nofun⟩) (by decide +kernel) (by decide)

theorem waiting_stays : ¬ TimeoutCloseOk ecfg agreed (givesUp waiting) :=
  no_timeout (m := 5) (n := 7) (t := 200000) rfl
    (by intro j _ early te; interval_cases j <;> exact ⟨nofun, nofun⟩) (by decide +kernel) (by decide)

end TcpProtoSpec.QuietClosedWindow
