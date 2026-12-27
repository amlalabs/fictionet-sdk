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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard

/-!
# The R1 facts of a row across a retransmission timeout

A retransmission timeout of a running stall (data outstanding, or the first segment held)
logs the expiry and then quiet entries: the congestion record, `cwndReduced`, the negative
advice when R1 is reached, the excessive-retransmission report when R1 is reached for the
first time in the stall with reports on. `R1Row.backoff` carries the R1 facts across it from
what the burst holds (`adviceIn`, `reportIn`, `advisedIn`) and the new row's own guard and
clock facts.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

private theorem burst_take (tr es : List (Entry Msg)) (e : Entry Msg) (i : Nat) :
    (tr ++ e :: es).take (tr.length + 1 + i) = (tr ++ [e]) ++ es.take i := by
  rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp, List.take_append,
    List.take_of_length_le (by simp)]
  simp

/-- The report a backoff's burst logs is in the running stall, with R1 reached there. -/
private theorem burst_report {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32} {t t' : Nat}
    (quiet : ∀ e ∈ es, Quiet e)
    (hpos : earliestRtoPosition a tr = some y)
    (run : outstanding (sndState a (proj tr)) y = true ∨
      ∃ o, deferredRtoOrigin a tr = some o ∧ o.seq = y ∧
        ordinaryRtoStallSince a tr y = some o.time)
    (cnt : 3 ≤ retransmissionTimeouts a (tr ++ [.timerExpired t]) y)
    (rep : Entry.report t' .excessiveRetransmission ∈ es) :
    ∃ k tk, sameR1Stall a (tr ++ .timerExpired t :: es) y k
        (tr ++ .timerExpired t :: es).length ∧
      reached a ((tr ++ .timerExpired t :: es).take k) y tk
        (thresholds tcpEndpointConfig a ((tr ++ .timerExpired t :: es).take k) y).1 = true ∧
      (tr ++ .timerExpired t :: es)[k]? = some (.report tk .excessiveRetransmission) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp rep
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hpos1 : earliestRtoPosition a (tr ++ [.timerExpired t]) = some y := by
    rw [earliestRtoPosition_snoc_timer]; exact hpos
  have run' : outstanding (sndState a (proj tr)) y = true ∨
      ∃ o, deferredRtoOrigin a tr = some o ∧ o.seq = y ∧
        earliestRtoPosition a tr = some y ∧ ordinaryRtoStallSince a tr y = some o.time := by
    rcases run with out | ⟨o, ho, hs, hc⟩
    · exact Or.inl out
    · exact Or.inr ⟨o, ho, hs, hpos, hc⟩
  have lo : tr.length ≤ tr.length + 1 + i := by omega
  have hi' : tr.length + 1 + i < (tr ++ Entry.timerExpired t :: es).length := by
    simp only [List.length_append, List.length_cons]; omega
  refine ⟨tr.length + 1 + i, t', ?_, ?_, ?_⟩
  · exact sameR1Stall_tail (Calm.timer quiet) run' lo hi'
  · rw [r1_threshold, burst_take]
    have quietTake : ∀ e ∈ es.take i, Quiet e := fun e he => quiet e (List.mem_of_mem_take he)
    obtain ⟨_, _, same⟩ := rto_append_quiet a (tr ++ [Entry.timerExpired t]) (es.take i)
      quietTake y hpos1
    show reached a (tr ++ [Entry.timerExpired t] ++ es.take i) y t' (.timeouts 3) = true
    simp only [reached, decide_eq_true_eq]
    rw [same]
    exact cnt
  · rw [List.getElem?_append_right (by omega)]
    have shift : tr.length + 1 + i - tr.length = i + 1 := by omega
    rw [shift, List.getElem?_cons_succ]
    exact hi

variable {Bf Rn : Type}

/-- **The R1 facts across a retransmission timeout of a running stall.** -/
theorem R1Row.backoff {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat}
    {es : List (Entry Msg)} (h : R1Row row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e)
    (hpos : earliestRtoPosition inc.agreed (entries inc.log) = some (r1Pos row))
    (running : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred)
    (guard' : R1Guard row' inc') (clock' : R1Clock row')
    (adviceIn : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (r1Pos row) →
      probesAnswered inc.agreed inc.proto = false → ∃ ta, Entry.negativeAdvice ta ∈ es)
    (switch : reportsOn tcpEndpointConfig (entries inc.log) = true → row.settings.reports = .On)
    (settings : row'.settings.reports = .On → row.settings.reports = .On)
    (reportIn : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (r1Pos row) →
      row.settings.reports = .On →
      row.retrans.r1_advised = true ∨ ∃ t', Entry.report t' .excessiveRetransmission ∈ es)
    (advisedIn : row'.retrans.r1_advised = true →
      row.settings.reports = .On →
      row.retrans.r1_advised = true ∨
        (3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t]) (r1Pos row) ∧
          ∃ t', Entry.report t' .excessiveRetransmission ∈ es)) :
    R1Row row' inc' := by
  have hy : r1Pos row' = r1Pos row := by
    show UInt32.ofNat row'.send.una.val = UInt32.ofNat row.send.una.val
    rw [una]
  have run := rto_running inc.agreed (entries inc.log) (r1Pos row) hpos
  have calm : Calm inc.agreed (entries inc.log) (.timerExpired t :: es) := Calm.timer quiet
  have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired t]) =
      some (r1Pos row) := by
    rw [earliestRtoPosition_snoc_timer]; exact hpos
  have split : entries inc.log ++ .timerExpired t :: es =
      (entries inc.log ++ [.timerExpired t]) ++ es := by simp
  have hcnt : retransmissionTimeouts inc.agreed (entries inc.log ++ .timerExpired t :: es)
      (r1Pos row) =
      retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t]) (r1Pos row) := by
    rw [split]; exact (rto_append_quiet _ _ es quiet _ hpos1).2.2
  have oldWitness : ∀ k tk,
      sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k (entries inc.log).length →
      reached inc.agreed ((entries inc.log).take k) (r1Pos row) tk
        (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take k) (r1Pos row)).1 = true →
      (entries inc.log)[k]? = some (.report tk .excessiveRetransmission) →
      ∃ k tk, sameR1Stall inc.agreed (entries inc.log ++ .timerExpired t :: es) (r1Pos row) k
          (entries inc.log ++ .timerExpired t :: es).length ∧
        reached inc.agreed ((entries inc.log ++ .timerExpired t :: es).take k) (r1Pos row) tk
          (thresholds tcpEndpointConfig inc.agreed
            ((entries inc.log ++ .timerExpired t :: es).take k) (r1Pos row)).1 = true ∧
        (entries inc.log ++ .timerExpired t :: es)[k]? =
          some (.report tk .excessiveRetransmission) :=
    fun k tk st hr rp => ⟨k, tk, sameR1Stall_append_calm calm st,
      by rw [List.take_append_of_le_length (Nat.le_of_lt (sameR1Stall_lt st))]; exact hr,
      by rw [List.getElem?_append_left (sameR1Stall_lt st)]; exact rp⟩
  refine ⟨guard', fun f _ cnt pa _ => ?_, fun f => ?_, fun f _ adv on => ?_, clock'⟩
  · rw [agreed, log, hy, hcnt] at cnt
    show AdviceSince inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    have pa0 : probesAnswered inc.agreed inc.proto = false := by
      have e : probesAnswered inc'.agreed (proj (entries inc'.log)) =
          probesAnswered inc.agreed (proj (entries inc.log)) := by
        rw [agreed, log, split, append_quiet_of_snoc
          (fun tr => probesAnswered inc.agreed (proj tr))
          (probesAnswered_snoc_quiet' inc.agreed) _ _ quiet, proj_snoc_timer']
      exact e.symm.trans pa
    obtain ⟨ta, hta⟩ := adviceIn cnt pa0
    exact AdviceSince.of_advice (t := ta) (fun e he s n heq => by
      rcases List.mem_cons.mp he with rfl | he
      · cases heq
      · exact (quiet e he).not_sent s n heq) (List.mem_cons_of_mem _ hta)
  · show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    refine (h.report (four f)).append_with (fun k st => sameR1Stall_append_calm calm st) ?_
    intro k₀ t₀ hge timer hit on
    have hk : k₀ = (entries inc.log).length := by
      rw [List.getElem?_append_right hge] at timer
      cases hd : k₀ - (entries inc.log).length with
      | zero => omega
      | succ n =>
        rw [hd, List.getElem?_cons_succ] at timer
        exact absurd rfl ((quiet _ (List.mem_of_getElem? timer)).2.1 t₀)
    subst hk
    have t1 : (entries inc.log ++ .timerExpired t :: es).take ((entries inc.log).length + 1) =
        entries inc.log ++ [.timerExpired t] := by
      have := burst_take (entries inc.log) es (.timerExpired t) 0
      simpa using this
    have t0 : (entries inc.log ++ .timerExpired t :: es).take (entries inc.log).length =
        entries inc.log := by simp
    rw [t1, r1_threshold] at hit
    rw [t0] at on
    have cnt : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (r1Pos row) := by
      simpa only [reached, decide_eq_true_eq] using hit
    rcases reportIn cnt (switch on) with adv | ⟨t', rep⟩
    · obtain ⟨k, tk, st, hr, rp⟩ := h.advised (four f) running adv (switch on)
      exact oldWitness k tk st hr rp
    · exact burst_report quiet hpos run cnt rep
  · rw [agreed, log, hy]
    rcases advisedIn adv (settings on) with old | ⟨cnt, t', rep⟩
    · obtain ⟨k, tk, st, hr, rp⟩ := h.advised (four f) running old (settings on)
      exact oldWitness k tk st hr rp
    · exact burst_report quiet hpos run cnt rep

#print axioms R1Row.backoff

end TcpLayerTopRowRecovery
