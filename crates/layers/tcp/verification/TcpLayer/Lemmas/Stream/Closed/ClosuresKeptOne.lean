import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamClosed

/-- **An RTO backoff's entries keep `StreamClosed`** when its congestion record is followed by
`.cwndReduced` whenever ECT was sent (`hcr`), and an expiry the closures count (ESTABLISHED,
something outstanding, not the lone zero-window probe) logs its cut to at most SMSS (`htim`)
and, once ECT was sent, its `.cwndReduced` (`hcwt`) (`rtoEntries`: both need no persist probe;
the record needs ESTABLISHED, the CWR record ECT sent). -/
theorem _root_.TcpLayerTopInv.StreamClosed.backoff {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)} {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (h : StreamClosed deviceMtu net? a tr) (hcr : cong.isSome = true → ectEver (proj tr) = true → cr = true)
    (htim : established a (proj tr) = true → (congestionNow tr).isSome = true →
      earliestOutstanding a (proj tr) ≠ none → onlyZeroWindowProbeOutstanding a (proj tr) = false →
      ∃ c, cong = some c ∧ c.cwnd ≤ c.smss ∧
        (resentByTimer a tr = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss))
    (hcwt : established a (proj tr) = true → ectEver (proj tr) = true →
      earliestOutstanding a (proj tr) ≠ none → onlyZeroWindowProbeOutstanding a (proj tr) = false →
      cr = true) :
    StreamClosed deviceMtu net? a (tr ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep) := by
  have hp : proj (tr ++ [Entry.timerExpired t]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hshape : (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)) =
      [(Entry.timerExpired t : Entry Msg)] ++ (match cong with | some c => [Entry.congestion t c] | none => []) ++
      (if cr then [.wire (.cwndReduced t)] else []) ++
      (if na then [.negativeAdvice t] else []) ++
      (if rep then [.report t .excessiveRetransmission] else []) := by
    cases cong <;> rfl
  rw [hshape]
  refine h.append_ok ?_ (twLive_append a tr _ (by
    intro e he r hr
    cases e with
    | received x m' =>
      exfalso; cases cong <;> cases cr <;> cases na <;> cases rep <;> simp at he
    | wire w =>
      cases w <;> simp [Entry.event?] at hr
      exfalso; cases cong <;> cases cr <;> cases na <;> cases rep <;> simp at he
    | user t u => cases u <;> simp [Entry.event?] at hr
    | _ => simp [Entry.event?] at hr))
  intro j e hj
  rw [take_len_add]
  rcases j with _ | j
  · -- the expiry: its own records follow it
    have he : e = .timerExpired t := by
      cases cong <;> simp at hj <;> exact hj.symm
    subst he
    right; right; right; right; right
    refine ⟨t, rfl, fun hest hcs heo hz => ?_, fun hest hect heo hz => ?_⟩
    · simp only [take_len_add, List.take_zero, List.append_nil] at hest hcs heo hz ⊢
      obtain ⟨c, rfl, hcw, hss⟩ := htim hest hcs heo hz
      exact ⟨1, t, c, by omega, by simp, hcw, hss⟩
    · simp only [take_len_add, List.take_zero, List.append_nil] at hest hect heo hz
      have hc := hcwt hest hect heo hz
      subst hc
      cases cong
      · exact ⟨1, t, by omega, by simp⟩
      · exact ⟨2, t, by omega, by simp⟩
  cases cong with
  | none =>
    right; left
    cases cr <;> cases na <;> cases rep <;>
      simp at hj <;>
      (rcases j with _ | _ | _ | j <;> simp at hj) <;> subst hj <;> trivial
  | some c =>
    have hcr' := hcr rfl
    cases cr <;> cases na <;> cases rep <;>
      simp at hj ⊢ <;>
      (rcases j with _ | _ | _ | _ | j <;> simp at hj) <;> subst hj <;>
      first
      | (right; left; trivial)
      | (right; right; left; refine ⟨_, _, rfl, fun _ _ _ _ hect => ?_⟩
         rw [take_len_add] at hect; simp [hp] at hect
         first
         | exact absurd (hcr' hect) (by decide)
         | exact ⟨2, t, by omega, by simp⟩)

/-- One entry after a log with no congestion state in any prefix, under any Agreed. -/
theorem _root_.TcpLayerTopInv.StreamClosed.noCong_snoc {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)} {e : Entry Msg} (hnone : ∀ j, congestionNow (tr.take j) = none)
    (htw : twLive a (proj tr) = true → twLive a (proj (tr ++ [e])) = true)
    (hnest : established a (proj tr) = false) :
    StreamClosed deviceMtu net? a (tr ++ [e]) := by
  refine (StreamClosed.of_noCong hnone (noEstTim_of_not_established hnest)).append_ok ?_ htw
  intro j e' hj
  rcases j with _ | j
  · rw [take_len_add, List.take_zero, List.append_nil]
    by_cases ht : ∃ t, e' = .timerExpired t
    · obtain ⟨t, rfl⟩ := ht
      right; right; right; right; right
      refine ⟨t, rfl, fun hest => ?_, fun hest => ?_⟩ <;>
        (simp only [List.take_zero, List.append_nil, take_len_add] at hest; rw [hnest] at hest;
         cases hest)
    · left
      refine ⟨?_, fun t h => ht ⟨t, h⟩⟩
      have := hnone tr.length; rwa [List.take_length] at this
  · simp at hj

/-- **An arrival and its reaction after a log with no congestion state in any prefix**, the
log not in TIME-WAIT: the arrival meets no congestion state, nor does the reaction's first
congestion record; the reaction's other entries are quiet and no idle restart. -/
theorem _root_.TcpLayerTopInv.StreamClosed.noCong_rx {net? : Option Network} {a : Agreed}
    {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hnone : ∀ j, congestionNow (tr.take j) = none) (htw : twLive a (proj tr) = false)
    (hnest : established a (proj tr) = false)
    (hq : ∀ e ∈ es, (∃ t c, e = .congestion t c) ∨
      (QuietEntry e ∧ ∀ t c, e ≠ .idleRestart t c))
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c') :
    StreamClosed deviceMtu net? a (tr ++ .received x m :: es) := by
  have h0 : congestionNow tr = none := by
    have := hnone tr.length; rwa [List.take_length] at this
  refine (StreamClosed.of_noCong hnone (noEstTim_of_not_established hnest)).append_ok ?_
    (fun h => by rw [htw] at h; cases h)
  intro j e hj
  rw [take_len_add]
  rcases j with _ | j
  · left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact ⟨by simpa using h0, fun _ h => by cases h⟩
  · simp only [List.getElem?_cons_succ] at hj
    rcases hq e (List.mem_of_getElem? hj) with ⟨t, c, rfl⟩ | ⟨hqe, _⟩
    · left
      refine ⟨?_, fun _ h => by cases h⟩
      rw [List.take_succ_cons,
        show tr ++ Entry.received x m :: es.take j = tr ++ ([Entry.received x m] ++ es.take j) by
          simp]
      apply congestionNow_append_none h0
      intro e' he'
      rcases List.mem_append.mp he' with he' | he'
      · rw [List.mem_singleton] at he'; subst he'
        exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨hone j t c hj e' he', fun t' c' heq => ?_⟩
        subst heq
        rcases hq _ (List.mem_of_mem_take he') with ⟨_, _, h⟩ | ⟨_, hni⟩
        · cases h
        · exact hni t' c' rfl
    · right; left; exact hqe

/-- **A step whose entries hold no trigger keeps `Obs.closures`.** -/
theorem closures_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {sfx : List (Ev Msg)}
    (quiet : ∀ e ∈ entries sfx, QuietEntry e) :
    TcpLayerTopFrame.Obs.closures.Kept deviceMtu nm l inc l' sfx := by
  show StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log) →
    StreamClosed deviceMtu (network (TcpLayerTopFrame.Inc.appendOwn inc sfx).pair) inc.agreed
      (entries (TcpLayerTopFrame.Inc.appendOwn inc sfx).log)
  intro h
  rw [TcpLayerTopFrame.appendOwn_entries]
  exact h.append quiet

/-- One entry that is no trigger keeps `Obs.closures`. -/
theorem closures_kept_one {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (quiet : QuietEntry e) :
    TcpLayerTopFrame.Obs.closures.Kept deviceMtu nm l inc l' [.entry e] :=
  closures_kept (by
    intro e' he'
    have : entries [Ev.entry e] = [e] := rfl
    rw [this, List.mem_singleton] at he'
    subst he'
    exact quiet)

end TcpLayerTopStreamClosed
