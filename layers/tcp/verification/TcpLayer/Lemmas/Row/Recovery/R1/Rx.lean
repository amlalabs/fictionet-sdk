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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard

/-!
# The R1 facts of a row across an arrival

An arrival and its reactions append entries that are no sends and no timer expiries, so the
timeout count of a position never grows across them.

* `R1Row.of_advance`: the arrival moved SND.UNA. The new position was not the oldest RTO
  position before, so it has no counted timeout: the guard and the advice ask nothing. No
  earlier expiry is in the new position's stall (the log's SND.UNA moved), so no report is
  owed; the native row clears its reported mark.
* `R1Row.of_received`: SND.UNA is kept. The count is kept or reset, so the old facts carry
  across the entries: the advice by `AdviceSince.append_nosend`, the report along the stall
  when the arrival keeps it (`stall`, left) or with nothing owed when it ends it (right).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type}

/-- **An arrival that moves SND.UNA.** -/
theorem R1Row.of_advance {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    (noTimer : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (posOld : earliestRtoPosition inc.agreed (entries inc.log) ≠ some (r1Pos row'))
    (unaMoved : (sndState inc.agreed (proj (entries inc.log))).una ≠
      (sndState inc.agreed (proj (entries inc.log ++ es))).una)
    (advisedOff : HasFourTuple row'.state →
      (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = false)
    (clock' : R1Clock row') :
    R1Row row' inc' := by
  have zero : retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row') = 0 := by
    have le := retransmissionTimeouts_append_le inc.agreed (entries inc.log) es (r1Pos row')
      noTimer
    rw [retransmissionTimeouts_of_no_position _ _ _ posOld] at le
    rw [agreed, log]
    omega
  refine ⟨fun _ _ pos => (by omega), fun _ _ cnt => (by omega), fun _ => ?_,
    fun f run adv _ => (by rw [advisedOff f run] at adv; cases adv), clock'⟩
  show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
  rw [agreed, log]
  refine ReportInStall.of_fresh (fun k₀ t₀ timer stall => ?_)
  have hlt : k₀ < (entries inc.log).length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at timer
    exact noTimer _ (List.mem_of_getElem? timer) t₀ rfl
  have full : (entries inc.log ++ es).take (entries inc.log ++ es).length =
      entries inc.log ++ es := List.take_length
  have pre : (entries inc.log ++ es).take (entries inc.log).length = entries inc.log := by simp
  have len : (entries inc.log).length ≤ (entries inc.log ++ es).length := by simp
  rcases stall with ⟨_, st, _⟩ | ⟨_, ⟨o, _, _, act⟩, _⟩
  · have at0 := (st (entries inc.log).length (Nat.le_of_lt hlt) len).2
    rw [pre, full] at at0
    exact unaMoved at0
  · have at0 := (act (entries inc.log).length (Nat.le_of_lt hlt) len).1
    rw [pre] at at0
    exact posOld at0

/-- **An arrival that keeps SND.UNA.** -/
theorem R1Row.of_received {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : R1Row row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (next : row'.send.next = row.send.next)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    (noTimer : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (noSend : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (guardKept : 0 < retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row) →
      row.send.una.val ≤ row.congestion.recover.val ∧ row.congestion.recovery ≠ .Fast →
      row'.send.una.val ≤ row'.congestion.recover.val ∧ row'.congestion.recovery ≠ .Fast)
    (answeredKept : 3 ≤ retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row) →
      probesAnswered inc'.agreed inc'.proto = false →
      probesAnswered inc.agreed inc.proto = false)
    (peer : (peerSyn inc.proto).isSome = true → (peerSyn inc'.proto).isSome = true)
    (syns : ourSyns inc'.proto = ourSyns inc.proto)
    (stall : (∀ k, sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k
          (entries inc.log).length →
        sameR1Stall inc.agreed (entries inc.log ++ es) (r1Pos row) k
          (entries inc.log ++ es).length) ∨
      ((∀ k₀, k₀ < (entries inc.log).length →
        ¬ sameR1Stall inc.agreed (entries inc.log ++ es) (r1Pos row) k₀
          (entries inc.log ++ es).length) ∧
        (HasFourTuple row'.state → row'.retrans.r1_advised = false)))
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true → row'.settings.reports = .On →
      row.retrans.r1_advised = true ∧ row.settings.reports = .On)
    (clock' : R1Clock row') :
    R1Row row' inc' := by
  have hy : r1Pos row' = r1Pos row := by
    show UInt32.ofNat row'.send.una.val = UInt32.ofNat row.send.una.val
    rw [una]
  have count := retransmissionTimeouts_append_le inc.agreed (entries inc.log) es (r1Pos row)
    noTimer
  have running : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) := by
    rw [una, smax, handoff]; exact id
  refine ⟨fun f run pos => ?_, fun f nx cnt pa nsa => ?_, fun f => ?_, fun f run adv on => ?_,
    clock'⟩
  · rw [hy] at pos
    have pos0 := pos
    rw [agreed, log] at pos0
    exact guardKept pos (h.guard (four f) (running run) (by omega))
  · rw [hy] at cnt
    have cnt0 := cnt
    rw [agreed, log] at cnt0
    show AdviceSince inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    refine (h.advice (four f) (by rw [← next, ← una]; exact nx) (by omega)
      (answeredKept cnt pa) ?_).append_nosend noSend
    intro s
    exact nsa ⟨by rw [una, iss]; exact s.1, by rw [iss, smax]; exact s.2.1, peer s.2.2.1,
      by rw [syns]; exact s.2.2.2⟩
  · show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    rcases stall with ext | ⟨broken, _⟩
    · exact (h.report (four f)).append noTimer ext
    · refine ReportInStall.of_fresh (fun k₀ t₀ timer st => ?_)
      have hlt : k₀ < (entries inc.log).length := by
        by_contra hge
        rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at timer
        exact noTimer _ (List.mem_of_getElem? timer) t₀ rfl
      exact broken k₀ hlt st
  · rcases stall with ext | ⟨_, off⟩
    · obtain ⟨old, on0⟩ := advisedKept run adv on
      obtain ⟨k, t, st, hr, rep⟩ := h.advised (four f) (running run) old on0
      have hk := sameR1Stall_lt st
      rw [agreed, log, hy]
      exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
        by rw [List.getElem?_append_left hk]; exact rep⟩
    · rw [off f] at adv
      cases adv

/-- With nothing outstanding no position is outstanding. -/
theorem outstanding_false_of_idle {a : Agreed} {p : List Event}
    (h : earliestOutstanding a p = none) (y : UInt32) :
    outstanding (sndState a p) y = false := by
  unfold earliestOutstanding at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    unfold outstanding
    cases hi : (sndState a p).iss.isSome
    · rfl
    · simp only [hi, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hc
      rw [hc]
      simp [inRange32]

/-- **Arming the retry timer for a first segment held below TCP**: the count starts at zero
and no earlier expiry is in the new stall. -/
theorem R1Row.lowerDeferred {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat} {syn : Bool}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.lowerDeferred t (r1Pos row') syn])
    (flight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none)
    (origin : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (advisedOff : row'.retrans.r1_advised = false)
    (count : row'.retrans.retransmissions.val = 0) :
    R1Row row' inc' := by
  have zero : retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row') = 0 := by
    rw [agreed, log]
    exact retransmissionTimeouts_snoc_lowerDeferred _ _ t _ syn flight origin
  refine ⟨fun _ _ pos => (by omega), fun _ _ cnt => (by omega), fun _ => ?_,
    fun _ _ adv _ => (by rw [advisedOff] at adv; cases adv), fun _ _ _ _ _ => count⟩
  show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
  rw [agreed, log]
  refine ReportInStall.of_fresh (fun k₀ t₀ timer stall => ?_)
  have hlt : k₀ < (entries inc.log).length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at timer
    have mem := List.mem_of_getElem? timer
    rw [List.mem_singleton] at mem
    cases mem
  have pre : (entries inc.log ++ [Entry.lowerDeferred t (r1Pos row') syn]).take
      (entries inc.log).length = entries inc.log := by simp
  have len : (entries inc.log).length ≤
      (entries inc.log ++ [Entry.lowerDeferred t (r1Pos row') syn]).length := by simp
  rcases stall with ⟨_, st, _⟩ | ⟨_, ⟨o, _, _, act⟩, _⟩
  · have at0 := (st (entries inc.log).length (Nat.le_of_lt hlt) len).1
    rw [pre, outstanding_false_of_idle flight] at at0
    cases at0
  · have at0 := (act (entries inc.log).length (Nat.le_of_lt hlt) len).1
    rw [pre] at at0
    simp [earliestRtoPosition, flight, origin] at at0

/-- **A row with nothing outstanding and no first segment held**: no position has a count
and no stall is running. -/
theorem R1Row.of_idle {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val)
    (handoff : row.retrans.first_handoff = .None)
    (flight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none)
    (origin : deferredRtoOrigin inc.agreed (entries inc.log) = none) :
    R1Row row inc := by
  have noPos : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) ≠ some y := by
    intro y h
    simp [earliestRtoPosition, flight, origin] at h
  have zero : retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) = 0 :=
    retransmissionTimeouts_of_no_position _ _ _ (noPos _)
  have notRunning : ¬ (row.send.una.val < row.send.max.val ∨
      row.retrans.first_handoff = .Deferred) := by
    rintro (lt | held)
    · omega
    · rw [handoff] at held; cases held
  refine ⟨fun _ run => absurd run notRunning, fun _ _ cnt => (by omega), fun _ => ?_,
    fun _ run => absurd run notRunning, fun _ run => absurd run notRunning⟩
  refine ReportInStall.of_fresh (fun k₀ t₀ _ stall => ?_)
  have hk := sameR1Stall_lt stall
  rcases stall with ⟨_, st, _⟩ | ⟨_, ⟨o, _, _, act⟩, _⟩
  · have at0 := (st (entries inc.log).length (Nat.le_of_lt hk) (Nat.le_refl _)).1
    rw [List.take_length, outstanding_false_of_idle flight] at at0
    cases at0
  · have at0 := (act (entries inc.log).length (Nat.le_of_lt hk) (Nat.le_refl _)).1
    rw [List.take_length] at at0
    exact noPos _ at0

/-- **Entries that are no expiries after a log with nothing outstanding and none held**, for a
row that has nothing outstanding and none held after them: no count, no stall. -/
theorem R1Row.of_idle_append {row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    (noTimer : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (flight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none)
    (origin : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (idle : row'.send.max.val ≤ row'.send.una.val)
    (handoff : row'.retrans.first_handoff = .None) :
    R1Row row' inc' := by
  have noPos : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) ≠ some y := by
    intro y h
    simp [earliestRtoPosition, flight, origin] at h
  have zero : retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row') = 0 := by
    have le := retransmissionTimeouts_append_le inc.agreed (entries inc.log) es (r1Pos row')
      noTimer
    rw [retransmissionTimeouts_of_no_position _ _ _ (noPos _)] at le
    rw [agreed, log]
    omega
  have notRunning : ¬ (row'.send.una.val < row'.send.max.val ∨
      row'.retrans.first_handoff = .Deferred) := by
    rintro (lt | held)
    · omega
    · rw [handoff] at held; cases held
  refine ⟨fun _ run => absurd run notRunning, fun _ _ cnt => (by omega), fun _ => ?_,
    fun _ run => absurd run notRunning, fun _ run => absurd run notRunning⟩
  show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
  rw [agreed, log]
  refine ReportInStall.of_fresh (fun k₀ t₀ timer stall => ?_)
  have hlt : k₀ < (entries inc.log).length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at timer
    exact noTimer _ (List.mem_of_getElem? timer) t₀ rfl
  have pre : (entries inc.log ++ es).take (entries inc.log).length = entries inc.log := by simp
  have len : (entries inc.log).length ≤ (entries inc.log ++ es).length := by simp
  rcases stall with ⟨_, st, _⟩ | ⟨_, ⟨o, _, _, act⟩, _⟩
  · have at0 := (st (entries inc.log).length (Nat.le_of_lt hlt) len).1
    rw [pre, outstanding_false_of_idle flight] at at0
    cases at0
  · have at0 := (act (entries inc.log).length (Nat.le_of_lt hlt) len).1
    rw [pre] at at0
    exact noPos _ at0

#print axioms R1Row.of_idle
#print axioms R1Row.lowerDeferred
/-- **Entries that are calm, no sends and no expiries**, for a row that keeps the parts the
facts read. -/
theorem R1Row.append_calm {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : R1Row row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (next : row'.send.next = row.send.next)
    (recover : row'.congestion.recover = row.congestion.recover)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (advised : row'.retrans.r1_advised = row.retrans.r1_advised)
    (settings : row'.settings.reports = row.settings.reports)
    (clock : R1Clock row → R1Clock row')
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    (calm : Calm inc.agreed (entries inc.log) es)
    (noTimer : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (noSend : ∀ e ∈ es, ∀ s n, e ≠ .sent s n)
    (answered : probesAnswered inc'.agreed inc'.proto = false →
      probesAnswered inc.agreed inc.proto = false)
    (peer : (peerSyn inc.proto).isSome = true → (peerSyn inc'.proto).isSome = true)
    (syns : ourSyns inc'.proto = ourSyns inc.proto) :
    R1Row row' inc' :=
  h.of_received four iss una smax next handoff agreed log noTimer noSend
    (fun _ g => by rw [una, recover, recovery]; exact g) (fun _ pa => answered pa) peer syns
    (Or.inl (fun k st => sameR1Stall_append_calm calm st))
    (fun _ adv on => ⟨by rw [← advised]; exact adv, by rw [← settings]; exact on⟩) (clock h.clock)

#print axioms R1Row.of_advance
#print axioms R1Row.of_received

end TcpLayerTopRowRecovery
