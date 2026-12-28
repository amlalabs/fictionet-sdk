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
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Scoreboard

/-!
# The R1 facts of a row across a sent segment

A send adds no counted timeout. A segment that occupies SND.UNA leaves SND.NXT past it, so the
advice clause asks nothing after it; any other segment keeps the advice since the last send of
SND.UNA (`AdviceSince.snoc_sent`). The stall goes on across the send: a physical stall by the
caller's `flight`, the stall of a held first segment by its handoff clock, which its first wire
send keeps (`sameR1Stall_snoc_sent`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A segment that is no probe of the closed window keeps a running ordinary RTO clock. -/
theorem ordinaryRtoStallSince_sent_keep (a : Agreed) (tr : List (Entry Msg)) (x : Tx)
    (m : SendMore) (y : UInt32) (plain : isWindowProbe a tr x.seg = false) {s : Nat}
    (h : ordinaryRtoStallSince a tr y = some s) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) y = some s := by
  have e : ∀ tr' : List (Entry Msg), ordinaryRtoStallSince a tr' y =
      (((deferredRtoOrigin a tr').filter (fun o => o.seq == y)).map (·.time)).or
        (stalledSince a tr' y) := fun _ => rfl
  rw [e, deferredRtoOrigin_snoc_plain a tr x m plain]
  rw [e] at h
  cases hd : ((deferredRtoOrigin a tr).filter (fun o => o.seq == y)).map (·.time) with
  | some d =>
    rw [hd] at h
    simp only [Option.some_or] at h ⊢
    exact h
  | none =>
    rw [hd] at h
    simp only [Option.none_or] at h ⊢
    exact stalledSince_sent_keep a tr x m y h

/-- A stall that runs to the end of the log runs across a send after which `y` is still the
oldest RTO position: a physical stall by `flight`, a held first segment's by its clock. -/
theorem sameR1Stall_snoc_sent {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {x : Tx}
    {m : SendMore}
    (flight : ∀ k, sameStall a tr y k tr.length →
      sameStall a (tr ++ [Entry.sent x m]) y k (tr ++ [Entry.sent x m]).length)
    (hpos' : earliestRtoPosition a (tr ++ [Entry.sent x m]) = some y) (k : Nat)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [Entry.sent x m]) y k (tr ++ [Entry.sent x m]).length := by
  have hlen : (tr ++ [Entry.sent x m]).length = tr.length + 1 := by simp
  rcases h with st | ⟨hkj, ⟨o, ho, hseq, act⟩, win⟩
  · exact Or.inl (flight k st)
  · have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r mm hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · have hl : l = (tr ++ [Entry.sent x m]).length := by omega
        rw [hl, List.take_length]
        exact ⟨hpos', ordinaryRtoStallSince_sent_keep a tr x m y
          (isWindowProbe_false_of_position hpos') clock⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r mm hkl hlt hget
      · have hl : l = tr.length := by omega
        subst hl
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        cases hget

variable {Bf Rn : Type}

/-- With a stall that runs to the end of the log after a send, the segment was no probe of the
closed window. -/
theorem isWindowProbe_false_of_stall {a : Agreed} {tr : List (Entry Msg)} {x : Tx} {m : SendMore}
    {y : UInt32} {k : Nat}
    (stall : sameR1Stall a (tr ++ [Entry.sent x m]) y k (tr ++ [Entry.sent x m]).length) :
    isWindowProbe a tr x.seg = false := by
  rcases stall with physical | ⟨before, ⟨_, _, _, act⟩, _⟩
  · have last := (physical.2.1 _ (Nat.le_of_lt physical.1) (Nat.le_refl _)).1
    rw [List.take_length] at last
    exact isWindowProbe_false_of_outstanding last
  · have last := (act _ (Nat.le_of_lt before) (Nat.le_refl _)).1
    rw [List.take_length] at last
    exact isWindowProbe_false_of_position last

/-- **The R1 facts across a sent segment.** -/
theorem R1Row.sent {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Tx} {m : SendMore}
    (h : R1Row row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una)
    (recover : row'.congestion.recover = row.congestion.recover)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent x m])
    (counted : 0 < retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
      row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred)
    (nextCases : row'.send.next = row'.send.una →
      row.send.next = row.send.una ∧
        (streamSend inc.agreed (proj (entries inc.log)) x.seg = true →
          occupies x.seg (r1Pos row) = false))
    (answeredKept : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
      row'.send.next = row'.send.una →
      probesAnswered inc'.agreed inc'.proto = false →
      probesAnswered inc.agreed inc.proto = false)
    (synAck : SynAckFirst row inc → row'.send.next = row'.send.una → SynAckFirst row' inc')
    (stall : isWindowProbe inc.agreed (entries inc.log) x.seg = false →
      ∀ k, sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k (entries inc.log).length →
        sameR1Stall inc.agreed (entries inc.log ++ [Entry.sent x m]) (r1Pos row) k
          (entries inc.log ++ [Entry.sent x m]).length)
    (plain : HasFourTuple row'.state → (row'.send.una.val < row'.send.max.val ∨
        row'.retrans.first_handoff = .Deferred) →
      isWindowProbe inc.agreed (entries inc.log) x.seg = false)
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨
        row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true →
      row.retrans.r1_advised = true ∧
        (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred))
    (settings : row'.settings.reports = .On → row.settings.reports = .On)
    (clock' : R1Clock row') :
    R1Row row' inc' := by
  have hy : r1Pos row' = r1Pos row := by
    show UInt32.ofNat row'.send.una.val = UInt32.ofNat row.send.una.val
    rw [una]
  have nt : ∀ t, (Entry.sent x m : Entry Msg) ≠ .timerExpired t := fun t h => by cases h
  have count := retransmissionTimeouts_snoc_le inc.agreed (entries inc.log) (.sent x m)
    (r1Pos row) nt
  refine ⟨fun f _ pos => ?_, fun f nx cnt pa nsa => ?_, fun f => ?_, fun f run adv on => ?_,
    clock'⟩
  · rw [agreed, log, hy] at pos
    rw [una, recover, recovery]
    exact h.guard (four f) (counted (by omega)) (by omega)
  · rw [agreed, log, hy] at cnt
    obtain ⟨nx0, noOcc⟩ := nextCases nx
    show AdviceSince inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    exact (h.advice (four f) nx0 (by omega) (answeredKept (by omega) nx pa)
      (fun s => nsa (synAck s nx))).snoc_sent noOcc
  · show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    intro k₀ t₀ running
    exact (h.report (four f)).append (fun e he t heq => by
      rw [List.mem_singleton] at he
      subst he
      cases heq) (stall (isWindowProbe_false_of_stall running)) k₀ t₀ running
  · obtain ⟨old, run0⟩ := advisedKept run adv
    obtain ⟨k, t, st, hr, rep⟩ := h.advised (four f) run0 old (settings on)
    have hk := sameR1Stall_lt st
    rw [agreed, log, hy]
    exact ⟨k, t, stall (plain f run) k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
      by rw [List.getElem?_append_left hk]; exact rep⟩

/-- **A send that keeps the row's R1 parts and the stall** (no stream send of SND.UNA, the
sender's state kept: a reset reply). -/
theorem R1Row.snoc_sent_keep {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Tx}
    {m : SendMore} (h : R1Row row inc)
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
    (log : entries inc'.log = entries inc.log ++ [.sent x m])
    (noOcc : streamSend inc.agreed (proj (entries inc.log)) x.seg = true →
      occupies x.seg (r1Pos row) = false)
    (calm : Calm inc.agreed (entries inc.log) [.sent x m])
    (answered : probesAnswered inc'.agreed inc'.proto = false →
      probesAnswered inc.agreed inc.proto = false)
    (peer : (peerSyn inc.proto).isSome = true → (peerSyn inc'.proto).isSome = true)
    (syns : ourSyns inc'.proto = ourSyns inc.proto) :
    R1Row row' inc' := by
  have hy : r1Pos row' = r1Pos row := by
    show UInt32.ofNat row'.send.una.val = UInt32.ofNat row.send.una.val
    rw [una]
  have nt : ∀ t, (Entry.sent x m : Entry Msg) ≠ .timerExpired t := fun t h => by cases h
  have count := retransmissionTimeouts_snoc_le inc.agreed (entries inc.log) (.sent x m)
    (r1Pos row) nt
  have running : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) := by
    rw [una, smax, handoff]; exact id
  have ext : ∀ k, sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k (entries inc.log).length →
      sameR1Stall inc.agreed (entries inc.log ++ [Entry.sent x m]) (r1Pos row) k
        (entries inc.log ++ [Entry.sent x m]).length :=
    fun k st => sameR1Stall_append_calm calm st
  refine ⟨fun f run pos => ?_, fun f nx cnt pa nsa => ?_, fun f => ?_, fun f run adv on => ?_,
    clock h.clock⟩
  · rw [agreed, log, hy] at pos
    rw [una, recover, recovery]
    exact h.guard (four f) (running run) (by omega)
  · rw [agreed, log, hy] at cnt
    show AdviceSince inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    refine (h.advice (four f) (by rw [← next, ← una]; exact nx) (by omega) (answered pa) ?_).snoc_sent
      noOcc
    intro s
    exact nsa ⟨by rw [una, iss]; exact s.1, by rw [iss, smax]; exact s.2.1, peer s.2.2.1,
      by rw [syns]; exact s.2.2.2⟩
  · show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    exact (h.report (four f)).append (fun e he t heq => by
      rw [List.mem_singleton] at he
      subst he
      cases heq) ext
  · obtain ⟨k, t, st, hr, rep⟩ := h.advised (four f) (running run) (by rw [← advised]; exact adv)
      (by rw [← settings]; exact on)
    have hk := sameR1Stall_lt st
    rw [agreed, log, hy]
    exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
      by rw [List.getElem?_append_left hk]; exact rep⟩

#print axioms sameR1Stall_snoc_sent
#print axioms R1Row.sent

end TcpLayerTopRowRecovery
