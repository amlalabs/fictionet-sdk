import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Flight.SentOnceHistory
import TcpProtoSpec.TcpAuditR3Witnesses.LossRtt

/-! # Examples: the send time of a segment sent once

A connection sends four octets at 20 ms (`f1Data1`). In one log that is all; in the other the same
octets go again at 1020 ms (`f1Retx1`). The packet table holds them with the send time 20 in the
first case and marked `RESENT` in the second. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck
open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses
open TcpLayerFlight TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- The four octets, sent at `sentAt`. -/
def fourOctets (sentAt : U64) : flight.PacketRun :=
  { start := 4294968297#u64, «end» := 4294968301#u64, packet_len := 4#u64, sent_at := sentAt }

/-- A table with one place, which holds the four octets. -/
def fourTable (sentAt : U64) : flight.Flight (Slice assemble.Run) :=
  { TcpEffect.flightNew (E := Slice assemble.Run) none with
    arena := some (runRows (List.replicate 2 { start := 0#u64, «end» := 0#u64 }))
    capacity := 1#usize
    len := 1#usize
    tail := fourOctets sentAt }

/-- The row that sent them: ISS is 1000, SND.UNA 1001 and SND.MAX 1005. It reads 120 ms, and Karn's
algorithm times no segment. -/
def fourRow (sentAt : U64) : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        send := { row.incarnation.send with
          iss := 4294968296#u64, una := 4294968297#u64, «next» := 4294968301#u64,
          «max» := 4294968301#u64 },
        karn := { seq := 0#u64, sent_at := 200#u64, active := false, measured := 0#u64 },
        rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT },
    now := 120#u64,
    flight := fourTable sentAt,
    send_buffer := { storage := sl [1#u8, 2#u8, 3#u8, 4#u8], size := 4#usize, start := 0#usize, len := 4#usize } }

/-- Sent once. -/
def sentOnceLog : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore, .sent f1Data1 sMore]

/-- Sent twice. -/
def sentTwiceLog : List (Entry Unit) := sentOnceLog ++ [.sent f1Retx1 sMore]

theorem fourTable_groups (sentAt : U64) :
    flightGroups lawfulRuns (fourTable sentAt) = [fourOctets sentAt] := rfl

theorem fourRow_table (sentAt : U64) : RowFlightWf lawfulRuns (fourRow sentAt) where
  cap := by
    refine ⟨Or.inr ⟨?_, fun none => (Nat.one_ne_zero none).elim, fun _ => ⟨Nat.zero_lt_one, Nat.le_refl _⟩⟩⟩
    simp [fourRow, fourTable, lawfulRuns, Slice.length]
  empty_tail h := by cases h
  groups_wf i h := by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp h
    exact ⟨(by decide : 0 < 4), (by decide : 4 ≤ 1073741826), (by decide : 4294968297 < 4294968301),
      (by decide : 4 ∣ 4294968301 - 4294968297), Nat.le_refl 4294968301, Nat.le_refl 4294968301⟩
  groups_sorted i j before h := by
    have : j < 1 := h
    omega
  groups_past_iss i h := by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp h
    exact (by decide : 4294968296 < 4294968297)
  retry_end_le := Nat.zero_le _
  retry_after_syn h := (h rfl).elim
  fin_storage h := h.elim (fun size => (size rfl).elim) nofun

theorem fourRow_limit (sentAt : U64) : (fourRow sentAt).send.max.val ≤ seq.LIMIT.val := by
  rw [seq.LIMIT_val]
  change 4294968301 ≤ _
  norm_num

/-- A packet with a send time in that table is the four octets. -/
theorem fourTable_packet {sentAt t : U64} {first last : Nat}
    (packet : HasPacket lawfulRuns (fourTable sentAt) t first last) :
    sentAt ≠ flight.RESENT ∧ t = sentAt ∧ first = 4294968297 ∧ last = 4294968301 := by
  obtain ⟨known, g, held, rfl, low, high, size, -⟩ := packet
  rw [fourTable_groups, List.mem_singleton] at held
  subst held
  have low : 4294968297 ≤ first := low
  have high : last ≤ 4294968301 := high
  have size : last = first + 4 := size
  exact ⟨known, rfl, by omega, by omega⟩

theorem twenty_known : 20#u64 ≠ flight.RESENT := by unfold flight.RESENT; decide

/-- The ACK of the four octets, sent once, covers a packet with the send time 20. -/
theorem fourTable_once : SentOnceFrom lawfulRuns (fourTable 20#u64) 4294968297#u64 4294968301#u64
    seq.FAR 20#u64 4294968297 4294968301 := by
  have held : fourOctets 20#u64 ∈ flightGroups lawfulRuns (fourTable 20#u64) := by
    rw [fourTable_groups]; exact List.mem_singleton_self _
  exact ⟨⟨twenty_known, _, held, rfl, Nat.le_refl _, Nat.le_refl _, rfl, ⟨0, rfl⟩⟩, Nat.le_refl _,
    by decide, Nat.le_refl _, by rw [seq.FAR_val]; decide,
    fun y low acked _ => ⟨_, held, low, acked, twenty_known⟩, fun _ => rfl⟩

/-- The table answers when the four octets went. -/
theorem sent_once_wit : flight.Flight.sent_once asRefRuns asMutRuns (fourTable 20#u64)
    4294968297#u64 4294968301#u64 seq.FAR = ok 20#u64 := by
  obtain ⟨answer, run, exact_⟩ := sent_once_rfc (fourRow_table 20#u64) (fourRow_limit _)
    4294968297#u64 4294968301#u64 seq.FAR
  obtain rfl := (exact_ 20#u64 twenty_known).mpr ⟨_, _, fourTable_once⟩
  exact run

/-- The log with one sending is what the table with a send time stands for. -/
theorem sentOnce_history :
    TcpLayerPathRetry.FlightSentOnce lawfulRuns (fourRow 20#u64) agreed sentOnceLog := by
  intro sentAt first last packet _
  obtain ⟨-, rfl, rfl, rfl⟩ := fourTable_packet packet
  refine ⟨3, f1Data1, ⟨sMore, rfl⟩, rfl, by decide +kernel, by decide +kernel, .inl (by decide +kernel),
    .inl fun j inside other z m entry _ y carried _ => ?_⟩
  have inside : j < 4 := inside
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases entry
  · exact PrivateHelpers.forall_occupies f1Data1.seg (fun y => occupies openSyn.seg y = false)
      (by decide +kernel) y carried
  · exact PrivateHelpers.forall_occupies f1Data1.seg (fun y => occupies synAckAck.seg y = false)
      (by decide +kernel) y carried

/-- The time the table gives is when the segment in that log went. -/
theorem sent_time_from_log : ∃ i s n, sentOnceLog[i]? = some (.sent s n) ∧ s.t = 20 ∧
    sentOnce agreed sentOnceLog i s := by
  obtain ⟨i, s, n, _, _, entry, time, -, once, -⟩ := sent_once_history_rfc (fourRow_table 20#u64)
    (fourRow_limit _) sentOnce_history (TcpEffect.sending_fin_at_eq _) sent_once_wit twenty_known
  exact ⟨i, s, n, entry, time, once⟩

/-- The log with two sendings is what the table without a send time stands for. -/
theorem sentTwice_history :
    TcpLayerPathRetry.FlightSentOnce lawfulRuns (fourRow flight.RESENT) agreed sentTwiceLog :=
  fun _ _ _ packet _ => ((fourTable_packet packet).1 rfl).elim

/-- In that log no segment that went at 20 ms went once. -/
theorem sentTwice_none {i : Nat} {s : Tx} {n : SendMore} (entry : sentTwiceLog[i]? = some (.sent s n))
    (time : s.t = 20) : ¬ sentOnce agreed sentTwiceLog i s := by
  intro once
  have inside : i < 5 := (List.getElem?_eq_some_iff.mp entry).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    cases entry <;> try exact absurd time (by decide)
  have clear := once 4 (by decide) (by decide) f1Retx1 sMore rfl (by decide +kernel) 1001
    (by decide +kernel) fun l low high => by
      obtain rfl : l = 4 := Nat.le_antisymm high low
      decide +kernel
  revert clear
  decide +kernel

theorem fourRow_sent_karn : output.Conn.sent_karn asRef asMut asRefRuns asMutRuns (fourRow 20#u64)
    0#u64 10#u64 10#u64 50#u64 = ok (fourRow 20#u64) := by
  rw [TcpEffect.sent_karn_retransmit_eq asRef asMut asRefRuns asMutRuns _ _ _ _ _ (by decide)]
  rfl

theorem fourRow_sample_karn : arrive.Conn.sample_karn asRef asMut asRefRuns asMutRuns
    (fourRow 20#u64) = ok (congestion.NO_RTT, fourRow 20#u64) :=
  (TcpEffect.sample_karn_effect asRef asMut asRefRuns asMutRuns _ _ _).mpr
    (.early (show (120#u64 : U64) < 200#u64 from by decide))

/-- An ACK of the four octets, sent once, is measured: the estimator takes a sample. -/
theorem sample_taken_wit : ∃ c',
    arrive.Conn.sample_from_ack asRef asMut asRefRuns asMutRuns (fourRow 20#u64) none 4294968297#u64
      4294968301#u64 = ok c' ∧
    c'.incarnation.karn.measured = 4294968301#u64 := by
  have valid : (RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT).Valid := by
    simp [RttProofs.config, fictionet_core.rtt.TcpConfig.DEFAULT, RttSpec.Tcp.Config.Valid]
  have bounded : (RttProofs.tcp row.incarnation.rtt).Bounded :=
    ⟨Nat.zero_le _, Nat.zero_le _, nofun⟩
  obtain ⟨t, observe, -⟩ := TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_observe_spec _ _
    (TcpEffect.sentSample (fourRow 20#u64) 20#u64) valid bounded)
  obtain ⟨m, e, observed, -⟩ := TcpLayerTopCloseArriveAckSpec.observe_rtt_ok asRef asMut asRefRuns
    asMutRuns (fourRow 20#u64) (TcpEffect.sentSample (fourRow 20#u64) 20#u64) t (by decide) observe
  obtain ⟨i, first, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := (fourRow 20#u64).incarnation.send.iss) (y := 1#u64)
      (by simp [fourRow]; scalar_tac))
  have kept (pass : Bool) : TcpEffect.rounded (fourRow 20#u64) 4294968301#u64 pass = fourRow 20#u64 := by
    unfold TcpEffect.rounded
    rw [TcpEffect.Congestion.hyRound_of_off _ _ _ (by decide), ite_self]
  have own := (TcpEffect.sample_own_clock_effect asRef asMut asRefRuns asMutRuns (fourRow 20#u64) _
    4294968297#u64 4294968301#u64 _).mpr (.fresh (.inl rfl) (by decide) sent_once_wit
      twenty_known
      ((TcpEffect.sample_sent_effect asRef asMut asRefRuns asMutRuns _ _ _ _).mpr
        (.observed (by decide) observed)))
  refine ⟨_, (TcpEffect.sample_from_ack_effect asRef asMut asRefRuns asMutRuns _ _ none _ _).mpr
    (.own first (by rw [kept]; exact own) (.inr (.inr rfl))), ?_⟩
  unfold TcpEffect.sampled
  split <;> rfl

/-- A table that never gives a send time does not meet the statement. -/
theorem never_measured_refuted : ¬ AnswersSentOnce fun _ _ _ _ _ _ => ok flight.RESENT := by
  intro claim
  obtain ⟨_, run, exact_⟩ := claim (fourRow_table 20#u64) (fourRow_limit _) 4294968297#u64
    4294968301#u64 seq.FAR
  exact twenty_known ((Library.ok_inj run).trans
    ((exact_ 20#u64 twenty_known).mpr ⟨_, _, fourTable_once⟩)).symm

/-- A table that gives a send time for a segment sent twice does not meet the statement. -/
theorem sent_twice_refuted : ¬ SendTimesFromLog fun _ _ _ _ _ _ => ok 20#u64 := by
  intro claim
  obtain ⟨_, _, _, _, _, entry, time, -, once, -⟩ := claim (ack := 4294968301#u64)
    (fourRow_table flight.RESENT) (fourRow_limit _) sentTwice_history
    (TcpEffect.sending_fin_at_eq _) rfl twenty_known
  exact sentTwice_none entry time once

#print axioms sample_taken_wit
#print axioms sent_time_from_log
#print axioms never_measured_refuted
#print axioms sent_twice_refuted

end TcpLayerAcceptance
