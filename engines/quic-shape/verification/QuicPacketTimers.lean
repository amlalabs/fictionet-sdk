module

public import QuicPacketRetention
public import QuicPacketTransitions
public import QuicRttTimers
public import Timers

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicPacketRecovery (getD_read)
open QuicShapeProofs (Ring)
open TableProofs (ok_of_spec)

namespace QuicPacketTimers

private theorem clockCeiling : core.num.U64.MAX.val = U64.max := by
  simp [core.num.U64.MAX, U64.max_eq, U64.rMax]

def lossCandidate (s : PacketSpace) (row : Nat) (delay : U64) : Option Nat :=
  let time := (s.sent_time.val.getD row 0#u64).val + delay.val
  if time ≤ U64.max then
    some (min time ((s.loss_time_ms.map (·.val)).getD time))
  else
    s.loss_time_ms.map (·.val)

/-- Keeping an eligible time threshold changes only the cached minimum.
A deadline past the machine clock leaves the cache unchanged. -/
theorem remember_loss_time_spec (s : PacketSpace) (row : Usize) (delay : U64)
    (inside : row.val < 128) :
    s.remember_loss_time row delay ⦃ t =>
      t = { s with loss_time_ms := t.loss_time_ms } ∧
      t.loss_time_ms.map (·.val) = lossCandidate s row.val delay ⦄ := by
  unfold PacketSpace.remember_loss_time
  step as ⟨sent, read⟩
  unfold lossCandidate
  rw [getD_read s.sent_time row.val 0#u64 sent inside read]
  obtain ⟨room, sub, remaining, _⟩ := ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := sent) (by rw [clockCeiling]; scalar_tac))
  rw [clockCeiling] at remaining
  rw [sub, bind_ok]
  split
  · have tooLate : ¬ sent.val + delay.val ≤ U64.max := by scalar_tac
    simp [tooLate, WP.spec_ok]
  · have fits : sent.val + delay.val ≤ U64.max := by scalar_tac
    obtain ⟨deadline, sum, value⟩ := ok_of_spec (U64.add_spec (x := sent) (y := delay) fits)
    simp only [sum, bind_ok, fits, ↓reduceIte]
    cases old : s.loss_time_ms with
    | none => simp [WP.spec_ok, ← value]
    | some previous =>
      simp only
      split
      · have earlier : previous.val ≤ deadline.val := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨by cases s; rfl, by simp [old, ← value, Nat.min_eq_right earlier]⟩
      · have earlier : deadline.val ≤ previous.val := by scalar_tac
        simp [WP.spec_ok, ← value, Nat.min_eq_left earlier]

/-- In this sender every appended record elicits an ACK, and retirement
only removes prefixes, so the tail contains the last such send. -/
def lastSent (s : PacketSpace) : Option Nat :=
  if s.len.val = 0 then none
  else some (s.sent_time.val.getD ((s.head.val + s.len.val - 1) % 128) 0#u64).val

theorem last_eliciting_sent_spec (s : PacketSpace) (ring : Ring s) :
    s.last_eliciting_sent_ms ⦃ t => t.map (·.val) = lastSent s ⦄ := by
  obtain ⟨length, head, _, _⟩ := ring
  unfold PacketSpace.last_eliciting_sent_ms lastSent
  simp only [SENT_SLOTS]
  split
  · rename_i empty
    rw [empty]
    simp [WP.spec_ok]
  · have nonempty : s.len.val ≠ 0 := by scalar_tac
    simp only [nonempty, ↓reduceIte]
    step as ⟨ending, endingValue⟩
    step as ⟨tail, tailValue⟩
    step as ⟨row, rowValue⟩
    have inside : row.val < 128 := by omega
    step as ⟨time, read⟩
    have atTail : row.val = (s.head.val + s.len.val - 1) % 128 := by omega
    have actual := getD_read s.sent_time row.val 0#u64 time inside read
    change some time.val = some (s.sent_time.val.getD ((s.head.val + s.len.val - 1) % 128) 0#u64).val
    rw [← atTail, actual]

def probeTime : RttSpec.TimerOutcome → Option Nat
  | .deadline time => some time
  | .lifetime _ => none

/-- Application recovery in the confirmed one-space packet path. The
snapshot's cached loss time has first priority. The ordinary PTO uses the
recorded send time, shared RTT backoff, and the independently armed idle row. -/
def expectedDeadline {A : Type} (s : Connection A) : Option Nat :=
  match s.application.loss_time_ms with
  | some time => some time.val
  | none =>
    if s.application.in_flight.val = 0 then none
    else match s.phase with
    | .Confirmed =>
      (lastSent s.application).bind fun sent =>
        let idle := (TimersProofs.specDeadline s.timers 2).getD U64.max
        probeTime (RttSpec.Quic.ptoWithin {} (QuicRttProofs.state s.recovery.rtt)
          .application true s.peer_max_ack_delay.val idle sent)
    | _ => none

theorem recovery_deadline_spec {A : Type} (crypto : Aead A) (s : Connection A)
    (ring : Ring s.application) :
    s.recovery_deadline crypto ⦃ r => r.map (·.val) = expectedDeadline s ⦄ := by
  unfold Connection.recovery_deadline expectedDeadline
  cases cached : s.application.loss_time_ms with
  | some time => simp [WP.spec_ok]
  | none =>
    by_cases empty : s.application.in_flight.val = 0
    · have zero : s.application.in_flight = 0#u64 := by scalar_tac
      simp [zero, WP.spec_ok]
    · have nonzero : s.application.in_flight ≠ 0#u64 := by scalar_tac
      cases phase : s.phase <;> simp [Connection.confirmed, phase, empty, nonzero, WP.spec_ok]
      obtain ⟨last, located, time⟩ := ok_of_spec (last_eliciting_sent_spec s.application ring)
      rw [located, bind_ok, ← time]
      cases last with
      | none => simp [WP.spec_ok]
      | some sent =>
        obtain ⟨idle, observed, whenIdle⟩ := TimersProofs.deadline_spec s.timers IDLE_TIMER
        have idleRow : IDLE_TIMER.val = 2 := by simp [IDLE_TIMER]
        rw [idleRow] at whenIdle
        change idle.map (·.val) = TimersProofs.specDeadline s.timers 2 at whenIdle
        rw [← whenIdle]
        simp only [observed, Option.map_some, Option.bind_some, bind_ok]
        let stop := idle.getD core.num.U64.MAX
        have stopValue : stop.val = (idle.map (·.val)).getD U64.max := by
          cases idle with
          | none => exact clockCeiling
          | some d => rfl
        have defaultConfig : fictionet_core.rtt.quic.Config.Insts.CoreDefaultDefault.default =
            ok ⟨333#u64, 1#u64⟩ := rfl
        rw [← stopValue]
        obtain ⟨decision, call, exactTime⟩ := ok_of_spec (QuicRttTimers.pto_spec s.recovery.rtt
          ⟨333#u64, 1#u64⟩ .Application true s.peer_max_ack_delay stop sent (by decide))
        change RttProofs.outcome decision = RttSpec.Quic.ptoWithin {}
          (QuicRttProofs.state s.recovery.rtt) .application true s.peer_max_ack_delay.val stop.val sent.val
          at exactTime
        cases idle <;> simp only [stop, Option.getD_none, Option.getD_some] at call exactTime ⊢
        all_goals
          simp only [defaultConfig, bind_ok, call, ← exactTime]
          cases decision <;> simp [WP.spec_ok, probeTime, RttProofs.outcome]

/-- The recovery timer row has room even when the table is full. Arming
or cancelling it preserves the other rows and every non-timer field. -/
theorem rearm_loss_spec {A : Type} (crypto : Aead A) (s : Connection A)
    (ring : Ring s.application) (heap : TimersProofs.HeapInv s.timers) :
    s.rearm_loss crypto ⦃ next =>
      next = { s with timers := next.timers } ∧ TimersProofs.HeapInv next.timers ∧
      ∀ row, TimersProofs.specDeadline next.timers row = if row = 0 then expectedDeadline s
        else TimersProofs.specDeadline s.timers row ⦄ := by
  unfold Connection.rearm_loss
  obtain ⟨deadline, decideTime, expected⟩ := ok_of_spec (recovery_deadline_spec crypto s ring)
  rw [decideTime, bind_ok]
  have lossRow : LOSS_TIMER.val = 0 := by simp [LOSS_TIMER]
  have inside : LOSS_TIMER.val < (3#usize : Usize).val := by simp [lossRow]
  cases deadline with
  | none =>
    obtain ⟨timers, cancelled, heap', sameTime, _, rows⟩ :=
      TimersProofs.cancel_spec s.timers heap LOSS_TIMER
    simp only [cancelled, bind_ok, WP.spec_ok]
    refine ⟨trivial, heap', fun row => ?_⟩
    have nowEmpty : expectedDeadline s = none := expected.symm
    have sameDeadline : TimersProofs.deadlineOf timers = TimersProofs.deadlineOf s.timers := by
      unfold TimersProofs.deadlineOf
      rw [sameTime]
    by_cases rowZero : row = 0
    · subst row
      have gone : ¬ TimersProofs.slotOf timers 0 < timers.len.val := by
        intro live
        exact ((rows 0 (by decide)).mp live).2 lossRow.symm
      simp [TimersProofs.specDeadline, gone, nowEmpty]
    · by_cases rowFits : row < 3
      · have sameSlot := rows row (show row < (3#usize : Usize).val from rowFits)
        rw [lossRow] at sameSlot
        simp [TimersProofs.specDeadline, rowFits, rowZero, sameSlot, sameDeadline]
      · simp [TimersProofs.specDeadline, rowFits, rowZero]
  | some time =>
    have room : TimersProofs.slotOf s.timers LOSS_TIMER.val < s.timers.len.val ∨
        s.timers.len.val < (3#usize : Usize).val := by
      by_cases armed : TimersProofs.slotOf s.timers LOSS_TIMER.val < s.timers.len.val
      · exact .inl armed
      · exact .inr (TimersProofs.indexed_len_lt heap.1 inside armed)
    have arm := TimersProofs.arm_spec s.timers heap LOSS_TIMER time
    simp only [inside, room, ↓reduceIte] at arm
    obtain ⟨timers, armed, heap', changed, _, rows⟩ := arm
    simp only [armed, bind_ok]
    change (ok ({ s with timers := timers } : Connection A)) ⦃ n => _ ⦄
    rw [WP.spec_ok]
    refine ⟨rfl, heap', fun row => ?_⟩
    have timeValue : expectedDeadline s = some time.val := expected.symm
    by_cases rowFits : row < 3
    · have rowAfter := rows row (show row < (3#usize : Usize).val from rowFits)
      rw [lossRow] at rowAfter
      by_cases rowZero : row = 0
      · subst row
        have present := rowAfter.mpr (Or.inr rfl)
        simp [TimersProofs.specDeadline, present, lossRow, changed, TimersProofs.update, timeValue]
      · simp [TimersProofs.specDeadline, rowFits, rowAfter, lossRow, changed, TimersProofs.update, rowZero]
    · have nonzero : row ≠ 0 := by omega
      simp [TimersProofs.specDeadline, rowFits, nonzero]

/-- The protected writer leaves packet bytes and connection state intact on
flight-charge refusal, before header construction and sealing. -/
theorem protected_flight_refuses {A : Type} (crypto : Aead A) (s : Connection A)
    (packet data : Slice U8) (layout : ShortPacket) (stream : SentStream)
    (now : fictionet_core.Time)
    (refused : s.stream_fits_flight crypto layout stream packet.len = ok false) :
    s.transmit_stream crypto packet layout stream data now = ok (.Err .Tracking, s, packet) := by
  simp [Connection.transmit_stream, refused]

#print axioms remember_loss_time_spec
#print axioms last_eliciting_sent_spec
#print axioms recovery_deadline_spec
#print axioms rearm_loss_spec
#print axioms protected_flight_refuses

namespace Witness

private theorem scalarAdd {ty : UScalarTy} (a b c : UScalar ty)
    (value : c.val = a.val + b.val) : a + b = ok c := by
  obtain ⟨n, run, h⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by rw [← value]; scalar_tac))
  exact (UScalar.eq_of_val_eq (h.trans value.symm)) ▸ run

private theorem scalarSub {ty : UScalarTy} (a b c : UScalar ty)
    (ordered : b.val ≤ a.val) (value : c.val = a.val - b.val) : a - b = ok c := by
  obtain ⟨n, run, h, _⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) ordered)
  exact (UScalar.eq_of_val_eq (h.trans value.symm)) ▸ run

private theorem scalarMod {ty : UScalarTy} (a b c : UScalar ty)
    (nonzero : b.val ≠ 0) (value : c.val = a.val % b.val) : a % b = ok c := by
  obtain ⟨n, run, h⟩ := ok_of_spec (UScalar.rem_spec a (y := b) nonzero)
  exact (UScalar.eq_of_val_eq (h.trans value.symm)) ▸ run

private theorem castToU64Zero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

private theorem castToU64One : UScalar.cast .U64 (1#usize : Usize) = 1#u64 := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

private theorem castToUsizeZero : UScalar.cast .Usize (0#u64 : U64) = 0#usize := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

private theorem castToUsizeOne : UScalar.cast .Usize (1#u64 : U64) = 1#usize := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

private theorem numberZero : (0#u64 : U64) + 0#u64 = ok 0#u64 :=
  scalarAdd _ _ _ rfl

private theorem numberOne : (0#u64 : U64) + 1#u64 = ok 1#u64 :=
  scalarAdd _ _ _ rfl

private theorem nextSlot : (0#usize : Usize) + 1#usize = ok 1#usize :=
  scalarAdd _ _ _ (by simp)

private theorem firstSlot : (0#usize : Usize) + 0#usize = ok 0#usize :=
  scalarAdd _ _ _ (by simp)

private theorem firstSlot_mod : (0#usize : Usize) % 128#usize = ok 0#usize :=
  scalarMod _ _ _ (by simp) (by simp)

private theorem secondSlot_mod : (1#usize : Usize) % 128#usize = ok 1#usize :=
  scalarMod _ _ _ (by simp) (by simp)

private theorem packetThreshold : (0#u64 : U64) + 3#u64 = ok 3#u64 :=
  scalarAdd _ _ _ rfl

private theorem visitAgain : (1#u64 : U64) + 1#u64 = ok 2#u64 :=
  scalarAdd _ _ _ rfl

private theorem releaseBytes : (93#u64 : U64) - 31#u64 = ok 62#u64 :=
  scalarSub _ _ _ (by decide) rfl

private theorem numberZero_sub : (0#u64 : U64) - 0#u64 = ok 0#u64 :=
  scalarSub _ _ _ (by decide) rfl

private theorem numberOne_sub : (1#u64 : U64) - 0#u64 = ok 1#u64 :=
  scalarSub _ _ _ (by decide) rfl

attribute [local simp] castToU64Zero castToU64One castToUsizeZero castToUsizeOne numberZero
  numberOne nextSlot firstSlot firstSlot_mod secondSlot_mod packetThreshold visitAgain
  releaseBytes numberZero_sub numberOne_sub

@[local simp] private theorem readRepeated {A : Type} (v : A) (i : Usize) (inside : i.val < 128) :
    (Array.repeat 128#usize v).index_usize i = ok v := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, Array.repeat_val,
    List.getElem?_replicate, show (128#usize : Usize).val = 128 from by simp, inside, ↓reduceIte]

@[local simp] private theorem updateSlot {A : Type} (a : Array A 128#usize) (i : Usize)
    (v : A) (inside : i.val < 128) :
    a.update i v = ok (a.set i v) := by
  have length : i.val < a.val.length := by simpa using inside
  simp [Array.update, List.getElem?_eq_getElem length]
  rfl

def noTimers : fictionet_core.timers.TimerTable 3#usize 3#usize :=
  ⟨Array.repeat 3#usize 0#usize, Array.repeat 3#usize 3#usize,
    Array.repeat 3#usize 0#u64, 0#usize⟩

def beforeAck (s : PacketSpace) : PacketSpace :=
  { s with
    next := 3#u64
    base := 0#u64
    head := 0#usize
    len := 3#usize
    largest_acked := 0#u64
    acked_any := false
    loss_time_ms := none
    sent_time := ((Array.repeat 128#usize 10#u64).set 1#usize 20#u64).set 2#usize 30#u64
    sent_bytes := Array.repeat 128#usize 31#u64
    in_flight := 93#u64
    sent_outstanding := (Array.repeat 128#usize true)
    sent_eliciting := (Array.repeat 128#usize true)
    sent_fin := (Array.repeat 128#usize false)
    fin_packets := 0#usize
    sent_acknowledged := Array.repeat 128#usize false }

private def afterAck (s : PacketSpace) (number : U64) (row : Usize) : PacketSpace :=
  let before := beforeAck s
  { before with
    largest_acked := number
    acked_any := true
    in_flight := 62#u64
    sent_outstanding := before.sent_outstanding.set row false
    sent_acknowledged := before.sent_acknowledged.set row true }

def stats : Summary := ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩

def ackStats (number : U64) : Summary :=
  { stats with acked := 1#u64, newly_eliciting := true, newly := number, visited := 1#u64 }

def configured {A : Type} (s : Connection A) (space : PacketSpace) : Connection A :=
  { s with
    application := space
    phase := .Confirmed
    timers := noTimers
    recovery := ⟨⟨false, 0#u64, 0#u64, 333#u64, 167#u64, 0#u8⟩, s.recovery.timer_set⟩
    local_max_ack_delay := 25#u64
    peer_max_ack_delay := 25#u64 }

private theorem ackZero (s : PacketSpace) :
    (do
      let (space, stats) ← (beforeAck s).acknowledge 0#u64 stats
      let space ← space.note_largest_acked 0#u64
      ok (space, stats)) = ok (afterAck s 0#u64 0#usize, ackStats 0#u64) := by
  simp (config := { decide := true }) [PacketSpace.acknowledge, PacketSpace.slot, SENT_SLOTS,
    Array.index_mut_usize, PacketSpace.release, PacketSpace.note_largest_acked,
    beforeAck, afterAck, stats, ackStats, lift, bind_ok]

private theorem ackOne (s : PacketSpace) :
    (do
      let (space, stats) ← (beforeAck s).acknowledge 1#u64 stats
      let space ← space.note_largest_acked 1#u64
      ok (space, stats)) = ok (afterAck s 1#u64 1#usize, ackStats 1#u64) := by
  simp (config := { decide := true }) [PacketSpace.acknowledge, PacketSpace.slot, SENT_SLOTS,
    Array.index_mut_usize, PacketSpace.release, PacketSpace.note_largest_acked,
    beforeAck, afterAck, stats, ackStats, lift, bind_ok]

private theorem noEarlierLoss (s : PacketSpace) (streams : Streams) :
    (afterAck s 0#u64 0#usize).detect_lost streams 100#u64 374#u64 (ackStats 0#u64) =
      ok (afterAck s 0#u64 0#usize, streams, ackStats 0#u64) := by
  unfold PacketSpace.detect_lost
  simp only [show (afterAck s 0#u64 0#usize).acked_any = true from rfl, ↓reduceIte]
  rw [PacketSpace.detect_lost_loop.eq_1]
  simp (config := { decide := true }) [afterAck, beforeAck, lift, bind_ok]

private theorem earlierLoss (s : PacketSpace) (streams : Streams) :
    (afterAck s 1#u64 1#usize).detect_lost streams 100#u64 374#u64 (ackStats 1#u64) =
      ok ({ afterAck s 1#u64 1#usize with loss_time_ms := some 384#u64 },
        streams, { ackStats 1#u64 with visited := 2#u64 }) := by
  unfold PacketSpace.detect_lost
  rw [ite_eq_left (show (afterAck s 1#u64 1#usize).acked_any = true from rfl)]
  have advance : PacketSpace.detect_lost_loop
      { afterAck s 1#u64 1#usize with loss_time_ms := none }
      streams 100#u64 374#u64 (ackStats 1#u64) 0#usize =
        PacketSpace.detect_lost_loop
          { afterAck s 1#u64 1#usize with loss_time_ms := some 384#u64 }
          streams 100#u64 374#u64 { ackStats 1#u64 with visited := 2#u64 } 1#usize := by
    rw [PacketSpace.detect_lost_loop.eq_1]
    have candidate := remember_loss_time_spec
      { afterAck s 1#u64 1#usize with loss_time_ms := none } 0#usize 374#u64 (by decide)
    obtain ⟨cache, updated, onlyCache, time⟩ := ok_of_spec candidate
    have timeValue : cache.loss_time_ms = some 384#u64 := by
      have picked : lossCandidate
          { afterAck s 1#u64 1#usize with loss_time_ms := none } 0 374#u64 =
            some (384 : Nat) := by
        simp [lossCandidate, afterAck, beforeAck, Array.repeat, List.getD,
          show (384 : Nat) ≤ U64.max from by scalar_tac]
      change cache.loss_time_ms.map (·.val) = lossCandidate
        { afterAck s 1#u64 1#usize with loss_time_ms := none } 0 374#u64 at time
      rw [picked] at time
      cases hc : cache.loss_time_ms with
      | none => simp [hc] at time
      | some next =>
        have value : next.val = (384#u64 : U64).val := by simpa [hc] using time
        rw [UScalar.eq_of_val_eq value]
    rw [timeValue] at onlyCache
    subst cache
    simp (config := { decide := true }) only [SENT_SLOTS, lift, bind_ok]
    have due : (afterAck s 1#u64 1#usize).lost_by 0#usize 0#u64 100#u64 374#u64 = ok false := by
      simp (config := { decide := true }) [PacketSpace.lost_by, afterAck]
    have liveSlot : ((Array.repeat 128#usize true).set 1#usize false).index_usize 0#usize =
        ok true := by
      simp [Array.index_usize, Array.repeat]
    simp only [afterAck, beforeAck] at due updated
    simp (config := { decide := true }) [liveSlot, due, updated, bind_ok, afterAck, beforeAck, ackStats, stats]
  rw [advance, PacketSpace.detect_lost_loop.eq_1]
  simp (config := { decide := true }) [afterAck, beforeAck, bind_ok, lift]

def ackThenDetect (s : PacketSpace) (streams : Streams) (number : U64) :
    Result (PacketSpace × Streams × Summary) := do
  let (space, stats) ← do
    let (space, stats) ← (beforeAck s).acknowledge number stats
    let space ← space.note_largest_acked number
    ok (space, stats)
  space.detect_lost streams 100#u64 374#u64 stats

private theorem selects {A : Type} (crypto : Aead A) (s : Connection A) (time : U64)
    (ring : Ring s.application) (chosen : expectedDeadline s = some time.val) :
    s.recovery_deadline crypto = ok (some time) := by
  obtain ⟨out, run, deadline⟩ := ok_of_spec (recovery_deadline_spec crypto s ring)
  rw [chosen] at deadline
  cases out with
  | none => simp at deadline
  | some d =>
    have same : d.val = time.val := by simpa using deadline
    exact (UScalar.eq_of_val_eq same) ▸ run

private theorem emptyHeap : TimersProofs.HeapInv noTimers := by
  obtain ⟨timers, built, empty, free⟩ := TimersProofs.new_spec 3#usize 3#usize
  have builtEmpty : fictionet_core.timers.TimerTable.new 3#usize 3#usize =
      ok noTimers := rfl
  have same := Result.ok_injective (built.symm.trans builtEmpty)
  subst timers
  exact (TimersProofs.inv_of_empty empty free).1.1

private theorem armsAt {A : Type} (crypto : Aead A) (s : Connection A) (space : PacketSpace)
    (time : U64) (ring : Ring space)
    (selected : (configured s space).recovery_deadline crypto = ok (some time)) :
    ∃ after, (configured s space).rearm_loss crypto = ok after ∧
      after.timers.deadline LOSS_TIMER = ok (some time) := by
  let c := configured s space
  have selectedSpec := recovery_deadline_spec crypto c ring
  rw [selected, WP.spec_ok] at selectedSpec
  obtain ⟨after, ran, _, _, timers⟩ := ok_of_spec (rearm_loss_spec crypto c ring emptyHeap)
  obtain ⟨seen, observe, view⟩ := TimersProofs.deadline_spec after.timers LOSS_TIMER
  change seen.map (·.val) = TimersProofs.specDeadline after.timers LOSS_TIMER.val at view
  rw [timers] at view
  simp only [LOSS_TIMER, show (0#usize : Usize).val = 0 from rfl, ↓reduceIte, ← selectedSpec,
    Option.map_some] at view
  cases seen with
  | none => simp at view
  | some d =>
    have same : d.val = time.val := by simpa using view
    exact ⟨after, ran, (UScalar.eq_of_val_eq same) ▸ observe⟩

/-- Separate marking and loss detection with three retained sends at
10, 20 and 30 ms and an explicit 374 ms loss threshold. With the initial
RTT estimates, timer selection after marking packet zero chooses the
1056 ms PTO. Marking packet one instead leaves packet zero eligible for
loss at 384 ms, which takes priority. -/
theorem partial_ack_deadlines_run {A : Type} (crypto : Aead A) (s : Connection A) :
    ∃ ptoState lossState before afterPto afterLoss,
      ackThenDetect s.application s.streams 0#u64 = ok (ptoState, s.streams, ackStats 0#u64) ∧
      ackThenDetect s.application s.streams 1#u64 =
        ok (lossState, s.streams, { ackStats 1#u64 with visited := 2#u64 }) ∧
      (configured s (beforeAck s.application)).rearm_loss crypto = ok before ∧
      before.timers.deadline LOSS_TIMER = ok (some 1056#u64) ∧
      (configured s ptoState).rearm_loss crypto = ok afterPto ∧
      afterPto.timers.deadline LOSS_TIMER = ok (some 1056#u64) ∧
      (configured s lossState).rearm_loss crypto = ok afterLoss ∧
      afterLoss.timers.deadline LOSS_TIMER = ok (some 384#u64) := by
  let ptoState := afterAck s.application 0#u64 0#usize
  let lossState := { afterAck s.application 1#u64 1#usize with loss_time_ms := some 384#u64 }
  have beforeRing : Ring (beforeAck s.application) := by
    change 3 ≤ 128 ∧ 0 < 128 ∧ 0 + 3 = 3 ∧ 3 < 2^62
    decide
  have ptoRing : Ring ptoState := beforeRing
  have lossRing : Ring lossState := beforeRing
  have beforePto : (configured s (beforeAck s.application)).recovery_deadline crypto =
      ok (some 1056#u64) := by
    apply selects _ _ _ beforeRing
    simp [expectedDeadline, configured, beforeAck, noTimers, lastSent, TimersProofs.specDeadline,
      TimersProofs.slotOf, QuicRttProofs.state, Array.repeat, List.getD]
    rw [U64.max_eq]
    decide
  have retainedPto : (configured s ptoState).recovery_deadline crypto = ok (some 1056#u64) := by
    apply selects _ _ _ ptoRing
    simp [expectedDeadline, configured, ptoState, afterAck, beforeAck, noTimers, lastSent,
      TimersProofs.specDeadline, TimersProofs.slotOf, QuicRttProofs.state, Array.repeat, List.getD]
    rw [U64.max_eq]
    decide
  have beforeLoss : (configured s lossState).recovery_deadline crypto = ok (some 384#u64) := by rfl
  obtain ⟨before, armBefore, timeBefore⟩ := armsAt crypto s _ _ beforeRing beforePto
  obtain ⟨afterPto, armPto, timePto⟩ := armsAt crypto s _ _ ptoRing retainedPto
  obtain ⟨afterLoss, armLoss, timeLoss⟩ := armsAt crypto s _ _ lossRing beforeLoss
  refine ⟨ptoState, lossState, before, afterPto, afterLoss, ?_, ?_, armBefore, timeBefore,
    armPto, timePto, armLoss, timeLoss⟩
  · unfold ackThenDetect
    rw [ackZero, bind_ok]
    exact noEarlierLoss s.application s.streams
  · unfold ackThenDetect
    rw [ackOne, bind_ok]
    exact earlierLoss s.application s.streams

#print axioms partial_ack_deadlines_run

/-- At one byte below the flight ceiling, a two-byte packet is refused
with the complete snapshot intact. The next one-byte packet fills it. -/
theorem record_flight_boundary_run (s : PacketSpace) :
    let charged := { beforeAck s with in_flight := 18446744073709551614#u64 }
    ∃ next, charged.record_sent 40#u64 2#u64 NO_STREAM 0#u64 = ok (none, charged) ∧
      charged.record_sent 41#u64 1#u64 NO_STREAM 0#u64 = ok (some 3#u64, next) ∧
      next.in_flight.val = U64.max ∧ next.len.val = 4 := by
  let charged := { beforeAck s with in_flight := 18446744073709551614#u64 }
  have ring : Ring charged := by
    change 3 ≤ 128 ∧ 0 < 128 ∧ 0 + 3 = 3 ∧ 3 < 2^62
    decide
  have noRoom : ¬ QuicShapeProofs.RecordRoom charged 2#u64 := by
    change ¬ (3 < 128 ∧ 3 + 1 < 2^62 ∧ 18446744073709551614 + 2 ≤ U64.max)
    rw [U64.max_eq]
    decide
  obtain ⟨⟨rejected, preserved⟩, tried, why⟩ := ok_of_spec
    (QuicShapeProofs.record_sent_exact charged ring 40#u64 2#u64 NO_STREAM 0#u64)
  have refused : charged.record_sent 40#u64 2#u64 NO_STREAM 0#u64 = ok (none, charged) := by
    cases rejected with
    | none => exact why.1 ▸ tried
    | some n => exact False.elim (noRoom why.1)
  have fits : charged.in_flight.val + (1#u64 : U64).val = U64.max := by
    change 18446744073709551614 + 1 = U64.max
    rw [U64.max_eq]
  have slot : charged.len.val < 128 := by
    change 3 < 128
    decide
  have fresh : charged.next.val + 1 < 2^62 := by
    change 3 + 1 < 2^62
    decide
  obtain ⟨⟨number, next⟩, ran, recorded, _, len, _, _, _, flight⟩ := ok_of_spec
    (QuicShapeProofs.record_sent_spec charged ring slot fresh
      41#u64 1#u64 NO_STREAM 0#u64 (Nat.le_of_eq fits))
  change number = some 3#u64 at recorded
  exact ⟨next, refused, recorded ▸ ran, flight.trans fits, len⟩

#print axioms record_flight_boundary_run

end Witness

end QuicPacketTimers
