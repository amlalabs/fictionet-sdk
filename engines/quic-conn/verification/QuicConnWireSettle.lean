import QuicConnWire
import QuicConnRetry

/-!
# `packet_settles_by` with the path counted at the wire (RFC 9000 section 12.2, RFC 9002 section 6)

`packet_settles_by` (QuicConnSettle) collects the ack-eliciting packets the
builder places in a datagram (`ElicitingAt`) and charges the path for them
(`AcksOneOf`). Here the path premise is `WireAcksOneOf`: an acknowledgment
arrives for packets that a flush put on the wire.

The bridge is the engine's, proved under `Urgent`: a datagram is never held
across a clock advance (`urgent_empty`, from `flush_enabled`), so a packet
built at step `i` leaves before the clock next moves (`built_leaves`): a flush
puts it on the wire at the same clock value, or `Step.dropDatagram` drops the
batch, or an accepted Retry clears it (only Initial packets are in a client's
datagram then, and the Retry forgets every Initial row), or the connection
ends.

* `packet_settles_by_wire`: the bound of `packet_settles_by`, with
  `WireAcksOneOf`. The outcomes are those of `packet_settles_by` and one more:
  a step in the window dropped a built datagram.
* `lossy_settles_by_wire`, `lossy_no_drop`: applied to Initial 0 of
  `lossyRun` with `lossy_wire_acks`; the run drops no batch, and the
  resolution is the loss at step 12.
-/

namespace QuicConnSpec

open QuicSpec

/-! ## A built packet leaves before the clock moves -/

/-- A send queues its packet, with its number and whether it elicits an
acknowledgment. -/
theorem send_queued {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect}
    (h : Step s (.send space number bytes header frames) out t)
    (tx : Effect.transmit space number bytes header frames ∈ out) :
    (∃ q ∈ t.datagram, q.space = space ∧ q.number = number ∧ q.eliciting = frames.any Eliciting) ∧
      number < t.next space := by
  cases h with
  | send =>
      refine ⟨?_, ?_⟩
      · simp only [recordSend]
        split <;> exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl⟩
      · simp only [recordSend]
        split <;> simp [setAt, QuicConnSpec.discard]
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 section 12.2: a flush emits the datagram. -/
theorem flush_emits {s t : Machine} {bytes : Nat} {out : List Effect}
    (h : Step s (.flush bytes) out t) : ∃ address, Effect.datagram bytes address ∈ out := by
  cases h
  exact ⟨_, List.mem_singleton_self _⟩

/-- A transition that keeps the datagram keeps each queued packet. -/
theorem kept_mem {s t : Machine} (k : DatagramKept s t) {q : Outgoing} (mem : q ∈ s.datagram) :
    q ∈ t.datagram := k.datagram ▸ mem

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A queued packet stays queued, or the step flushes or drops the datagram,
or is an accepted Retry, or ends the connection. -/
theorem step_queued {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) {q : Outgoing} (mem : q ∈ s.datagram) :
    q ∈ t.datagram ∨ (∃ bytes, ev = .flush bytes) ∨ ev = .dropDatagram ∨
      (∃ peer token, ev = .retry peer token ∧ out ≠ []) ∨ ¬ Live t.phase := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    exact .inl (kept_mem (((apply_generation_datagram s _).trans (frames_datagram_kept frames)).trans
      (receive_datagram _ _ _ _ _ _)) mem)
  case send =>
    obtain ⟨-, ⟨q', dg, -⟩, -⟩ := record_send_parts s _ _ _ _ _
    exact .inl (by rw [dg]; exact List.mem_append_left _ mem)
  case acked => exact .inl (by rw [(acknowledge_datagram _ _ _).datagram]; exact mem)
  case lost => exact .inl (by rw [(lose_datagram _ _).datagram]; exact mem)
  case flush => exact .inr (.inl ⟨_, rfl⟩)
  case dropDatagram => exact .inr (.inr (.inl rfl))
  case retry => exact .inr (.inr (.inr (.inl ⟨_, _, rfl, by simp⟩)))
  all_goals
    first
      | exact .inl mem
      | exact .inr (.inr (.inr (.inr (by simp [silence, Live]))))
      | exact .inl (by rw [(discard_kept _ _).datagram]; exact mem)
      | (left; simpa [closing, draining, QuicConnSpec.discard] using mem)

/-- A step that does not advance the clock keeps it. -/
theorem still_now {tr : Trace} {x : Nat} (lt : x < tr.steps) (na : ¬ Advances tr x) :
    (tr.state (x + 1)).now = (tr.state x).now := by
  rcases step_now (tr.step lt) with same | ⟨c, ev, tn⟩
  · exact same
  · rw [tn]
    exact Nat.max_eq_left (Nat.le_of_not_lt fun l => na ⟨lt, c, ev, l⟩)

theorem still_span {tr : Trace} {i j : Nat} (ij : i ≤ j) (j_le : j ≤ tr.steps)
    (none_ : ∀ x, i ≤ x → x < j → ¬ Advances tr x) : (tr.state j).now = (tr.state i).now := by
  induction ij with
  | refl => rfl
  | @step j ij ih =>
      rw [still_now (show j < tr.steps by omega) (none_ j ij (Nat.lt_succ_self j))]
      exact ih (by omega) (fun x a b => none_ x a (by omega))

/-- The first step after `i` that advances the clock, when the clock moves. -/
theorem first_advance {tr : Trace} {i m : Nat} (im : i ≤ m) (m_le : m ≤ tr.steps)
    (moved : (tr.state i).now < (tr.state m).now) :
    ∃ k, i ≤ k ∧ k < m ∧ Advances tr k ∧ ∀ x, i ≤ x → x < k → ¬ Advances tr x := by
  classical
  have ex : ∃ k, i ≤ k ∧ k < m ∧ Advances tr k := by
    refine Classical.byContradiction fun no => ?_
    have := still_span im m_le (fun x a b adv => no ⟨x, a, b, adv⟩)
    omega
  obtain ⟨k, ⟨ik, km, adv⟩, least⟩ := exists_least (fun k => i ≤ k ∧ k < m ∧ Advances tr k) ex
  exact ⟨k, ik, km, adv, fun x ix xk advx => least x xk ⟨ix, by omega, advx⟩⟩

/-- RFC 9000 section 12.2: under `Urgent` no datagram is held across a clock
advance (`flush_enabled`: a built datagram can always be flushed or dropped). -/
theorem urgent_empty {tr : Trace} (urgent : Urgent tr) {k : Nat} (adv : Advances tr k) :
    (tr.state k).datagram = [] := by
  refine Classical.byContradiction fun ne => ?_
  exact urgent k adv .flush trivial ne (flush_enabled (tr.reachable (Nat.le_of_lt adv.1)) ne)

/-- How a queued packet of `space`, numbered `n`, leaves the engine at step `j`. -/
def LeavesAt (tr : Trace) (space : Space) (j n : Nat) : Prop :=
  WireElicitingAt tr space j n ∨ DroppedEliciting tr space j n ∨
    (∃ peer token, tr.event j = .retry peer token ∧ tr.output j ≠ [] ∧
      ∃ q ∈ (tr.state j).datagram, q.space = space) ∨
    ¬ Live (tr.state (j + 1)).phase

/-- Under `Urgent`, an ack-eliciting packet built at step `i` leaves before
the clock next moves, at the clock value it was built at. -/
theorem built_leaves (tr : Trace) (urgent : Urgent tr) {space : Space} {i n m : Nat}
    (el : ElicitingAt tr space i n) (m_le : m ≤ tr.steps)
    (moved : (tr.state i).now < (tr.state m).now) :
    ∃ j, i < j ∧ j < m ∧ (tr.state j).now = (tr.state i).now ∧ LeavesAt tr space j n := by
  classical
  obtain ⟨ilt, bytes, header, frames, ev, tx, eli⟩ := el
  have im : i ≤ m := by
    refine Classical.byContradiction fun c => ?_
    have := trace_now_mono tr (show m ≤ i by omega) (Nat.le_of_lt ilt)
    omega
  obtain ⟨k, ik, km, adv, calm⟩ := first_advance im m_le moved
  have hi := tr.step ilt
  rw [ev] at hi
  obtain ⟨⟨q, mem, qs, qn, qe⟩, -⟩ := send_queued hi tx
  rw [eli] at qe
  have ik' : i < k := by
    rcases Nat.lt_or_ge i k with lt | ge
    · exact lt
    · obtain ⟨-, c, evk, -⟩ := adv
      rw [show k = i by omega, ev] at evk
      cases evk
  have claim : ∀ x, i + 1 ≤ x → x ≤ k →
      q ∈ (tr.state x).datagram ∨ ∃ j, i < j ∧ j < x ∧ LeavesAt tr space j n := by
    intro x ix
    induction x, ix using Nat.le_induction with
    | base => intro _; exact .inl mem
    | succ x ix ih =>
        intro xk
        rcases ih (by omega) with held | ⟨j, ij, jx, leaves⟩
        · have hx := tr.step (show x < tr.steps by omega)
          rcases step_queued hx held with kept | ⟨b, fl⟩ | dr | ⟨peer, token, re, acc⟩ | dead
          · exact .inl kept
          · obtain ⟨address, emitted⟩ := flush_emits (fl ▸ hx)
            exact .inr ⟨x, by omega, by omega, .inl ⟨by omega, b, address, q, fl, emitted, held,
              qs, qn, qe⟩⟩
          · exact .inr ⟨x, by omega, by omega, .inr (.inl ⟨by omega, dr, q, held, qs, qn, qe⟩)⟩
          · exact .inr ⟨x, by omega, by omega, .inr (.inr (.inl ⟨peer, token, re, acc, q, held, qs⟩))⟩
          · exact .inr ⟨x, by omega, by omega, .inr (.inr (.inr dead))⟩
        · exact .inr ⟨j, ij, by omega, leaves⟩
  rcases claim k (by omega) (Nat.le_refl _) with held | ⟨j, ij, jk, leaves⟩
  · rw [urgent_empty urgent adv] at held
    cases held
  · refine ⟨j, ij, by omega, ?_, leaves⟩
    exact still_span (Nat.le_of_lt ij) (by omega) (fun x a b => calm x a (by omega))

#print axioms built_leaves

/-! ## The settlement bound at the wire -/

/-- RFC 9002 sections 6.1, 6.2.1 and 6.2.4, with the path counted at the wire:
the bound of `packet_settles_by` with `WireAcksOneOf` in place of
`AcksOneOf`. Besides `packet_settles_by`'s outcomes, the engine may have
refused an arriving ACK (`RefusedAt`, Decision 12), or a step may have dropped
a built datagram that held one of the later ack-eliciting packets
(`DroppedEliciting`; `Step.dropDatagram`, which RFC 9002 section 6 then treats
as a loss on the path). -/
theorem packet_settles_by_wire (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start k delay base c number : Nat} {space : Space} {record : Sent}
    (path : WireAcksOneOf tr space start k delay) (periods : PeriodsWithin tr space start base)
    (outstanding : Liveness.Outstanding (tr.state start) space number record)
    (kept : (tr.state start).discarded space = false)
    (eligible : space = .application → (tr.state start).phase = .confirmed)
    (backoff : (tr.state start).ptoCount = c) :
    ∀ m, start ≤ m → m ≤ tr.steps →
      (∀ j, start ≤ j → j ≤ m → ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n)) →
      record.time + (SettleSpan ((tr.state start).now - record.time) base c k).1 + delay + base <
        (tr.state m).now →
      (∃ j, start ≤ j ∧ j < m ∧ PacketResolved tr j space number) ∨
      (∃ j sp, start ≤ j ∧ j < m ∧ (Stuck tr j (.pto sp) ∨ Stuck tr j (.probe sp))) ∨
      (∃ j, start ≤ j ∧ j < m ∧ AmplificationBlocked (tr.state j)) ∨
      (∃ a n, start ≤ a ∧ a < m ∧ RefusedAt tr space a n) ∨
      (∃ i j n, start ≤ i ∧ i < j ∧ j < m ∧ ElicitingAt tr space i n ∧
        (tr.state start).next space ≤ n ∧ DroppedEliciting tr space j n) := by
  classical
  intro m sm m_le others late
  obtain ⟨row, ua, ul, el⟩ := outstanding
  have rs := tr.reachable (show start ≤ tr.steps by omega)
  have timeRec : record.time ≤ (tr.state start).now := (timer_past rs).2 space number record row
  generalize ageDef : (tr.state start).now - record.time = age at late
  have startNow : (tr.state start).now = record.time + age := by omega
  have ageK := age_le_span age base c k
  have below : number < (tr.state start).next space := by
    apply Nat.lt_of_not_le
    intro le
    have := (reachable_flight rs).below space number le
    rw [this] at row
    cases row
  have startM : start < m := by
    rcases Nat.lt_or_ge start m with lt | ge
    · exact lt
    · have : m = start := by omega
      subst this
      omega
  by_cases live : Live (tr.state start).phase
  case neg =>
    exact .inl ⟨start, Nat.le_refl _, startM,
      .inr (.inr (.inr (step_not_live (tr.step (by omega)) live)))⟩
  have claim : ∀ j, start ≤ j → j ≤ m →
      SettleEscape tr space number record start j k (record.time + (SettleSpan age base c k).1) ∨
      ∃ sends : List (Nat × Nat), sends.length < k ∧
        Tracking tr space number record start age base c sends j := by
    intro j sj
    induction sj with
    | refl =>
        intro _
        by_cases kz : k = 0
        · exact .inl (.inr (.inr ⟨[], by simp [kz], List.Pairwise.nil, by simp⟩))
        by_cases above : ∃ l, number < l ∧ (tr.state start).peerAcked space l = true
        · obtain ⟨l, lt, acked⟩ := above
          exact .inl (.inr (.inl ⟨start, l, Nat.le_refl _, Nat.le_refl _, by omega, row, live, lt,
            acked⟩))
        obtain ⟨L, hL, timeL, nowL⟩ := timer_armed rs row ua ul el
        refine .inr ⟨[], by simp; omega, row, live, kept, eligible, fun l lt => ?_, ⟨L, hL, ?_⟩, ?_, ?_,
          List.Pairwise.nil, by simp⟩
        · cases e : (tr.state start).peerAcked space l with
          | false => rfl
          | true => exact absurd ⟨l, lt, e⟩ above
        · show L ≤ record.time + age
          omega
        · have := Nat.le_max_left (age + base)
            ((SettleSpan age base c 0).1 + base * (2 * (SettleSpan age base c 0).2))
          show (tr.state start).now ≤ record.time + SettleReach age base c 0
          unfold SettleReach
          omega
        · refine .inl (.inl (show 2 ^ (tr.state start).ptoCount ≤ 2 ^ c from ?_))
          rw [backoff]
    | @step j sj ih =>
        have sj : start ≤ j := sj
        intro jm
        rcases ih (by omega) with e | ⟨sends, len, T⟩
        · exact .inl e.next
        · exact tracking_step tr urgent punctual periods sj (by omega)
            (others j sj (by omega)) (others (j + 1) (by omega) jm) ua ul el below startNow len T
  rcases claim m sm (Nat.le_refl _) with
      (⟨i, si, im, bad⟩ | ⟨i, later, si, im, nowI, rowI, liveI, lt, acked⟩ |
        ⟨sends, count, ordered, all⟩) | ⟨sends, len, T⟩
  · rcases bad with res | ⟨sp, st⟩ | blk
    · exact .inl ⟨i, si, im, res⟩
    · exact .inr (.inl ⟨i, sp, si, im, st⟩)
    · exact .inr (.inr (.inl ⟨i, si, im, blk⟩))
  · obtain ⟨j, ij, jm, res⟩ := settle_from tr urgent punctual periods si im m_le rowI liveI ua ul
      (Liveness.eliciting_in_flight el) lt acked (by omega) (by omega)
    exact .inl ⟨j, by omega, jm, res⟩
  · -- The `k` built packets: each reached the wire, or one left otherwise.
    have pastP : ∀ p ∈ sends, (tr.state p.1).now + delay + base < (tr.state m).now :=
      fun p hp => by have := (all p hp).2.2; omega
    by_cases wired : ∀ p ∈ sends, ∃ j, p.1 < j ∧ j < m ∧ (tr.state j).now = (tr.state p.1).now ∧
        WireElicitingAt tr space j p.2
    · let g : Nat × Nat → Nat := fun p =>
        if h : ∃ j, p.1 < j ∧ j < m ∧ (tr.state j).now = (tr.state p.1).now ∧
          WireElicitingAt tr space j p.2 then Classical.choose h else 0
      have gSpec : ∀ p ∈ sends, p.1 < g p ∧ g p < m ∧ (tr.state (g p)).now = (tr.state p.1).now ∧
          WireElicitingAt tr space (g p) p.2 := by
        intro p hp
        have h := wired p hp
        simp only [g]
        split
        · exact Classical.choose_spec ‹_›
        · contradiction
      -- Built later means numbered higher.
      have numbered : ∀ p ∈ sends, (tr.state start).next space ≤ p.2 ∧
          p.2 < (tr.state (p.1 + 1)).next space := by
        intro p hp
        obtain ⟨sp1, el1, -⟩ := all p hp
        obtain ⟨plt, bytes, header, frames, ev, tx, -⟩ := el1
        have st := tr.step plt
        rw [ev] at st
        exact ⟨Nat.le_trans (trace_next_mono tr space sp1 (Nat.le_of_lt plt)) (sent_at_next st tx),
          (send_queued st tx).2⟩
      have ordered' : sends.Pairwise (fun a b => a.2 < b.2) := by
        refine ordered.imp_of_mem fun {a b} ha hb ab => ?_
        obtain ⟨-, el2, -⟩ := all b hb
        obtain ⟨blt, bytes, header, frames, ev, tx, -⟩ := el2
        have st := tr.step blt
        rw [ev] at st
        have := sent_at_next st tx
        have := trace_next_mono tr space (show a.1 + 1 ≤ b.1 by omega) (Nat.le_of_lt blt)
        have := (numbered a ha).2
        omega
      rcases packet_settles_wire tr urgent punctual path periods (by omega)
        ⟨row, ua, ul, el⟩ (sends.map fun p => (g p, p.2)) (by simp [count])
        (List.pairwise_map.mpr ordered')
        (fun w hw => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
          have := (all p hp).1
          have := gSpec p hp
          exact ⟨by omega, this.2.2.2, (numbered p hp).1⟩)
        m m_le
        (fun w hw => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
          have := pastP p hp
          rw [(gSpec p hp).2.2.1]
          exact this) with ⟨j, sj, jm, res⟩ | ⟨a, n, sa, am, refused⟩
      · exact .inl ⟨j, sj, jm, res⟩
      · exact .inr (.inr (.inr (.inl ⟨a, n, sa, am, refused⟩)))
    · obtain ⟨p, hp, notWired⟩ : ∃ p ∈ sends, ¬ ∃ j, p.1 < j ∧ j < m ∧
          (tr.state j).now = (tr.state p.1).now ∧ WireElicitingAt tr space j p.2 := by
        refine Classical.byContradiction fun none_ => wired fun p hp => ?_
        exact Classical.byContradiction fun nw => none_ ⟨p, hp, nw⟩
      have sp1 := (all p hp).1
      obtain ⟨j, pj, jm, nowJ, leaves⟩ :=
        built_leaves tr urgent (all p hp).2.1 m_le (by have := pastP p hp; omega)
      rcases leaves with wire | dr | ⟨peer, token, re, acc, q, held, qs⟩ | dead
      · exact absurd ⟨j, pj, jm, nowJ, wire⟩ notWired
      · have next : (tr.state start).next space ≤ p.2 := by
          obtain ⟨plt, bytes, header, frames, ev, tx, -⟩ := (all p hp).2.1
          have st := tr.step plt
          rw [ev] at st
          exact Nat.le_trans (trace_next_mono tr space sp1 (Nat.le_of_lt plt)) (sent_at_next st tx)
        exact .inr (.inr (.inr (.inr ⟨p.1, j, p.2, sp1, pj, jm, (all p hp).2.1, next, dr⟩)))
      · -- An accepted Retry: the datagram held only Initial packets, and every
        -- Initial row is forgotten, the outstanding one included.
        have hj := tr.step (show j < tr.steps by omega)
        rw [re] at hj
        have initialSpace := retry_datagram_initial (tr.reachable (by omega)) hj acc q held
        rw [qs] at initialSpace
        subst initialSpace
        exact .inl ⟨j, by omega, jm, .inr (.inr (.inl ((retry_cancels_old_probe hj acc).2.2.2.2.2.2.2.2.2.1 number)))⟩
      · exact .inl ⟨j, by omega, jm, .inr (.inr (.inr dead))⟩
  · have := T.now
    have := reach_le_span age base c len
    omega

#print axioms packet_settles_by_wire

namespace LossyWitness

open TrackedWitness

/-- `packet_settles_by_wire` applied to Initial 0 of `lossyRun`, outstanding at
step 3 (0 ms), with `lossy_wire_acks`: the bound is 3043 ms, and the run
reaches 6100000. -/
theorem lossy_settles_by_wire :
    (∃ j, 3 ≤ j ∧ j < 18 ∧ PacketResolved lossyRun j .initial 0) ∨
    (∃ j sp, 3 ≤ j ∧ j < 18 ∧ (Stuck lossyRun j (.pto sp) ∨ Stuck lossyRun j (.probe sp))) ∨
    (∃ j, 3 ≤ j ∧ j < 18 ∧ AmplificationBlocked (lossyRun.state j)) ∨
    (∃ a n, 3 ≤ a ∧ a < 18 ∧ RefusedAt lossyRun .initial a n) ∨
    (∃ i j n, 3 ≤ i ∧ i < j ∧ j < 18 ∧ ElicitingAt lossyRun .initial i n ∧
      (lossyRun.state 3).next .initial ≤ n ∧ DroppedEliciting lossyRun .initial j n) :=
  packet_settles_by_wire lossyRun lossy_urgent lossy_punctual (start := 3) (k := 1) (delay := 40)
    (base := 1001) (c := 0) (number := 0) (space := .initial) (record := rec0) lossy_wire_acks
    lossy_periods
    (show Liveness.Outstanding (lossyRun.state 3) .initial 0 rec0 from c3_outstanding)
    (show c3.discarded .initial = false by wsimp) (fun h => by cases h)
    (show c3.ptoCount = 0 by wsimp) 18 (by decide) (le_refl _)
    (fun j _ le sp ne n => lossy_others j le sp ne n)
    (by rw [lossy_now_3, lossy_now_18]
        simp [SettleSpan, rec0])

/-- No batch is dropped on `lossyRun`, so the outcome is a resolution: the loss
at step 12 (`lossy_resolved`). -/
theorem lossy_no_drop (j : Nat) : lossyRun.event j ≠ .dropDatagram := by
  intro e
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
      simp [lossyRun, lossyEvent] at e
  | _ + 17 => simp [lossyRun, lossyEvent] at e

#print axioms lossy_settles_by_wire
#print axioms lossy_no_drop

end LossyWitness

end QuicConnSpec
