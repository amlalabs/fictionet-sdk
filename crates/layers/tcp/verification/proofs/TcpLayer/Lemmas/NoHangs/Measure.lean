import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.NoHangs.Fixed.BufLen
import TcpLayer.Effect.Tcp.ChosenOwed

/-! # The measures of TCP's no-hang proof

`tcp_no_hangs` (`Top/NoHangs.lean`) counts, of a host `s` polled at `now`:

* `nhWork now s`, lowered by every move at one time: `retryBurst`
  (`MeetsRfc.progress`' burst, which `emit` and `unsent` lower), then the
  owed replies not passed over yet (`owedLive`), the rows marked
  deferred that owe again (`coldOwes`), and the reports owed up
  (`reportsOwed`), in that order (`tail_lt`).
* `nhSilent now s`, lowered by every silent move at one time (`unsent`,
  `deferred`) and at most `tcpTicks` (`nhSilent_le_ticks`): per row its
  deferral, its timers due at `now`, its probe and reset bits, and while it
  sends, its cursor `SND.UNA + rowFlight - SND.NXT`, a retransmission timeout
  due (`SND.NXT - SND.UNA`, what the timeout moves the cursor back by), its
  resend owed (1, and for lost segments the octets from the later of
  SND.UNA and HighRxt to SND.MAX), the path repair it still owes
  (`repairPart`) and its control bits; per owed reply its refusal, and its deferral until it was
  passed over (`replyPart`). The deferral marks count only
  when set at the time the moves run (`effAt now s`), since `prepare` clears
  older ones.

`crates/layers/tcp/tests/suite/no_hangs.rs` computes both natively (`measure`) and
checks that every move lowers `nhWork` and every silent move lowers
`nhSilent`, which stays within `tcpTicks`.

A path repair (`flight.retry_at` to `retry_end`, after a smaller path MTU)
is counted apart from the resend cursor (`repairPart`): a repair segment
moves `retry_at` past the repair cursor, and it ends within `SND.UNA` plus
the send buffer's text, below `SND.UNA + rowFlight`. Counting a due timeout at
`SND.NXT - SND.UNA` rather than a whole flight keeps the cursor and the
timeout together at most one flight, so a row is at most three flights and
87 (`rowSilent_le`), within its share of `tcpTicks` (`rowSilent_le_rowTicks`:
its send buffer holds at most its capacity). `no_hangs.rs` gives its rows flight arenas, answers segments on
the wire with ICMP "fragmentation needed", and checks a path repair refused
and deferred segment by segment (`no_hangs_path_repair_refused`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## `nhWork` -/

/-- The reports a row owes up, each one `pull` hands up (`take_report`). -/
def rowReports {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  TcpLayerTopCloseSpec.reportCount row.reports

theorem rowReports_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : rowReports row ≤ 5 := by
  unfold rowReports TcpLayerTopCloseSpec.reportCount
  cases row.reports.close <;> simp only [] <;> split_ifs <;> omega

/-- 1 for a row marked deferred that owes again. -/
def coldOwesBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  if (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = true then 1 else 0

theorem coldOwesBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : coldOwesBit row ≤ 1 := by
  unfold coldOwesBit; split <;> omega

/-- The reports owed up. -/
noncomputable def reportsOwed (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows rowReports

/-- The rows marked deferred that owe again. -/
noncomputable def coldOwes (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows coldOwesBit

/-- The replies owed (on the ring, or a row's abort reset) from the chosen place on. -/
noncomputable def owedLive (s : Tcp M Bf Rn Rw Ow) : Nat :=
  L2 mem s - (TcpEffect.chosenOwed s).val

/-- The bound of `coldOwes` and `reportsOwed` together: `B_COLD * coldOwes + reportsOwed < B_TAIL`. -/
def B_COLD : Nat := 5 * Usize.max + 1
def B_TAIL : Nat := (Usize.max + 1) * B_COLD

/-- What is left after `retryBurst`. -/
noncomputable def tail (s : Tcp M Bf Rn Rw Ow) : Nat :=
  owedLive mem s * B_TAIL + coldOwes mem s * B_COLD + reportsOwed mem s

theorem reportsOwed_lt (s : Tcp M Bf Rn Rw Ow) : reportsOwed mem s < B_COLD := by
  have := sumRows_le_mul mem s.rows rowReports 5 rowReports_le
  unfold reportsOwed B_COLD; omega

theorem coldOwes_le (s : Tcp M Bf Rn Rw Ow) : coldOwes mem s ≤ Usize.max := by
  have := sumRows_le_mul mem s.rows coldOwesBit 1 coldOwesBit_le
  unfold coldOwes; omega

/-- What `tail` holds beside `owedLive` is less than one of its units. -/
theorem below_owedLive (s : Tcp M Bf Rn Rw Ow) :
    coldOwes mem s * B_COLD + reportsOwed mem s < B_TAIL := by
  have h1 := reportsOwed_lt mem s
  have h2 : coldOwes mem s * B_COLD ≤ Usize.max * B_COLD := Nat.mul_le_mul_right _ (coldOwes_le mem s)
  rw [B_TAIL, Nat.add_mul, Nat.one_mul]
  omega

theorem tail_lt (s : Tcp M Bf Rn Rw Ow) : tail mem s < B2 * B_TAIL := by
  have below := below_owedLive mem s
  have live : owedLive mem s < B2 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (L2_lt mem s)
  have := Nat.mul_le_mul_right B_TAIL (Nat.succ_le_of_lt live)
  rw [Nat.succ_mul] at this
  unfold tail; omega

/-- **The work left at one time**: `retryBurst`, then `tail`. -/
noncomputable def nhWork (_now : U64) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  retryBurst mem s * (B2 * B_TAIL) + tail mem s

/-- `nhWork` falls when `retryBurst` falls. -/
theorem nhWork_lt_of_burst {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (lt : retryBurst mem s' < retryBurst mem s) : nhWork mem now s' < nhWork mem now s := by
  have t := tail_lt mem s'
  have : retryBurst mem s' * (B2 * B_TAIL) + B2 * B_TAIL ≤ retryBurst mem s * (B2 * B_TAIL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
  unfold nhWork; omega

/-- `nhWork` falls when `retryBurst` does not rise and `tail` falls. -/
theorem nhWork_lt_of_tail {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (le : retryBurst mem s' ≤ retryBurst mem s) (lt : tail mem s' < tail mem s) :
    nhWork mem now s' < nhWork mem now s := by
  have : retryBurst mem s' * (B2 * B_TAIL) ≤ retryBurst mem s * (B2 * B_TAIL) :=
    Nat.mul_le_mul_right _ le
  unfold nhWork; omega

/-! ## `nhSilent` -/

/-- A row's largest flight: the octets its send buffer holds, and one each
for the SYN and the FIN. SND.MAX is within the buffer's text and the FIN
(`send_max_le_buf`), and the text starts at most one octet past SND.UNA
(the SYN), so SND.MAX - SND.UNA is at most this. -/
def rowFlight {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat := row.send_buffer.len.val + 2

/-- SND.MAX is within SND.UNA and the row's largest flight: the send
buffer's text starts at most one octet past SND.UNA (`textStart`, SND.ISS
at most SND.UNA), and SND.MAX is within the text and the FIN
(`send_max_le_buf`). -/
theorem max_le_una_flight {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (buf : row.incarnation.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.incarnation.send.fin with
       | .Sent at' => if row.incarnation.send.una.val ≤ at'.val then 1 else 0
       | _ => 0))
    (iss : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    row.incarnation.send.max.val ≤ row.incarnation.send.una.val + rowFlight row := by
  have hfin : (match row.incarnation.send.fin with
       | .Sent at' => if row.incarnation.send.una.val ≤ at'.val then 1 else 0
       | _ => 0) ≤ 1 := by
    split <;> (try split) <;> omega
  unfold textStart at buf
  simp only [conn.Conn.send] at buf
  unfold rowFlight
  omega

/-- The time the moves at `now` run at: the clock moved on to `now`
(`step_clock`, `seq::clock_at`). -/
def effAt {M Bf Rn Rw Ow : Type} (now : U64) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  max (if now.val < seq.FAR.val then now.val else seq.FAR.val - 1) s.clock.val

/-- The time the moves at `now` run at is the clock `step_clock` answers. -/
theorem effAt_eq {M Bf Rn Rw Ow : Type} (now : U64) (s : Tcp M Bf Rn Rw Ow) :
    effAt now s = (TcpLayerStepClock.effNow s now).val := by
  rw [TcpLayerStepClock.effNow_val]
  unfold effAt Machines.callTime
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  rw [hmax, hfar]
  split <;> omega

/-- The deferral marks hold at `e`: they were set then. -/
def marksAt {M Bf Rn Rw Ow : Type} (e : Nat) (s : Tcp M Bf Rn Rw Ow) : Bool :=
  decide (s.deferred_at.val = e)

/-- A timer reached at `e`. -/
def reachedAt (t : U64) (e : Nat) : Nat :=
  if t.val < seq.FAR.val ∧ t.val ≤ e then 1 else 0

theorem reachedAt_le (t : U64) (e : Nat) : reachedAt t e ≤ 1 := by
  unfold reachedAt; split <;> omega

/-- The row is marked deferred, the marks holding. -/
def coldAt {Bf Rn : Type} (marks : Bool) (row : conn.Conn Bf Rn) : Bool :=
  marks && decide ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)

/-- `tickingCount` at `e`, the row's mark read as `cold`: a marked row is
ticked only at its user timeout, which closes it. What a resend can still do
counts only while the idle timer is not reached: a tick is not asked to lower
this count, only not to raise it. -/
def tickingAt {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  if cold then reachedAt row.incarnation.timers.idle e
  else
    reachedAt row.incarnation.timers.time_wait e +
    (match row.incarnation.state with
      | conn.State.TimeWait =>
        if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧
          e = seq.FAR.val then 1 else 0
      | _ => 0) +
    reachedAt row.incarnation.timers.idle e +
    reachedAt row.incarnation.timers.retransmit e +
    reachedAt row.incarnation.timers.ack e +
    liveCount (reachedAt row.incarnation.timers.retransmit e) (1 - reachedAt row.incarnation.timers.idle e) row

theorem tickingAt_le {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    tickingAt e cold row ≤ 6 := by
  unfold tickingAt
  split
  · exact (reachedAt_le _ _).trans (by decide)
  · have h1 := reachedAt_le row.incarnation.timers.time_wait e
    have h2 := reachedAt_le row.incarnation.timers.idle e
    have h3 := reachedAt_le row.incarnation.timers.retransmit e
    have h4 := reachedAt_le row.incarnation.timers.ack e
    by_cases tw : row.incarnation.state = .TimeWait
    · have live := liveCount_else (row := row) (reachedAt row.incarnation.timers.retransmit e)
        (1 - reachedAt row.incarnation.timers.idle e)
        (by rw [tw]; exact conn.State.noConfusion) (by rw [tw]; exact conn.State.noConfusion)
      rw [live, tw]
      simp only []
      split_ifs <;> omega
    · have live := liveCount_le (reachedAt row.incarnation.timers.retransmit e)
        (1 - reachedAt row.incarnation.timers.idle e) row
      have far : (match row.incarnation.state with
          | conn.State.TimeWait =>
            if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧
              e = seq.FAR.val then 1 else 0
          | _ => 0) = 0 := by
        cases st : row.incarnation.state <;> first | rfl | exact absurd st tw
      omega

/-- Reading a row's mark as holding does not raise the timers it counts. -/
theorem tickingAt_marked_le {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    tickingAt e true row ≤ tickingAt e cold row := by
  cases cold
  · unfold tickingAt
    simp only [↓reduceIte, Bool.false_eq_true]
    omega
  · exact le_refl _

/-- The FIN still to go: queued, or sent with SND.NXT pulled back to it. -/
def finUnsentBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.send.fin with
  | .None => 0
  | .Queued => 1
  | .Sent at' => if row.incarnation.send.next.val ≤ at'.val then 1 else 0

theorem finUnsentBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : finUnsentBit row ≤ 1 := by
  unfold finUnsentBit; split <;> (try split) <;> omega

/-- An ACK owed, or waiting at its timer: a window probe that becomes due takes it along. -/
def ackBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  if row.incarnation.ack_owed = true ∨ row.incarnation.timers.ack ≠ seq.FAR then 1 else 0

theorem ackBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : ackBit row ≤ 1 := by
  unfold ackBit; split <;> omega

/-- The row has to ask its peer: its window probe is owed, or due at `e`, or, on a row that does not probe and has
nothing in flight, a keep-alive is owed. -/
def askBit {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) : Nat :=
  if TcpEffect.probing row then
    match row.incarnation.retrans.probe_owed with | .Owed | .Next => 1 | .No => reachedAt (TcpEffect.probeAt row) e
  else if row.incarnation.send.max = row.incarnation.send.una then
    match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0
  else 0

theorem askBit_le {Bf Rn : Type} (e : Nat) (row : conn.Conn Bf Rn) : askBit e row ≤ 1 := by
  unfold askBit
  split_ifs <;> [split; split; skip] <;> first | exact reachedAt_le _ _ | decide

/-- The path repair a row still owes: the octets from its repair cursor
(`retry_at`, at least SND.UNA) to `retry_end` (at most a flight past
SND.UNA), and the FIN when it is repaired apart. -/
def repairPart {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  if row.flight.retry_end.val = 0 then 0
  else
    (min row.flight.retry_end.val (row.incarnation.send.una.val + rowFlight row) -
      max row.flight.retry_at.val row.incarnation.send.una.val) +
    (if row.flight.retry_fin then 1 else 0)

theorem repairPart_le {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    repairPart row ≤ rowFlight row + 1 := by
  unfold repairPart
  split
  · omega
  · have : (if row.flight.retry_fin then 1 else 0) ≤ 1 := by split <;> omega
    omega

/-- The cursor with a due timeout's move back: at most one flight. -/
theorem cursor_rto_le (una next F : Nat) (r : Nat) (hr : r ≤ 1) :
    min (una + F - next) F + r * min (next - una) F ≤ F := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> omega

/-- What a row that sends can still refuse at one time: its cursor up to a
flight past SND.UNA, while a retransmission timeout is due what it moves the
cursor back by, its resend owed (lost segments: 1 and the octets past the later
of SND.UNA and HighRxt), its path repair, and its control bits. -/
def flightPart {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.state with
  | .Closed | .Listen => 0
  | _ =>
    min (row.incarnation.send.una.val + rowFlight row - row.incarnation.send.next.val)
      (rowFlight row) +
    (if cold then 0 else reachedAt row.incarnation.timers.retransmit e *
      min (row.incarnation.send.next.val - row.incarnation.send.una.val) (rowFlight row)) +
    (match row.incarnation.resend with
      | .No => 0
      | .First => 1
      | .Lost => 1 + min (row.incarnation.send.max.val -
        max row.incarnation.send.una.val row.incarnation.send_cold.rxt.val) (rowFlight row)) +
    repairPart row +
    2 * ackBit row + 2 * askBit e row +
    2 * synUnsentBit row + 2 * finUnsentBit row

theorem flightPart_le {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    flightPart e cold row ≤ 3 * rowFlight row + 10 := by
  unfold flightPart
  split
  · omega
  · omega
  · have h1 := reachedAt_le row.incarnation.timers.retransmit e
    have h2 : min (row.incarnation.send.una.val + rowFlight row - row.incarnation.send.next.val)
          (rowFlight row) +
        (if cold then 0 else reachedAt row.incarnation.timers.retransmit e *
          min (row.incarnation.send.next.val - row.incarnation.send.una.val) (rowFlight row)) ≤
          rowFlight row := by
      split
      · omega
      · exact cursor_rto_le _ _ _ _ h1
    have h3 : (match row.incarnation.resend with
        | .No => 0
        | .First => 1
        | .Lost => 1 + min (row.incarnation.send.max.val -
        max row.incarnation.send.una.val row.incarnation.send_cold.rxt.val) (rowFlight row)) ≤
        rowFlight row + 1 := by
      cases row.incarnation.resend <;> simp only [] <;> omega
    have h4 := synUnsentBit_le row
    have h5 := finUnsentBit_le row
    have h6 := ackBit_le row
    have h7 := askBit_le e row
    have h8 := repairPart_le row
    omega

/-- What a row can still do silently at `e`, its mark read as `cold`. -/
def rowSilent {Bf Rn : Type} (e : Nat) (marks : Bool) (row : conn.Conn Bf Rn) : Nat :=
  (if row.owes = true ∨ coldAt marks row = false then 1 else 0) +
  8 * tickingAt e (coldAt marks row) row + 8 * probeAnsBit row + 4 * resetBit row +
  flightPart e (coldAt marks row) row

/-- What a row can still do silently is at most `rowTicks` of its largest
flight less 2: three flights, 10 for its control bits, and 77 for its
deferral, timers, probe and reset bits. -/
theorem rowSilent_le {Bf Rn : Type} (e : Nat) (marks : Bool) (row : conn.Conn Bf Rn) :
    rowSilent e marks row ≤ 3 * rowFlight row + 87 := by
  have h1 := tickingAt_le e (coldAt marks row) row
  have h2 := probeAnsBit_le row
  have h3 := resetBit_le row
  have h4 := flightPart_le e (coldAt marks row) row
  have h0 : (if row.owes = true ∨ coldAt marks row = false then 1 else 0) ≤ 1 := by
    split <;> omega
  unfold rowSilent
  omega

/-- What the queue can still do silently at `e`: each reply can be refused, and each from the
chosen place on be deferred, every one when the marks are of another time. -/
def replyPart {M Bf Rn Rw Ow : Type} (e : Nat) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  s.owed_len.val +
    (s.owed_len.val - if s.deferred_at.val = e then (TcpEffect.chosenOwed s).val else 0)

theorem replyPart_le {M Bf Rn Rw Ow : Type} (e : Nat) (s : Tcp M Bf Rn Rw Ow) :
    replyPart e s ≤ 2 * s.owed_len.val := by
  unfold replyPart; omega

/-- **What silent moves at `now` can still do.** -/
noncomputable def nhSilent (now : U64) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  replyPart (effAt now s) s +
    sumRows mem s.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))

/-! ## `nhSilent` is within `tcpTicks` -/

private theorem range_map_sum_le (n : Nat) (g1 g2 : Nat → Nat) (h : ∀ k, k < n → g1 k ≤ g2 k) :
    ((List.range n).map g1).sum ≤ ((List.range n).map g2).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    omega

/-- A row sum over a host's rows is monotone in what it sums on the rows the
host holds. -/
theorem sumRows_le_slots (s : Tcp M Bf Rn Rw Ow) (f g : conn.Conn Bf Rn → Nat)
    (h : ∀ i r, SlotSome mem s i r → f r ≤ g r) :
    sumRows mem s.rows f ≤ sumRows mem s.rows g := by
  classical
  unfold sumRows
  by_cases hc : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  · obtain ⟨n, hn⟩ := hc
    rw [rowsCount_of_eq mem s.rows n hn]
    refine range_map_sum_le _ _ _ fun k hk => ?_
    unfold rowVal
    by_cases hex : ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows u = ok (some r)
    · rw [dite_eq_left hex, dite_eq_left hex]
      have spec := Classical.choose_spec (Classical.choose_spec hex)
      exact h _ _ ⟨n, hn, by rw [spec.1]; exact hk, spec.2⟩
    · rw [dite_eq_right hex, dite_eq_right hex]
  · have z : rowsCount mem s.rows = 0 := by
      unfold rowsCount; exact dite_eq_right hc
    rw [z]
    exact le_refl _

variable {mem}

/-- A row the host holds can still do silently at most the ticks of its send buffer, which holds at most its capacity. -/
theorem rowSilent_le_rowTicks {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {i : Usize} {r : conn.Conn Bf Rn}
    (slot : SlotSome mem s i r) (e : Nat) (marks : Bool) :
    rowSilent e marks r ≤ rowTicks (bufLen mem r.send_buffer.storage) := by
  obtain ⟨cs, reads, hRows, notBefore, _⟩ := rel.toRel.witness
  have hlen : r.send_buffer.len.val ≤ ((bufLaw laws).view r.send_buffer.storage).length := by
    by_cases gone : LetGo r
    · rw [TcpLayerTopCloseArriveCommon.letGo_empty reads hRows notBefore slot gone]
      exact Nat.zero_le _
    · have ring := (hRows.slot_wf i r slot).send_wf gone
      exact ring.stored ▸ ring.sized.2.1
  have hle := rowSilent_le e marks r
  unfold rowTicks
  rw [bufLen_eq_view laws]
  unfold rowFlight at hle
  omega

/-- **`nhSilent` is within `tcpTicks`**, on a related state with the arena
counts and the rows' capacities of `s₁`. -/
theorem nhSilent_le_ticks {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s₁ s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (fixed : Fixed mem s₁ s) :
    nhSilent mem now s ≤ tcpTicks mem s₁ := by
  have hrows := sumRows_le_slots mem s (rowSilent (effAt now s) (marksAt (effAt now s) s))
    (capTicks mem) (fun _ _ slot => (rowSilent_le_rowTicks rel slot _ _).trans (Nat.le_add_right _ _))
  have hticks : sumRows mem s.rows (capTicks mem) = rowsTicks mem s₁ :=
    rowsTicks_of_fixed mem fixed
  have howed : s.owed_len.val ≤ owedPlaces mem s := by
    have le := rel.clock_inv.owed_len_le
    rw [owedPlaces_of_eq mem ((owedLaw laws).as_ref s.owed)]
    exact le
  rw [fixed.owed] at howed
  have replies := replyPart_le (effAt now s) s
  unfold nhSilent tcpTicks
  omega

end TcpLayerNoHangs
