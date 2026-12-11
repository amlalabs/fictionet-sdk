import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec

/-! # The measures of TCP's no-hang proof

`tcp_no_hangs` (`Top/NoHangs.lean`) counts, of a host `s` polled at `now`:

* `nhWork now s`, lowered by every move at one time: `retryBurst`
  (`MeetsRfc.progress`' burst, which `emit` and `unsent` lower), then the
  owed replies while the head is not deferred (`owedLive`), the rows marked
  deferred that owe again (`coldOwes`), and the reports owed up
  (`reportsOwed`), in that order (`tail_lt`).
* `nhSilent now s`, lowered by every silent move at one time (`unsent`,
  `deferred`) and at most `tcpTicks` (`nhSilent_le_ticks`): per row its
  deferral, its timers due at `now`, its probe and reset bits, and while it
  sends, its cursor `SND.UNA + FLIGHT - SND.NXT`, a retransmission timeout
  due (`SND.NXT - SND.UNA`, what the timeout moves the cursor back by), its
  resend owed (1, and for lost segments the octets from the later of
  SND.UNA and HighRxt to SND.MAX), the path repair it still owes
  (`repairPart`) and its control bits; per owed reply its refusal and the head's deferral. The deferral marks count only
  when set at the time the moves run (`effAt now s`), since `prepare` clears
  older ones.

`layers/tcp/tests/suite/no_hangs.rs` computes both natively (`measure`) and
checks that every move lowers `nhWork` and every silent move lowers
`nhSilent`, which stays within `tcpTicks`.

A path repair (`flight.retry_at` to `retry_end`, after a smaller path MTU)
is counted apart from the resend cursor (`repairPart`): a repair segment
moves `retry_at` past the repair cursor, and it ends within `SND.UNA` plus
the send window, below `SND.UNA + FLIGHT`. Counting a due timeout at
`SND.NXT - SND.UNA` rather than a whole flight leaves room for it within
one row's `2 ^ 32 + 64`: the cursor and the timeout together are at most
one flight. `no_hangs.rs` gives its rows flight arenas, answers segments on
the wire with ICMP "fragmentation needed", and checks a path repair refused
and deferred segment by segment (`no_hangs_path_repair_refused`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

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

/-- 1 while a reply is owed (on the ring, or a row's abort reset) and the
head is not marked deferred. -/
noncomputable def owedLive (s : Tcp M Bf Rn Rw Ow) : Nat :=
  if (s.deferred_mask.val &&& DEFERRED_OWED.val) = 0 ∧ 0 < L2 mem s then 1 else 0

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

theorem owedLive_le (s : Tcp M Bf Rn Rw Ow) : owedLive mem s ≤ 1 := by
  unfold owedLive; split <;> omega

theorem tail_lt (s : Tcp M Bf Rn Rw Ow) : tail mem s < 2 * B_TAIL := by
  have h1 := reportsOwed_lt mem s
  have h2 := coldOwes_le mem s
  have h3 := owedLive_le mem s
  have h4 : coldOwes mem s * B_COLD ≤ Usize.max * B_COLD := Nat.mul_le_mul_right _ h2
  have h5 : owedLive mem s * B_TAIL ≤ 1 * B_TAIL := Nat.mul_le_mul_right _ h3
  unfold tail B_TAIL
  rw [Nat.add_mul, Nat.one_mul] at *
  unfold B_TAIL at h5
  rw [Nat.add_mul, Nat.one_mul] at h5
  omega

/-- **The work left at one time**: `retryBurst`, then `tail`. -/
noncomputable def nhWork (_now : U64) (s : Tcp M Bf Rn Rw Ow) : Nat :=
  retryBurst mem s * (2 * B_TAIL) + tail mem s

/-- `nhWork` falls when `retryBurst` falls. -/
theorem nhWork_lt_of_burst {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (lt : retryBurst mem s' < retryBurst mem s) : nhWork mem now s' < nhWork mem now s := by
  have t := tail_lt mem s'
  have : retryBurst mem s' * (2 * B_TAIL) + 2 * B_TAIL ≤ retryBurst mem s * (2 * B_TAIL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
  unfold nhWork; omega

/-- `nhWork` falls when `retryBurst` does not rise and `tail` falls. -/
theorem nhWork_lt_of_tail {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (le : retryBurst mem s' ≤ retryBurst mem s) (lt : tail mem s' < tail mem s) :
    nhWork mem now s' < nhWork mem now s := by
  have : retryBurst mem s' * (2 * B_TAIL) ≤ retryBurst mem s * (2 * B_TAIL) :=
    Nat.mul_le_mul_right _ le
  unfold nhWork; omega

/-! ## `nhSilent` -/

/-- The largest flight, SND.MAX - SND.UNA (RFC 7323 section 2.3, one
octet each for the SYN and the FIN). -/
def FLIGHT : Nat := 2 ^ 30 + 2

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

/-- `tickingCount` at `e`, the row's mark read as `cold`. -/
def tickingAt {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  if cold then 0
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
    (match row.incarnation.state with | conn.State.Closed => 0 | _ => 1)

theorem tickingAt_le {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    tickingAt e cold row ≤ 6 := by
  unfold tickingAt
  split
  · omega
  · have h1 := reachedAt_le row.incarnation.timers.time_wait e
    have h2 := reachedAt_le row.incarnation.timers.idle e
    have h3 := reachedAt_le row.incarnation.timers.retransmit e
    have h4 := reachedAt_le row.incarnation.timers.ack e
    have htw : (match row.incarnation.state with
        | conn.State.TimeWait =>
          if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧
            e = seq.FAR.val then 1 else 0
        | _ => 0) ≤ 1 := by
      cases row.incarnation.state <;> simp only []
      all_goals try exact Nat.zero_le 1
      split <;> omega
    have hlive : (match row.incarnation.state with | conn.State.Closed => 0 | _ => 1) ≤ 1 := by
      cases row.incarnation.state <;> decide
    omega

/-- The FIN still to go: queued, or sent with SND.NXT pulled back to it. -/
def finUnsentBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.send.fin with
  | .None => 0
  | .Queued => 1
  | .Sent at' => if row.incarnation.send.next.val ≤ at'.val then 1 else 0

theorem finUnsentBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : finUnsentBit row ≤ 1 := by
  unfold finUnsentBit; split <;> (try split) <;> omega

/-- The path repair a row still owes: the octets from its repair cursor
(`retry_at`, at least SND.UNA) to `retry_end` (at most a flight past
SND.UNA), and the FIN when it is repaired apart. -/
def repairPart {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  if row.flight.retry_end.val = 0 then 0
  else
    (min row.flight.retry_end.val (row.incarnation.send.una.val + FLIGHT) -
      max row.flight.retry_at.val row.incarnation.send.una.val) +
    (if row.flight.retry_fin then 1 else 0)

theorem repairPart_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : repairPart row ≤ FLIGHT + 1 := by
  unfold repairPart
  split
  · omega
  · have : (if row.flight.retry_fin then 1 else 0) ≤ 1 := by split <;> omega
    omega

/-- The cursor with a due timeout's move back: at most one flight. -/
theorem cursor_rto_le (una next : Nat) (r : Nat) (hr : r ≤ 1) :
    min (una + FLIGHT - next) FLIGHT + r * min (next - una) FLIGHT ≤ FLIGHT := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> omega

/-- What a row that sends can still refuse at one time: its cursor up to a
flight past SND.UNA, while a retransmission timeout is due what it moves the
cursor back by, its resend owed (lost segments: 1 and the octets past the later
of SND.UNA and HighRxt), its path repair, and its control bits. -/
def flightPart {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.state with
  | .Closed | .Listen => 0
  | _ =>
    min (row.incarnation.send.una.val + FLIGHT - row.incarnation.send.next.val) FLIGHT +
    (if cold then 0 else reachedAt row.incarnation.timers.retransmit e *
      min (row.incarnation.send.next.val - row.incarnation.send.una.val) FLIGHT) +
    (match row.incarnation.resend with
      | .No => 0
      | .First => 1
      | .Lost => 1 + min (row.incarnation.send.max.val -
        max row.incarnation.send.una.val row.incarnation.send_cold.rxt.val) FLIGHT) +
    repairPart row +
    2 * (if row.incarnation.ack_owed then 1 else 0) +
    2 * (match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0) +
    2 * synUnsentBit row + 2 * finUnsentBit row

theorem flightPart_le {Bf Rn : Type} (e : Nat) (cold : Bool) (row : conn.Conn Bf Rn) :
    flightPart e cold row ≤ 3 * FLIGHT + 10 := by
  unfold flightPart
  split
  · omega
  · omega
  · have h1 := reachedAt_le row.incarnation.timers.retransmit e
    have h2 : min (row.incarnation.send.una.val + FLIGHT - row.incarnation.send.next.val) FLIGHT +
        (if cold then 0 else reachedAt row.incarnation.timers.retransmit e *
          min (row.incarnation.send.next.val - row.incarnation.send.una.val) FLIGHT) ≤ FLIGHT := by
      split
      · omega
      · exact cursor_rto_le _ _ _ h1
    have h3 : (match row.incarnation.resend with
        | .No => 0
        | .First => 1
        | .Lost => 1 + min (row.incarnation.send.max.val -
        max row.incarnation.send.una.val row.incarnation.send_cold.rxt.val) FLIGHT) ≤
        FLIGHT + 1 := by
      cases row.incarnation.resend <;> simp only [FLIGHT] <;> omega
    have h4 := synUnsentBit_le row
    have h5 := finUnsentBit_le row
    have h6 : (if row.incarnation.ack_owed then 1 else 0) ≤ 1 := by split <;> omega
    have h7 : (match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0) ≤ 1 := by
      cases row.incarnation.keep_alive_owed <;> simp
    have h8 := repairPart_le row
    omega

/-- What a row can still do silently at `e`, its mark read as `cold`. -/
def rowSilent {Bf Rn : Type} (e : Nat) (marks : Bool) (row : conn.Conn Bf Rn) : Nat :=
  (if row.owes = true ∨ coldAt marks row = false then 1 else 0) +
  8 * tickingAt e (coldAt marks row) row + 8 * probeAnsBit row + 4 * resetBit row +
  flightPart e (coldAt marks row) row

/-- One row's share of `tcpTicks`. -/
def ROW_TICKS : Nat := 2 ^ 32 + 64

theorem rowSilent_le {Bf Rn : Type} (e : Nat) (marks : Bool) (row : conn.Conn Bf Rn) :
    rowSilent e marks row ≤ ROW_TICKS := by
  have h1 := tickingAt_le e (coldAt marks row) row
  have h2 := probeAnsBit_le row
  have h3 := resetBit_le row
  have h4 := flightPart_le e (coldAt marks row) row
  have h0 : (if row.owes = true ∨ coldAt marks row = false then 1 else 0) ≤ 1 := by
    split <;> omega
  unfold rowSilent ROW_TICKS
  unfold FLIGHT at h4
  omega

/-- The owed head is marked deferred, the marks holding at `e`. -/
def owedDeferredAt {M Bf Rn Rw Ow : Type} (e : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.deferred_at.val = e ∧ (s.deferred_mask.val &&& DEFERRED_OWED.val) ≠ 0

/-- **What silent moves at `now` can still do.** -/
noncomputable def nhSilent (now : U64) (s : Tcp M Bf Rn Rw Ow) : Nat := by
  classical
  exact 2 * s.owed_len.val +
    (if 0 < s.owed_len.val ∧ ¬ owedDeferredAt (effAt now s) s then 1 else 0) +
    sumRows mem s.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))

/-! ## `nhSilent` is within `tcpTicks` -/

private theorem range_sum_le (n B : Nat) (g : Nat → Nat) (hg : ∀ k, k < n → g k ≤ B) :
    ((List.range n).map g).sum ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h1 := ih (fun k hk => hg k (by omega))
    have h2 := hg n (Nat.lt_succ_self n)
    rw [Nat.succ_mul]
    omega

/-- A row sum is at most the rows times a bound of each row. -/
theorem sumRows_le_count (t : Rw) (f : conn.Conn Bf Rn → Nat) (B : Nat) (hf : ∀ r, f r ≤ B) :
    sumRows mem t f ≤ rowsCount mem t * B := by
  unfold sumRows
  exact range_sum_le _ B _ (fun k _ => rowVal_le mem t f B k hf)

theorem rowsCount_eq_rowCount (s : Tcp M Bf Rn Rw Ow) :
    rowsCount mem s.rows = rowCount mem s := by
  unfold rowsCount rowCount; rfl

variable {mem}

/-- **`nhSilent` is within `tcpTicks`**, on a related state with the arena
counts of `s₁`. -/
theorem nhSilent_le_ticks {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s₁ s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopInvPlus mem laws config key cookieKey s l h) (fixed : Fixed mem s₁ s) :
    nhSilent mem now s ≤ tcpTicks mem s₁ := by
  classical
  have hrows := sumRows_le_count mem s.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))
    ROW_TICKS (rowSilent_le _ _)
  rw [rowsCount_eq_rowCount, fixed.1] at hrows
  have howed : s.owed_len.val ≤ owedPlaces mem s := by
    have le := rel.clock_inv.owed_len_le
    rw [owedPlaces_of_eq mem ((owedLaw laws).as_ref s.owed)]
    exact le
  rw [fixed.2] at howed
  have hhead : (if 0 < s.owed_len.val ∧ ¬ owedDeferredAt (effAt now s) s then 1 else 0) ≤ 1 := by
    split <;> omega
  unfold nhSilent tcpTicks
  unfold ROW_TICKS at hrows
  omega

end TcpLayerNoHangs
