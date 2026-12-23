import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Inv.TopInv.RowDefs.FlightWf
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Output.ShiftFor
import TcpLayer.Effect.Assemble.RunsCapacity
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Memory.BuffersFit
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.MaxHalf
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Effect.Memory.RowFits
import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.ReceivingEmpty
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Conn.SendingEmpty
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.ReopenNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStart

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

/-! # Base case (`Tcp.new`)

Proves:
* Per-function thin `*_spec` lemmas for `memory.MAX_HALF`, `memory.layout`,
  `memory.buffers_fit`, `conn.Conn.reset_closed_in_place`, `memory.reset_rows`,
  and `Tcp.new`.
* `tcp_new_inv`: for EVERY configuration `config`, arenas `arenas`, and ISN key
  `key` accepted by `Tcp.new mem config arenas key = ok (some s₀)`, under ONLY
  the four `StorageLaws` (`SliceLawful` × 3 + `RowsLawful`), `TcpTopRel` holds
  at `(s₀, [], [])`.
-/

/-! ## Per-function thin `*_spec` lemmas -/

theorem max_half_spec {m : Usize} (h : memory.MAX_HALF = ok m) :
    m.val = Usize.max / 2 := by
  rw [TcpEffect.max_half_eq] at h
  obtain rfl := Library.ok_inj h
  exact TcpEffect.maxHalf_val

theorem layout_spec {config : memory.Config} {lay : memory.Layout}
    (h : memory.layout config = ok lay) :
    lay.rows = config.connections ∧
    lay.receive_bytes = config.receive_bytes ∧
    lay.send_bytes = config.send_bytes ∧
    lay.runs = config.runs ∧
    lay.early = config.early_runs ∧
    lay.owed = config.resets := by
  rw [TcpEffect.layout_eq] at h
  obtain rfl := Library.ok_inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ring_capacity_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (cap : Usize)
    (h : ring.Ring.capacity bR bM r = ok cap) :
    cap.val = (lw.view r.storage).length := by
  rw [TcpEffect.capacity_lawful lw] at h
  obtain rfl := ok_inj h
  exact Slice.len_val _

private theorem runs_capacity_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (cap : Usize)
    (h : assemble.Runs.capacity eR eM r = ok cap) :
    cap.val = (lw.view r.rows).length := by
  rw [TcpEffect.runs_capacity_eq, lw.as_ref, bind_ok] at h
  obtain rfl := ok_inj h
  exact Slice.len_val _

private theorem shiftForGo_eq_tcpShiftFor_go (capacity : Nat) :
    ∀ (k s : Nat), s + k = 14 → TcpEffect.shiftForGo capacity k s = tcpShiftFor.go capacity s
  | 0, s, hk => by
    have hs14 : s = 14 := by omega
    unfold TcpEffect.shiftForGo tcpShiftFor.go
    simp [hs14]
  | k + 1, s, hk => by
    unfold TcpEffect.shiftForGo
    conv_rhs => unfold tcpShiftFor.go
    have hlt14 : ¬ s ≥ 14 := by omega
    have hsh : 65535 <<< s = 65535 * 2 ^ s := Nat.shiftLeft_eq 65535 s
    by_cases hc : 65535 * 2 ^ s < capacity
    · have hnge : ¬ (65535 <<< s) ≥ capacity := by rw [hsh]; omega
      simp only [hc, ↓reduceIte, hlt14, hnge]
      exact shiftForGo_eq_tcpShiftFor_go capacity k (s + 1) (by omega)
    · have hge : (65535 <<< s) ≥ capacity := by rw [hsh]; omega
      simp only [hc, ↓reduceIte, hlt14, hge]

/-- Thin spec for `output.shift_for` against `RfcFormTcpReading.tcpShiftFor`. -/
theorem output_shift_for_spec (capacity : Usize) (s : U8)
    (h : output.shift_for capacity = ok s) :
    s.val = tcpShiftFor capacity.val := by
  rw [TcpEffect.shift_for_eq] at h
  obtain rfl := ok_inj h
  rw [TcpEffect.shiftForValue_val]
  unfold TcpEffect.shiftForNat tcpShiftFor
  exact shiftForGo_eq_tcpShiftFor_go capacity.val 14 0 rfl

/-- What `memory.row_fits` checks of one row: buffers at least as large as
`lay` and at most `MAX_HALF`, a receive buffer of `lay`'s window scale, and
run tables at least as large as `lay`. -/
theorem row_fits_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {row : conn.Conn B E} {lay : memory.Layout}
    (h : memory.row_fits bR bM eR eM row lay = ok true) :
    lay.receive_bytes.val ≤ (lwB.view row.recv_buffer.storage).length ∧
    (lwB.view row.recv_buffer.storage).length ≤ Usize.max / 2 ∧
    lay.send_bytes.val ≤ (lwB.view row.send_buffer.storage).length ∧
    (lwB.view row.send_buffer.storage).length ≤ Usize.max / 2 ∧
    lay.early.val ≤ (lwE.view row.early.rows).length ∧
    lay.runs.val ≤ (lwE.view row.sacked.rows).length ∧
    tcpShiftFor (lwB.view row.recv_buffer.storage).length = tcpShiftFor lay.receive_bytes.val := by
  have run := (TcpEffect.row_fits_effect bR bM eR eM row lay true).mp h
  match run with
  | .runs (rx := recv) (tx := send) (scale := scale) (early := early) (sacked := sacked)
      (capacities := capacities) (bounds := bounds) (shifts := shifts)
      (early_read := earlyRead) (sacked_read := sackedRead) (result := result) =>
    have recvValue := ring_capacity_spec lwB row.recv_buffer recv capacities.recv_read
    have sendValue := ring_capacity_spec lwB row.send_buffer send capacities.send_read
    have earlyValue := runs_capacity_spec lwE row.early early earlyRead
    have sackedValue := runs_capacity_spec lwE row.sacked sacked sackedRead
    have recvMin : lay.receive_bytes.val ≤ recv.val := bounds.recv_min
    have recvMax : recv.val ≤ TcpEffect.maxHalf.val := bounds.recv_max
    have sendMin : lay.send_bytes.val ≤ send.val := bounds.send_min
    have sendMax : send.val ≤ TcpEffect.maxHalf.val := bounds.send_max
    rw [TcpEffect.maxHalf_val] at recvMax sendMax
    have runs : ((early ≥ lay.early) && (sacked ≥ lay.runs)) = true := result.symm
    obtain ⟨earlyMin, sackedMin⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] using runs
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [← earlyValue]; exact earlyMin
    · rw [← sackedValue]; exact sackedMin
    · rw [← recvValue, ← output_shift_for_spec recv scale shifts.actual_read,
        ← output_shift_for_spec lay.receive_bytes scale shifts.requested_read]

theorem buffers_fit_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {rows : R} {lay : memory.Layout} {count : Usize}
    (hcnt : rowsI.count rows = ok count)
    (h : memory.buffers_fit bR bM eR eM rowsI rows lay = ok true) :
    ∀ i : Usize, i.val < count.val →
      ∀ row : conn.Conn B E, rowsI.row rows i = ok (some row) →
        lay.receive_bytes.val ≤ (lwB.view row.recv_buffer.storage).length ∧
        (lwB.view row.recv_buffer.storage).length ≤ Usize.max / 2 ∧
        lay.send_bytes.val ≤ (lwB.view row.send_buffer.storage).length ∧
        (lwB.view row.send_buffer.storage).length ≤ Usize.max / 2 ∧
        lay.early.val ≤ (lwE.view row.early.rows).length ∧
        lay.runs.val ≤ (lwE.view row.sacked.rows).length ∧
        tcpShiftFor (lwB.view row.recv_buffer.storage).length = tcpShiftFor lay.receive_bytes.val := by
  match TcpEffect.buffers_fit_effect.mp h with
  | .checked (count_read := read) (scan := scan) =>
    rw [hcnt] at read
    obtain rfl := Library.ok_inj read
    cases scan with
    | hit _ _ _ refused => cases refused
    | none all =>
      intro i below row present
      match all i (Nat.zero_le _) below with
      | .empty (read := read) =>
        rw [present] at read
        cases Library.ok_inj read
      | .fitting (read := read) (fits := fits) =>
        rw [present] at read
        obtain rfl := Option.some.inj (Library.ok_inj read)
        exact row_fits_spec lwB lwE fits

/-- Thin spec for `conn.Conn.reset_closed_in_place` using named projections only. -/
theorem reset_closed_in_place_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : conn.Conn.reset_closed_in_place bR bM eR eM row = ok row') :
    row'.state = conn.State.Closed ∧
    row'.owes = false ∧
    row'.cold_mask = 0#u8 ∧
    row'.now = 0#u64 ∧
    row'.ack_delay_ms = 0#u64 ∧
    row'.timers = conn.Timers.NONE ∧
    row'.reset = conn.Reset.None ∧
    row'.reports = conn.Reports.EMPTY ∧
    (row'.challenge = conn.ChallengeLimit.DEFAULT ∧ row'.settings = conn.Settings.DEFAULT) ∧
    row'.recv_buffer.storage = row.recv_buffer.storage ∧
    row'.recv_buffer.start = 0#usize ∧
    row'.recv_buffer.len = 0#usize ∧
    row'.send_buffer.storage = row.send_buffer.storage ∧
    row'.send_buffer.start = 0#usize ∧
    row'.send_buffer.len = 0#usize ∧
    row'.early.rows = row.early.rows ∧
    row'.early.len = 0#usize ∧
    row'.sacked.rows = row.sacked.rows ∧
    row'.sacked.len = 0#usize ∧
    row'.flight = TcpEffect.flightCleared row.flight ∧
    row'.send.una = seq.CYCLE ∧
    row'.send.max = seq.CYCLE ∧
    row'.recv.next = seq.CYCLE ∧
    row'.recv.edge = seq.CYCLE ∧
    row'.keep_alive_ms = seq.FAR ∧
    row'.user_timeout_ms = seq.FAR ∧
    row'.keep_alive_at = seq.FAR ∧
    row'.user_timeout_at = seq.FAR ∧
    row'.incarnation.tw_at_far = false ∧
    row'.idle = conn.Idle.Off ∧
    row'.keep_alive_owed = conn.KeepAlive.No ∧
    row'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 } ∧
    row'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
    row'.retrans = conn.RetransLimits.DEFAULT ∧
    row'.incarnation.wait_v6 = 0#u64 ∧
    row'.generation = 0#u64 ∧
    (row'.recv.fin = false ∧ row'.incarnation.ended = none) ∧
    (row'.send.fin = conn.Fin.None ∧ row'.send.iss = seq.CYCLE) ∧
    ColdMaskSound row' := by
  rewrite [conn.Conn.reset_closed_in_place_eq] at h
  obtain ⟨incarnation, incarnationRun, h⟩ := bind_ok_inv h
  obtain ⟨_, sendRun, h⟩ := bind_ok_inv h
  obtain ⟨_, receiveRun, h⟩ := bind_ok_inv h
  obtain ⟨_, earlyRun, h⟩ := bind_ok_inv h
  obtain ⟨_, sackRun, h⟩ := bind_ok_inv h
  obtain ⟨_, flightRun, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  rewrite [conn.Incarnation.EMPTY_eq] at incarnationRun
  obtain ⟨cg, hcg, incarnationRun⟩ := bind_ok_inv incarnationRun
  obtain ⟨_, _, incarnationRun⟩ := bind_ok_inv incarnationRun
  obtain rfl := ok_inj incarnationRun
  have hcg_rec : cg.recovery = congestion.Recovery.None := by
    obtain ⟨iw, -, rfl⟩ := (TcpEffect.Congestion.new_effect _ _).mp hcg
    rfl
  simp only [TcpEffect.ring_clear_eq] at sendRun receiveRun
  rw [TcpEffect.runs_clear_eq] at earlyRun sackRun
  rw [TcpEffect.flight_clear_eq] at flightRun
  obtain rfl := ok_inj sendRun
  obtain rfl := ok_inj receiveRun
  obtain rfl := ok_inj earlyRun
  obtain rfl := ok_inj sackRun
  obtain rfl := ok_inj flightRun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    ⟨by simp only [conn.Conn.recv, conn.Receiving.EMPTY_eq], rfl⟩,
    ⟨by simp only [conn.Conn.send, conn.Sending.EMPTY_eq],
      by simp only [conn.Conn.send, conn.Sending.EMPTY_eq]⟩, ?_⟩
  all_goals try solve
    | simp only [conn.Conn.ack_delay_ms, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
        conn.Conn.send, conn.Conn.recv, conn.Conn.rtt_config, conn.Conn.state, conn.Conn.cold_mask,
        conn.Settings.DEFAULT_eq, conn.Sending.EMPTY_eq, conn.Receiving.EMPTY_eq,
        fictionet_core.rtt.TcpConfig.DEFAULT]

  constructor <;> intro hcm <;>
    simp [coldTx, coldRx, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.congestion,
      hcg_rec, conn.Settings.DEFAULT_eq, conn.ReopenState.NONE_eq, conn.EcnState.OFF_eq,
      conn.SendCold.EMPTY_eq, conn.RetransLimits.DEFAULT_eq, conn.RecvCold.EMPTY_eq] at hcm

private theorem reset_rows_loop_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (hRows : Machines.Storage.RowsLawful rowsI)
    (rows rows' : R) (count at_ : Usize)
    (fold : TcpEffect.ResetRowsLoopRun bR bM eR eM rowsI count at_ rows rows') :
    rowsI.count rows' = rowsI.count rows ∧
    (∀ i : Usize, i.val < at_.val → rowsI.row rows' i = rowsI.row rows i) ∧
    (∀ i : Usize, at_.val ≤ i.val → i.val < count.val →
      ∀ row' : conn.Conn B E, rowsI.row rows' i = ok (some row') →
        ∃ row, rowsI.row rows i = ok (some row) ∧
          conn.Conn.reset_closed_in_place bR bM eR eM row = ok row') := by
  obtain ⟨agree, write, _, empty⟩ := hRows
  induction fold with
  | done past =>
    exact ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => by omega⟩
  | @step index next rows middle result below step inc _ after =>
    have nextValue : next.val = index.val + 1 := by simpa using Library.add_val inc
    obtain ⟨countAfter, beforeAfter, readAfter⟩ := after
    cases step with
    | empty read =>
      obtain ⟨_, _, rowRead, mutRead⟩ := agree rows index
      rw [read] at mutRead
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj mutRead
      have backEmpty := empty rows index _ read
      rw [backEmpty] at countAfter beforeAfter readAfter
      refine ⟨countAfter, fun i hi => beforeAfter i (by omega), ?_⟩
      intro i fromStart belowCount row present
      by_cases same : i = index
      · subst i
        rw [beforeAfter index (by omega), rowRead] at present
        cases Library.ok_inj present
      · have distinct : i.val ≠ index.val := fun e => same (UScalar.eq_of_val_eq e)
        exact readAfter i (by omega) belowCount row present
    | present read reset =>
      obtain ⟨_, _, rowRead, mutRead⟩ := agree rows index
      rw [read] at mutRead
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj mutRead
      obtain ⟨sameCount, readWrite⟩ := write rows index _ _ read _
      refine ⟨countAfter.trans sameCount, ?_, ?_⟩
      · intro i before
        rw [beforeAfter i (by omega), readWrite i]
        have distinct : i ≠ index := fun same => by subst i; omega
        simp only [distinct, ↓reduceIte]
      · intro i fromStart belowCount row present
        by_cases same : i = index
        · subst i
          rw [beforeAfter index (by omega), readWrite index, ite_eq_left rfl] at present
          obtain rfl := Option.some.inj (Library.ok_inj present)
          exact ⟨_, rowRead, reset⟩
        · have distinct : i.val ≠ index.val := fun e => same (UScalar.eq_of_val_eq e)
          obtain ⟨rowBefore, presentBefore, resetBefore⟩ :=
            readAfter i (by omega) belowCount row present
          rw [readWrite i, ite_eq_right same] at presentBefore
          exact ⟨rowBefore, presentBefore, resetBefore⟩

theorem reset_rows_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (hRows : Machines.Storage.RowsLawful rowsI)
    {rows rows' : R} {count : Usize}
    (hcnt : rowsI.count rows = ok count)
    (h : memory.reset_rows bR bM eR eM rowsI rows = ok rows') :
    rowsI.count rows' = ok count ∧
    ∀ i : Usize, i.val < count.val →
      ∀ row' : conn.Conn B E, rowsI.row rows' i = ok (some row') →
        ∃ row, rowsI.row rows i = ok (some row) ∧
          conn.Conn.reset_closed_in_place bR bM eR eM row = ok row' := by
  match TcpEffect.reset_rows_effect.mp h with
  | .reset (count_read := read) (fold := fold) =>
    rw [hcnt] at read
    obtain rfl := Library.ok_inj read
    obtain ⟨countAfter, _, updated⟩ := reset_rows_loop_spec hRows rows rows' count 0#usize fold
    exact ⟨countAfter.trans hcnt, fun i hi row present => updated i (Nat.zero_le _) hi row present⟩

/-! ## Main base-case theorem: `tcp_new_inv` -/

variable {M Bf Rn Rw Ow : Type}

structure InitialRowFacts
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : memory.Config) (row' : conn.Conn Bf Rn) : Prop where
  recv_ring : RingWf (bufLaw laws) row'.recv_buffer
  send_ring : RingWf (bufLaw laws) row'.send_buffer
  recv_capacity : config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv_buffer.storage).length
  send_capacity : config.send_bytes.val ≤ ((bufLaw laws).view row'.send_buffer.storage).length
  early_capacity : config.early_runs.val ≤ ((runsLaw laws).view row'.early.rows).length
  sack_capacity : config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length
  flight_wf : PlanningFlightWf (runsLaw laws) row'
  sack_board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row'
  early_runs : TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
    (min row'.recv.edge.val
      (row'.recv.next.val +
        (((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val)))
  state : row'.state = conn.State.Closed
  owes : row'.owes = false
  cold_mask : row'.cold_mask = 0#u8
  now : row'.now = 0#u64
  ack_delay : row'.ack_delay_ms = 0#u64
  timers : row'.timers = conn.Timers.NONE
  reset : row'.reset = conn.Reset.None
  reports : row'.reports = conn.Reports.EMPTY
  default_settings : (row'.challenge = conn.ChallengeLimit.DEFAULT ∧ row'.settings = conn.Settings.DEFAULT)
  keep_alive_ms : row'.keep_alive_ms = seq.FAR
  user_timeout_ms : row'.user_timeout_ms = seq.FAR
  idle : row'.idle = conn.Idle.Off
  cold_mask_sound : ColdMaskSound row'
  receive_shift : tcpShiftFor ((bufLaw laws).view row'.recv_buffer.storage).length = tcpShiftFor config.receive_bytes.val
  receive_span : row'.recv.edge.val - row'.recv.next.val ≤ 1073741824
  keep_alive_at : row'.keep_alive_at = seq.FAR
  user_timeout_at : row'.user_timeout_at = seq.FAR
  tw_at_far : row'.incarnation.tw_at_far = false
  keep_alive_owed : row'.keep_alive_owed = conn.KeepAlive.No
  rtt_config : row'.rtt_config =
    { granularity := 1#u64, initial_rto := 1000#u64,
      minimum := 1000#u64, maximum := some 60000#u64 }
  next_rtt_config : row'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  retrans : row'.retrans = conn.RetransLimits.DEFAULT
  wait_v6 : row'.incarnation.wait_v6 = 0#u64
  /-- No OPEN has numbered the row, and it keeps nothing of a connection. -/
  unnumbered : row'.generation = 0#u64
  empty : row'.recv_buffer.len = 0#usize ∧ row'.recv.fin = false ∧ row'.incarnation.ended = none
  sending : row'.send.fin = conn.Fin.None ∧ row'.send.iss = seq.CYCLE

/-- A row whose buffers fit `config`'s layout (`row_fits_spec`), cleared to
CLOSED in place, is a fresh row of that configuration. -/
theorem initialRowFacts_of_reset
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {config : memory.Config} {lay : memory.Layout} {row row' : conn.Conn Bf Rn}
    (hlay : memory.layout config = ok lay)
    (fits : lay.receive_bytes.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length ∧
      ((bufLaw laws).view row.recv_buffer.storage).length ≤ Usize.max / 2 ∧
      lay.send_bytes.val ≤ ((bufLaw laws).view row.send_buffer.storage).length ∧
      ((bufLaw laws).view row.send_buffer.storage).length ≤ Usize.max / 2 ∧
      lay.early.val ≤ ((runsLaw laws).view row.early.rows).length ∧
      lay.runs.val ≤ ((runsLaw laws).view row.sacked.rows).length ∧
      tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
        tcpShiftFor lay.receive_bytes.val)
    (hres : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row') :
    InitialRowFacts laws config row' := by
  obtain ⟨-, hneed_rx, hneed_tx, hneed_runs, hneed_early, -⟩ := layout_spec hlay
  obtain ⟨hrx_ge, hrx_le, htx_ge, htx_le, he_ge, hs_ge, hsh_eq⟩ := fits
  obtain ⟨hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal,
    hrx_st, hrx_s0, hrx_l0, htx_st, htx_s0, htx_l0,
    he_st, he_l0, hs_st, hs_l0, flightCleared, -, -, hrnext, hredge, hka, hut, hkaa, huta, htwf, hidle, hkao, hrm, hnrc, hret, hwait, hgen, hquiet, hsending, hcms⟩ :=
    reset_closed_in_place_spec _ _ _ _ row row' hres
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal, hka, hut, hidle, hcms,
    by rw [hrx_st, ← hneed_rx]; exact hsh_eq,
    by rw [hrnext, hredge]; omega, hkaa, huta, htwf, hkao, hrm, hnrc, hret, hwait, hgen, ⟨hrx_l0, hquiet⟩,
    hsending⟩
  · refine ⟨by rw [hrx_st]; exact hrx_le, by rw [hrx_l0]; exact Nat.zero_le _,
      fun hp => by rw [hrx_s0]; exact hp, fun _ => ⟨by simp [hrx_s0], by simp [hrx_l0]⟩⟩
  · refine ⟨by rw [htx_st]; exact htx_le, by rw [htx_l0]; exact Nat.zero_le _,
      fun hp => by rw [htx_s0]; exact hp, fun _ => ⟨by simp [htx_s0], by simp [htx_l0]⟩⟩
  · rw [hrx_st, ← hneed_rx]; exact hrx_ge
  · rw [htx_st, ← hneed_tx]; exact htx_ge
  · rw [he_st, ← hneed_early]; exact he_ge
  · rw [hs_st, ← hneed_runs]; exact hs_ge
  · refine ⟨?_, ?_⟩
    · unfold RowFlightWf
      rw [flightCleared]
      exact FlightWf.of_clear (runsLaw laws) row.flight _ _ _ _
    · intro _
      rw [flightCleared]
      exact ⟨rfl, rfl⟩
  · exact ⟨by rw [hs_l0]; exact Nat.zero_le _,
      by rw [hs_l0]; trivial,
      fun _ hx => by rw [hs_l0] at hx; simp [TcpLayerSackInv.boardOf] at hx⟩
  · exact ⟨by rw [he_l0]; exact Nat.zero_le _,
      by rw [he_l0]; trivial,
      fun _ hx => by rw [he_l0] at hx; simp [TcpLayerSackInv.boardOf] at hx⟩

/-- A fresh CLOSED row holds the row clauses of `RowsInv`. -/
theorem InitialRowFacts.rowClauses
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {row : conn.Conn Bf Rn}
    (f : InitialRowFacts laws config row) : TcpLayerTopInv.RowClauses laws config key row where
  cold_mask_sound := f.cold_mask_sound
  live_no_reset := fun _ => f.reset
  live_no_close_report := fun hne => absurd f.state hne
  est_fin_none := fun hest => by rw [f.state] at hest; cases hest
  est_recv_fin := fun hest => by rw [f.state] at hest; cases hest
  closed_fin_none := fun _ => f.sending.1
  iss_lt := by rw [f.sending.2]; have := seq.CYCLE_val; omega
  rx_shift_eq := f.receive_shift
  retrans_limits_wf := by
    rw [f.retrans]
    (rewrite [conn.RetransLimits.DEFAULT_eq]; rewrite [conn.MIN_R2_SYN_MS_eq])
    rfl
  next_rtt_default := f.next_rtt_config
  syn_una_iss_sync := fun hft => by rw [f.state] at hft; exact False.elim hft
  ts_offset_sync := fun hft => by rw [f.state] at hft; exact False.elim hft
  receive_shift_sync := fun hft => by rw [f.state] at hft; exact False.elim hft
  pre_sync_clean := by simp [f.state, f.receive_span]
  send_max_le_buf := fun hft => by rw [f.state] at hft; exact False.elim hft

end TcpLayerTopStart
