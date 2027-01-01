import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Ring.Reset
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
import TcpLayer.Lemmas.Start.RowPlaces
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
* Per-function thin `*_spec` lemmas for `memory.MAX_HALF`,
  `memory.buffers_fit`, `conn.Conn.reset_closed_in_place`, `memory.reset_rows`,
  and `Tcp.new`.
* `tcp_new_inv`: for EVERY configuration `config`, arenas `arenas`, and ISN key
  `key` accepted by `Tcp.new mem config arenas key = ok (some s₀)`, under ONLY
  the laws of the memory (`TcpStorageLaws`), `TcpTopRel` holds
  at `(s₀, [], [])`.
-/

/-! ## Per-function thin `*_spec` lemmas -/

theorem max_half_spec {m : Usize} (h : memory.MAX_HALF = ok m) :
    m.val = Usize.max / 2 := by
  rw [TcpEffect.max_half_eq] at h
  obtain rfl := Library.ok_inj h
  exact TcpEffect.maxHalf_val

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

/-- What `memory.buffers_fit` checks: no buffer of a row is longer than `MAX_HALF`. -/
theorem buffers_fit_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (lwB : PoolProofs.Lawful bR bM) {rows : R} {count : Usize}
    (hcnt : rowsI.count rows = ok count)
    (h : memory.buffers_fit bR bM eR eM rowsI rows = ok true) :
    ∀ i : Usize, i.val < count.val →
      ∀ row : conn.Conn B E, rowsI.row rows i = ok (some row) →
        (lwB.view row.recv_buffer.storage).length ≤ Usize.max / 2 ∧
        (lwB.view row.send_buffer.storage).length ≤ Usize.max / 2 := by
  match TcpEffect.buffers_fit_effect.mp h with
  | .checked (count_read := read) (scan := scan) =>
    rw [hcnt] at read
    obtain rfl := Library.ok_inj read
    cases scan with
    | hit _ _ _ refused => cases refused
    | none all =>
      intro i below row present
      match all i (Nat.zero_le _) below with
      | .fitting (read := read) (fits := fits) =>
        rw [present] at read
        obtain rfl := Option.some.inj (Library.ok_inj read)
        obtain ⟨receive, send, answer⟩ := (TcpEffect.row_fits_effect bR bM eR eM row true).mp fits
        cases Library.ok_inj ((lwB.as_ref _).symm.trans receive)
        cases Library.ok_inj ((lwB.as_ref _).symm.trans send)
        obtain ⟨receive, send⟩ := answer.mp rfl
        rw [← Slice.len_val, ← Slice.len_val, ← TcpEffect.maxHalf_val]
        exact ⟨receive, send⟩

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
    row'.incarnation.wait_v6 = 0#u128 ∧
    row'.generation = 0#u64 ∧
    (row'.recv.fin = false ∧ row'.incarnation.ended = none) ∧
    (row'.send.fin = conn.Fin.None ∧ row'.send.iss = seq.CYCLE ∧ row'.send_cold.iw_sent = 0#u64) ∧
    ColdMaskSound row' ∧
    (∀ octets, bR.as_ref row.recv_buffer.storage = ok octets → row'.recv_buffer.size = Slice.len octets) ∧
    (∀ octets, bR.as_ref row.send_buffer.storage = ok octets → row'.send_buffer.size = Slice.len octets) := by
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
  obtain ⟨sendOctets, sendRead, rfl⟩ := TcpEffect.ring_reset_run sendRun
  obtain ⟨recvOctets, recvRead, rfl⟩ := TcpEffect.ring_reset_run receiveRun
  rw [TcpEffect.runs_clear_eq] at earlyRun sackRun
  rw [TcpEffect.flight_clear_eq] at flightRun
  obtain rfl := ok_inj earlyRun
  obtain rfl := ok_inj sackRun
  obtain rfl := ok_inj flightRun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    ⟨by simp only [conn.Conn.recv, conn.Receiving.EMPTY_eq], rfl⟩,
    ⟨by simp only [conn.Conn.send, conn.Sending.EMPTY_eq],
      by simp only [conn.Conn.send, conn.Sending.EMPTY_eq],
      by simp only [conn.Conn.send_cold, conn.SendCold.EMPTY_eq]⟩, ?_,
    fun _ read => by cases ok_inj (recvRead.symm.trans read); rfl,
    fun _ read => by cases ok_inj (sendRead.symm.trans read); rfl⟩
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
    (config : RowPlaces) (row' : conn.Conn Bf Rn) : Prop where
  recv_ring : RingWf (bufLaw laws) row'.recv_buffer
  send_ring : RingWf (bufLaw laws) row'.send_buffer
  recv_capacity : row'.recv_buffer.size.val = config.receive_bytes.val
  send_capacity : row'.send_buffer.size.val = config.send_bytes.val
  early_capacity : ((runsLaw laws).view row'.early.rows).length = config.early_runs.val
  sack_capacity : ((runsLaw laws).view row'.sacked.rows).length = config.runs.val
  flight_wf : PlanningFlightWf (runsLaw laws) row'
  sack_board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row'
  early_runs : TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
    (min row'.recv.edge.val
      (row'.recv.next.val +
        (row'.recv_buffer.size.val - row'.recv_buffer.len.val)))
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
  receive_shift : tcpShiftFor row'.recv_buffer.size.val = tcpShiftFor config.receive_bytes.val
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
  wait_v6 : row'.incarnation.wait_v6 = 0#u128
  /-- No OPEN has numbered the row, and it keeps nothing of a connection. -/
  unnumbered : row'.generation = 0#u64
  empty : row'.recv_buffer.len = 0#usize ∧ row'.recv.fin = false ∧ row'.incarnation.ended = none
  no_text : row'.send_buffer.len = 0#usize
  sending : row'.send.fin = conn.Fin.None ∧ row'.send.iss = seq.CYCLE ∧ row'.send_cold.iw_sent = 0#u64

theorem InitialRowFacts.places {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces}
    {row : conn.Conn Bf Rn} (fresh : InitialRowFacts laws config row) : placesOf laws row = config :=
  placesOf_of_rings fresh.recv_ring fresh.send_ring fresh.recv_capacity fresh.send_capacity fresh.early_capacity
    fresh.sack_capacity

/-- A row with buffers no longer than `MAX_HALF`, cleared to CLOSED in place, is a fresh row with the memory it had. -/
theorem initialRowFacts_of_reset
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    (fits : BuffersFit (placesOf laws row))
    (hres : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row') :
    InitialRowFacts laws (placesOf laws row) row' := by
  obtain ⟨hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal,
    hrx_st, hrx_s0, hrx_l0, htx_st, htx_s0, htx_l0,
    he_st, he_l0, hs_st, hs_l0, flightCleared, -, -, hrnext, hredge, hka, hut, hkaa, huta, htwf, hidle, hkao, hrm, hnrc, hret, hwait, hgen, hquiet, hsending, hcms, receiveSize, sendSize⟩ :=
    reset_closed_in_place_spec _ _ _ _ row row' hres
  replace receiveSize := receiveSize _ ((bufLaw laws).as_ref _)
  replace sendSize := sendSize _ ((bufLaw laws).as_ref _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal, hka, hut, hidle, hcms,
    by rw [receiveSize, placesOf],
    by rw [hrnext, hredge]; omega, hkaa, huta, htwf, hkao, hrm, hnrc, hret, hwait, hgen, ⟨hrx_l0, hquiet⟩,
    htx_l0, hsending⟩
  · refine ⟨⟨by rw [receiveSize]; exact fits.1, by rw [hrx_l0]; exact Nat.zero_le _,
      fun hp => by rw [hrx_s0]; exact hp, fun _ => ⟨by simp [hrx_s0], by simp [hrx_l0]⟩⟩,
      by rw [hrx_st, receiveSize, Slice.len_val]⟩
  · refine ⟨⟨by rw [sendSize]; exact fits.2, by rw [htx_l0]; exact Nat.zero_le _,
      fun hp => by rw [htx_s0]; exact hp, fun _ => ⟨by simp [htx_s0], by simp [htx_l0]⟩⟩,
      by rw [htx_st, sendSize, Slice.len_val]⟩
  · rw [receiveSize, placesOf]
  · rw [sendSize, placesOf]
  · rw [he_st, placesOf, Slice.len_val]
  · rw [hs_st, placesOf, Slice.len_val]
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
    {config : RowPlaces} {key : Std.Array U8 32#usize} {row : conn.Conn Bf Rn}
    (f : InitialRowFacts laws config row) : TcpLayerTopInv.RowClauses laws config key row where
  cold_mask_sound := f.cold_mask_sound
  live_no_reset := fun _ => f.reset
  live_no_close_report := fun hne => absurd f.state hne
  est_fin_none := fun hest => by rw [f.state] at hest; cases hest
  est_recv_fin := fun hest => by rw [f.state] at hest; cases hest
  closed_fin_none := fun _ => f.sending.1
  iss_lt := by rw [f.sending.2.1]; have := seq.CYCLE_val; omega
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
