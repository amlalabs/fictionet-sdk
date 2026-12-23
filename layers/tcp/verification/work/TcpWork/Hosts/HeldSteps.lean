import TcpWork.Hosts.RowsHeld
import TcpWork.Hosts.ArriveRowWork
import FictionetLayerTcpCounted.Tcp_tick_row_for_take
import FictionetLayerTcpCounted.Tcp_take_predicted_state_ack
import FictionetLayerTcpCounted.seq_clock_at
import FictionetLayerTcpCounted.syn_source_unspecified
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TakePredictedDeclined
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpWork.Hosts.HeldForward
import FictionetLayerTcpCounted.Tcp_take_general_looked
import FictionetLayerTcpCounted.Tcp_take
import FictionetLayerTcpCounted.Tcp_take_predicted
import FictionetLayerTcpCounted.Tcp_take_unfiled
import FictionetLayerTcpCounted.Tcp_step_clock
import FictionetLayerTcpCounted.cookie_Tcp_confirm_cookie
import FictionetLayerTcpCounted.cookie_Tcp_open_cookie_listener
import FictionetLayerTcpCounted.syn_ignored_at

/-! # The host steps of an arrival keep `RowsHeld`

The clock step changes no row; the tick for a take, a declined
header-predicted take and a SYN cookie's confirmation write back a row
that still satisfies `P` (`ArriveRowWork`'s facts), read off each step's effect
lemma. The lemmas take their run first, so a backward search reads the state
off it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}

/-- `RowsHeld.of_row_mut`, its read first. -/
theorem held_row
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t : Rw} {i : Std.Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (h : RowsHeld mem P n t) : P row :=
  h.of_row_mut laws hr

/-- `RowsHeld.write`, its read first. -/
theorem held_write
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t : Rw} {i : Std.Usize} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (h : RowsHeld mem P n t) (hp : P row') :
    RowsHeld mem P n (back (some row')) :=
  h.write laws hr hp

/-- `RowsHeld.vacant`, its read first. -/
theorem held_vacant
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t : Rw} {i : Std.Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back))
    (h : RowsHeld mem P n t) : RowsHeld mem P n (back none) :=
  h.vacant laws hr

/-- `parts`, with `P` of the old row first. -/
theorem ArriveRowWork.parts' (rw : ArriveRowWork mem P F K L) {row row' : conn.Conn Bf Rn}
    (hp : P row) (h1 : row'.recv_buffer = row.recv_buffer)
    (h2 : row'.send_buffer = row.send_buffer) (h3 : row'.early = row.early)
    (h4 : row'.sacked = row.sacked) (h5 : row'.flight = row.flight) : P row' :=
  rw.parts row row' h1 h2 h3 h4 h5 hp

/-- `end_keeps` for the counted twin's run. -/
theorem ArriveRowWork.end_run (rw : ArriveRowWork mem P F K L) {row row' : conn.Conn Bf Rn}
    {c : Nat}
    (h : (conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row).run = ok (row', c))
    (hp : P row) : P row' := by
  have hd := conn.Conn.end_time_wait.down mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row
  unfold Counted.Down at hd
  exact rw.end_keeps row row' hp (hd row' c h)

/-- `accept_keeps` for the counted twin's run. -/
theorem ArriveRowWork.accept_run (rw : ArriveRowWork mem P F K L) {row row' : conn.Conn Bf Rn}
    {mss : Option Std.U16} {window_scale : Option Std.U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends}
    {now : Std.U64} {mtu : Std.U32} {c : Nat}
    (h : (user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row mss window_scale sack_permitted seg ends now
      mtu).run = ok (row', c))
    (hp : P row) : P row' := by
  have hd := user.Conn.accept_syn_with_mtu.down mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row mss window_scale sack_permitted seg ends now mtu
  unfold Counted.Down at hd
  exact rw.accept_keeps _ _ _ _ _ _ _ _ _ hp (hd row' c h)

/-- `seat_keeps` for the counted twin's run. -/
theorem ArriveRowWork.seat_run (rw : ArriveRowWork mem P F K L) {row row' : conn.Conn Bf Rn}
    {iss : Std.U32} {c : Nat}
    (h : (user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row iss).run = ok (row', c))
    (hp : P row) : P row' := by
  have hd := user.Conn.seat_iss.down mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row iss
  unfold Counted.Down at hd
  exact rw.seat_keeps _ _ _ hp (hd row' c h)

/-- The ACK of our SYN with the header's scaled window, taken or not, on a row
satisfying `P`: the row it gives satisfies `P`, and so does any row with that
row's tables. -/
theorem ArriveRowWork.ack_ite_parts (rw : ArriveRowWork mem P F K L) {b : Prop} {d : Decidable b}
    {row x y : conn.Conn Bf Rn} {seg_seq : Std.U32} {window : Std.U16} {shift : Std.U8}
    {ack : Std.U64} {c : Nat}
    (h : (if b then
        (Counted.lift (Std.lift (core.convert.num.FromU64U16.from window))).bind fun wide =>
          (Counted.lift (wide <<< shift)).bind fun offered =>
            arrive.Conn.ack_of_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row seg_seq offered ack
      else C.pure row).run = ok (x, c))
    (hp : P row) (h1 : y.recv_buffer = x.recv_buffer) (h2 : y.send_buffer = x.send_buffer)
    (h3 : y.early = x.early) (h4 : y.sacked = x.sacked) (h5 : y.flight = x.flight) : P y := by
  refine rw.parts' ?_ h1 h2 h3 h4 h5
  split at h
  · obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨offered, _, c, -, h, -⟩ := Counted.run_bind_inv_explicit h
    have hd := arrive.Conn.ack_of_syn.down mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row seg_seq offered ack
    unfold Counted.Down at hd
    exact rw.ack_keeps _ _ _ _ _ hp (hd x c h)
  · obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
    exact hp

/-- The flight of each row of a held table. -/
theorem held_flight
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) {t : Rw} (h : RowsHeld mem P n t) :
    ∀ i row back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back) → row.flight.len.val ≤ F :=
  fun _ _ _ hr => rw.flight_le _ (h.of_row_mut laws hr)

theorem Tcp.step_clock_held {self : Tcp M Bf Rn Rw Ow} {now : Std.U64} {r : Std.U64}
    {s1 : Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.step_clock mem self now).run = ok ((r, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  unfold Tcp.step_clock at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok h; cases hy; exact hh)

theorem Tcp.tick_row_for_take_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {now : Std.U64} {b : Bool} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.tick_row_for_take mem self «at» now).run = ok ((b, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  have hd := Tcp.tick_row_for_take.down mem self «at» now
  unfold Counted.Down at hd
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem self «at» now b s1).mp
    (hd (b, s1) c h) with
  | vacant slot => exact held_vacant laws slot hh
  | live slot run =>
    refine held_write laws slot hh ?_
    have hp := held_row laws slot hh
    unfold TcpLayerTickRowForTake.TickRun at run
    dsimp only at run
    split at run
    · refine rw.tick_keeps _ _ _ ?_ run
      exact rw.parts' hp rfl rfl rfl rfl rfl
    · subst run
      exact rw.parts' hp rfl rfl rfl rfl rfl

/-- A SYN cookie's confirmation opens the listener it names, or changes nothing. -/
theorem cookie.Tcp.confirm_cookie_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {now : Std.U64} {mtu : Std.U32} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (cookie.Tcp.confirm_cookie mem self «at» network decoded seg syns now
      mtu).run = ok (s1, c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  have hd := cookie.Tcp.confirm_cookie.down mem self «at» network decoded seg syns now mtu
  unfold Counted.Down at hd
  cases (TcpEffect.open_cookie_listener_effect mem self «at» network decoded seg syns now
    mtu s1).mp (hd s1 c h) with
  | vacant _ _ _ _ _ _ _ _ slotMut => exact held_vacant laws slotMut hh
  | seated _ _ _ _ _ _ _ _ slotMut acceptSyn _ seatIss _ =>
    refine held_write laws slotMut hh ?_
    have hl := held_row laws slotMut hh
    have ha := rw.accept_keeps _ _ _ _ _ _ _ _ _ hl acceptSyn
    have hs := rw.seat_keeps _ _ _ ?_ seatIss
    rotate_left
    · exact rw.parts' ha rfl rfl rfl rfl rfl
    exact rw.parts' hs rfl rfl rfl rfl rfl
  | _ => exact hh

/-- A declined header-predicted take leaves the count and every row as they were. -/
theorem Tcp.take_predicted_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {bytes : Slice Std.U8} {seq_wire ack_wire w3 w4 : Std.U32}
    {data_offset header_len : Std.Usize}
    {flags : Std.U8} {window : Std.U16} {now : Std.U64} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.take_predicted mem self «at» bytes seq_wire ack_wire w3 w4 data_offset header_len flags
      window now).run = ok ((none, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  have hd := Tcp.take_predicted.down mem self «at» bytes seq_wire ack_wire w3 w4 data_offset
    header_len flags window now
  unfold Counted.Down at hd
  obtain ⟨-, hc, hr⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows mem laws self «at» bytes
    seq_wire ack_wire w3 w4 data_offset header_len flags window now s1 (hd (none, s1) c h)
  refine ⟨hc.trans hh.1, fun j row hj => ?_⟩
  rw [hr j] at hj
  exact hh.2 j row hj

/-! ## Rules for `held_forward` and `held_close`

Each rule names the memory, `P`, `n` and the laws first, so a proof states it
with `@rule_… _ _ _ _ _ mem P n …`; its first premise is a run or a read. -/

theorem rule_row (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop) (n : Std.Usize)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ {t : Rw} {i : Std.Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (some row, back) →
      RowsHeld mem P n t → P row :=
  fun hr h => held_row laws hr h

theorem rule_vacant (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (n : Std.Usize)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ {t : Rw} {i : Std.Usize} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back) →
      RowsHeld mem P n t → RowsHeld mem P n (back none) :=
  fun hr h => held_vacant laws hr h

theorem rule_clock (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (n : Std.Usize) :
    ∀ {self : Tcp M Bf Rn Rw Ow} {now r : Std.U64} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat},
      (Tcp.step_clock mem self now).run = ok ((r, s1), c) →
      RowsHeld mem P n self.rows → RowsHeld mem P n s1.rows :=
  fun h hh => Tcp.step_clock_held h hh

theorem rule_tick (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (n : Std.Usize) (F K L : Nat)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) :
    ∀ {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64} {b : Bool}
      {s1 : Tcp M Bf Rn Rw Ow} {c : Nat},
      (Tcp.tick_row_for_take mem self «at» now).run = ok ((b, s1), c) →
      RowsHeld mem P n self.rows → RowsHeld mem P n s1.rows :=
  fun h hh => Tcp.tick_row_for_take_held laws rw h hh

theorem rule_confirm (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (n : Std.Usize) (F K L : Nat)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) :
    ∀ {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {network : fictionet_proto_tcp.segment.Network}
      {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
      {now : Std.U64} {mtu : Std.U32} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat},
      (cookie.Tcp.confirm_cookie mem self «at» network decoded seg syns now mtu).run =
        ok (s1, c) →
      RowsHeld mem P n self.rows → RowsHeld mem P n s1.rows :=
  fun h hh => cookie.Tcp.confirm_cookie_held laws rw h hh

theorem rule_predicted (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (n : Std.Usize)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {bytes : Slice Std.U8}
      {seq_wire ack_wire w3 w4 : Std.U32} {data_offset header_len : Std.Usize} {flags : Std.U8}
      {window : Std.U16} {now : Std.U64} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat},
      (Tcp.take_predicted mem self «at» bytes seq_wire ack_wire w3 w4 data_offset header_len flags
        window now).run = ok ((none, s1), c) →
      RowsHeld mem P n self.rows → RowsHeld mem P n s1.rows :=
  fun h hh => Tcp.take_predicted_held laws h hh

theorem rule_end (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop) (F K L : Nat)
    (rw : ArriveRowWork mem P F K L) :
    ∀ {row row' : conn.Conn Bf Rn} {c : Nat},
      (conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row).run = ok (row', c) → P row → P row' :=
  fun h hp => rw.end_run h hp

theorem rule_accept (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop) (F K L : Nat)
    (rw : ArriveRowWork mem P F K L) :
    ∀ {row row' : conn.Conn Bf Rn} {mss : Option Std.U16} {window_scale : Option Std.U8}
      {sack_permitted : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
      {ends : conn.Ends} {now : Std.U64} {mtu : Std.U32} {c : Nat},
      (user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row mss window_scale sack_permitted seg ends now
        mtu).run = ok (row', c) → P row → P row' :=
  fun h hp => rw.accept_run h hp

theorem rule_seat (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop) (F K L : Nat)
    (rw : ArriveRowWork mem P F K L) :
    ∀ {row row' : conn.Conn Bf Rn} {iss : Std.U32} {c : Nat},
      (user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row iss).run = ok (row', c) → P row → P row' :=
  fun h hp => rw.seat_run h hp

/-- A row read at `i`, ended in TIME-WAIT and written back there. -/
theorem rule_write_end (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (n : Std.Usize) (F K L : Nat)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K L) :
    ∀ {t : Rw} {i : Std.Usize} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {c : Nat},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (some row, back) →
      (conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row).run = ok (row', c) →
      RowsHeld mem P n t → RowsHeld mem P n (back (some row')) :=
  fun hr h hh => held_write laws hr hh (rw.end_run h (held_row laws hr hh))

/-- A row with its incarnation replaced keeps `P`. -/
theorem ArriveRowWork.parts_inc (rw : ArriveRowWork mem P F K L) {row : conn.Conn Bf Rn}
    {x : conn.Incarnation} (hp : P row) : P { row with incarnation := x } :=
  rw.parts' hp rfl rfl rfl rfl rfl

/-- A row with its clock replaced keeps `P`. -/
theorem ArriveRowWork.parts_now (rw : ArriveRowWork mem P F K L) {row : conn.Conn Bf Rn}
    {y : Std.U64} (hp : P row) : P { row with now := y } :=
  rw.parts' hp rfl rfl rfl rfl rfl

/-- A row with its incarnation and clock replaced keeps `P`. -/
theorem ArriveRowWork.parts_inc_now (rw : ArriveRowWork mem P F K L) {row : conn.Conn Bf Rn}
    {x : conn.Incarnation} {y : Std.U64} (hp : P row) :
    P { row with incarnation := x, now := y } :=
  rw.parts' hp rfl rfl rfl rfl rfl

/-- A premise a host bound leaves, after `held_forward`: a hypothesis, the
count of a held table, or `P` of a row rebuilt from one that has it. -/
macro "held_close" rw:term:max : tactic => `(tactic| first
  | assumption
  | (apply RowsHeld.count; assumption)
  | (apply ArriveRowWork.parts_inc $rw; assumption)
  | (apply ArriveRowWork.parts_now $rw; assumption)
  | (apply ArriveRowWork.parts_inc_now $rw; assumption)
  | (refine held_flight ?_ $rw ?_ <;> assumption))

end fictionet_layer_tcp.Counted
