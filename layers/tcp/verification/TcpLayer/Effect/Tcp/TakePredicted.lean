import FictionetLayerTcp.Groups.Tcp_take_predicted_state_ack
import FictionetLayerTcp.Groups.Tcp_take_predicted

/-! # The translated take_predicted equation -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The definitional equation of the translated call. -/
theorem Tcp.take_predicted_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  («at» : Std.Usize) (bytes : Slice Std.U8) (seq_wire : Std.U32)
  (ack_wire : Std.U32) (w3 : Std.U32) (w4 : Std.U32) (data_offset : Std.Usize)
  (header_len : Std.Usize) (flags : Std.U8) (window : Std.U16) (now : Std.U64)
  :

  fictionet_layer_tcp.Tcp.take_predicted memoryMemoryInst self «at» bytes seq_wire ack_wire w3 w4 data_offset header_len flags window now =
    ((do
      let (o, row_mut_back) ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          self.rows «at»
      match o with
      | none => let t := row_mut_back none
                ok (none, { self with rows := t })
      | some row =>
        let i := Slice.len bytes
        let (s, b) ←
          match row.incarnation.state with
          | conn.State.Closed => ok (conn.State.Closed, false)
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, true)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)
        let i1 ← seq.wire row.incarnation.recv.next
        let (f, b1) ←
          match row.incarnation.send.fin with
          | conn.Fin.None => ok (conn.Fin.None, true)
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (row.incarnation.send.fin, false)
        let (i2, b2) ←
          match row.incarnation.idle with
          | conn.Idle.Off => ok (conn.Idle.Off, true)
          | conn.Idle.On => ok (conn.Idle.On, false)
        let b3 ← seq.reached row.incarnation.timers.wake now
        if (((((((((i <= row.incarnation.tx_max_len) && b) && (seq_wire = i1)) &&
          (row.early.len = 0#usize)) && b1) && b2) &&
          (row.incarnation.last_keep_alive = seq.FAR)) &&
          (row.incarnation.send.window > 0#u64)) && (window > 0#u16)) && (¬ b3)
        then
          let (a, opt_ok, opt_sum, stamps) ←
            if data_offset = 8#usize
            then
              do
              let o0 ← be32 bytes 20#usize
              let o1 ← be32 bytes 24#usize
              let o2 ← be32 bytes 28#usize
              let i3 ← lift (core.convert.num.FromU64U32.from o0)
              let i4 ← lift (core.convert.num.FromU64U32.from o1)
              let i5 ← i3 + i4
              let i6 ← lift (core.convert.num.FromU64U32.from o2)
              let sum ← i5 + i6
              let (ok_ts, ts) ←
                if o0 = 16844810#u32
                then ok (true, some (o1, o2))
                else
                  do
                  let i7 ← o0 >>> 16#i32
                  let i8 ← lift (UScalar.cast .U16 o2)
                  if (i7 = 2058#u32) && (i8 = 0#u16)
                  then
                    let i9 ← o0 <<< 16#i32
                    let i10 ← o1 >>> 16#i32
                    let i11 ← lift (i9 ||| i10)
                    let i12 ← o1 <<< 16#i32
                    let i13 ← o2 >>> 16#i32
                    let i14 ← lift (i12 ||| i13)
                    ok (true, some (i11, i14))
                  else ok (false, none)
              let b4 ←
                arrive.Conn.paws_rejects_fields
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  {
                    row
                      with
                      incarnation :=
                        {
                          row.incarnation
                            with
                            state := s,
                            idle := i2,
                            send := { row.incarnation.send with fin := f }
                        }
                  } flags ts
              let (b5, i7, o3) ←
                if ok_ts
                then
                  do
                  let b6 ← if b4
                             then ok false
                             else ok true
                  ok (b6, sum, ts)
                else ok (false, sum, ts)
              ok (row.incarnation.agreed, b5, i7, o3)
            else
              do
              let (s1, b4) ←
                match row.incarnation.agreed.stamps with
                | conn.Stamps.Off => ok (conn.Stamps.Off, true)
                | conn.Stamps.On => ok (conn.Stamps.On, false)
              ok ({ row.incarnation.agreed with stamps := s1 }, b4, 0#u64, none)
          if opt_ok
          then
            let i3 := Slice.len bytes
            let i4 ← lift (UScalar.cast .U64 i3)
            let i5 ← row.incarnation.tx_base_sum + i4
            let i6 ← lift (core.convert.num.FromU64U32.from seq_wire)
            let i7 ← i5 + i6
            let i8 ← lift (core.convert.num.FromU64U32.from ack_wire)
            let i9 ← i7 + i8
            let i10 ← lift (core.convert.num.FromU64U32.from w3)
            let i11 ← i9 + i10
            let i12 ← lift (core.convert.num.FromU64U32.from w4)
            let i13 ← i11 + i12
            let hdr_total ← i13 + opt_sum
            let i14 := Slice.len bytes
            let text ← i14 - header_len
            if text > 0#usize
            then
              let text64 ← lift (UScalar.cast .U64 text)
              let i15 ← seq.wire row.incarnation.send.una
              let i16 ←
                conn.Conn.receive_window
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  {
                    row
                      with
                      incarnation :=
                        {
                          row.incarnation
                            with
                            state := s,
                            idle := i2,
                            agreed := a,
                            send := { row.incarnation.send with fin := f }
                        }
                  }
              let i17 ←
                conn.Conn.room
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  {
                    row
                      with
                      incarnation :=
                        {
                          row.incarnation
                            with
                            state := s,
                            idle := i2,
                            agreed := a,
                            send := { row.incarnation.send with fin := f }
                        }
                  }
              let i18 ← row.incarnation.recv.next >>> 61#i32
              if ((((ack_wire = i15) && (row.incarnation.send.una <=
                row.incarnation.send.max)) && (text64 <= i16)) && (text64 <= i17))
                && (i18 = 0#u64)
              then
                let sum ← fictionet_codec.checksum.Internet.of_total hdr_total
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
                    { start := header_len }
                let (r, sum1) ←
                  ring.Ring.copy_into_free
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    row.recv_buffer sum s1
                let i19 ← fictionet_codec.checksum.Internet.value sum1
                if i19 != 0#u16
                then
                  let t :=
                    row_mut_back (some
                      {
                        row
                          with
                          incarnation :=
                            {
                              row.incarnation
                                with
                                state := s,
                                idle := i2,
                                agreed := a,
                                send := { row.incarnation.send with fin := f }
                            },
                          recv_buffer := r
                      })
                  ok (some Arrived.Dropped, { self with rows := t })
                else
                  let i20 ← if now > row.now
                              then ok now
                              else ok row.now
                  let i21 ← lift (core.convert.num.FromU64U16.from window)
                  let offered ← i21 <<< a.send_shift
                  let i22 ←
                    if offered > row.incarnation.send.max_window
                    then ok offered
                    else ok row.incarnation.send.max_window
                  let row2 ←
                    arrive.Conn.update_window_scaled
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                      {
                        row
                          with
                          incarnation :=
                            {
                              row.incarnation
                                with
                                state := s,
                                idle := i2,
                                has_rx_ack_window := true,
                                last_rx_ack_window := window,
                                agreed := a,
                                send :=
                                  {
                                    row.incarnation.send
                                      with
                                      max_window := i22, fin := f
                                  }
                            },
                          recovery_exit := none,
                          now := i20,
                          recv_buffer := r
                      } row.incarnation.recv.next row.incarnation.send.una offered
                  let (s2, b4) ←
                    match row2.incarnation.agreed.stamps with
                    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
                    | conn.Stamps.On => ok (conn.Stamps.On, true)
                  let (i23, r1, rc) ←
                    if b4
                    then
                      match stamps with
                      | none =>
                        ok (row2.incarnation.ts_recent, row2.incarnation.recv,
                          row2.incarnation.recv_cold)
                      | some p =>
                        do
                        let (value, _) := p
                        let (i24, rc1) ←
                          if row2.incarnation.recv.next <=
                            row2.incarnation.last_ack_sent
                          then
                            do
                            let b5 ← seq.le32 row2.incarnation.ts_recent value
                            let (i25, i26) ←
                              if b5
                              then ok (value, row2.now)
                              else
                                do
                                let i27 ←
                                  seq.sub0 row2.now
                                    row2.incarnation.recv_cold.ts_recent_at
                                let i28 ← arrive.TS_IDLE_LIMIT_MS
                                if i27 > i28
                                then ok (value, row2.now)
                                else
                                  ok (row2.incarnation.ts_recent,
                                    row2.incarnation.recv_cold.ts_recent_at)
                            ok (i25,
                              { row2.incarnation.recv_cold with ts_recent_at := i26
                              })
                          else
                            ok (row2.incarnation.ts_recent,
                              row2.incarnation.recv_cold)
                        ok (i24, row2.incarnation.recv, rc1)
                    else
                      ok (row2.incarnation.ts_recent, row2.incarnation.recv,
                        row2.incarnation.recv_cold)
                  let i24 ← row2.recv_buffer.len + text
                  let i25 ← r1.next + text64
                  let row3 ←
                    arrive.Conn.text_taken
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                      {
                        row2
                          with
                          incarnation :=
                            {
                              row2.incarnation
                                with
                                ts_recent := i23,
                                agreed :=
                                  { row2.incarnation.agreed with stamps := s2 },
                                recv := { r1 with next := i25 },
                                recv_cold := rc
                            },
                          changed := true,
                          recv_buffer := { row2.recv_buffer with len := i24 }
                      }
                  if row3.incarnation.ack_owed
                  then
                    let t := row_mut_back (some { row3 with owes := true })
                    ok (some (Arrived.Row «at»), { self with rows := t })
                  else
                    let i26 ←
                      conn.Conn.unsent
                        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row3
                    let (r2, b5) ←
                      match row3.incarnation.resend with
                      | conn.Resend.No => ok (conn.Resend.No, true)
                      | conn.Resend.First => ok (conn.Resend.First, false)
                      | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                    let (ka, b6) ←
                      match row3.incarnation.keep_alive_owed with
                      | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                      | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                    if (((i26 > 0#u64) || (¬ b5)) || b6) ||
                      (row3.incarnation.send.next = row3.incarnation.send.iss)
                    then
                      let t :=
                        row_mut_back (some
                          {
                            row3
                              with
                              incarnation :=
                                {
                                  row3.incarnation
                                    with
                                    resend := r2, keep_alive_owed := ka
                                },
                              owes := true
                          })
                      ok (some (Arrived.Row «at»), { self with rows := t })
                    else
                      let t :=
                        row_mut_back (some
                          {
                            row3
                              with
                              incarnation :=
                                {
                                  row3.incarnation
                                    with
                                    resend := r2, keep_alive_owed := ka
                                }
                          })
                      ok (some (Arrived.Row «at»), { self with rows := t })
              else
                let t :=
                  row_mut_back (some
                    {
                      row
                        with
                        incarnation :=
                          {
                            row.incarnation
                              with
                              state := s,
                              idle := i2,
                              agreed := a,
                              send := { row.incarnation.send with fin := f }
                          }
                    })
                ok (none, { self with rows := t })
            else
              let ack ← seq.lift_seq row.incarnation.send.una ack_wire
              if (row.incarnation.send.una < ack) && (ack <=
                row.incarnation.send.max)
              then
                let i15 ← fictionet_codec.checksum.Internet.of_total hdr_total
                let i16 ← fictionet_codec.checksum.Internet.value i15
                if i16 != 0#u16
                then
                  let t :=
                    row_mut_back (some
                      {
                        row
                          with
                          incarnation :=
                            {
                              row.incarnation
                                with
                                state := s,
                                idle := i2,
                                agreed := a,
                                send := { row.incarnation.send with fin := f }
                            }
                      })
                  ok (some Arrived.Dropped, { self with rows := t })
                else
                  let i17 ← if now > row.now
                              then ok now
                              else ok row.now
                  let i18 ← lift (core.convert.num.FromU64U16.from window)
                  let offered ← i18 <<< a.send_shift
                  let i19 ←
                    if offered > row.incarnation.send.max_window
                    then ok offered
                    else ok row.incarnation.send.max_window
                  let row1 ←
                    arrive.Conn.advance_una
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                      {
                        row
                          with
                          incarnation :=
                            {
                              row.incarnation
                                with
                                state := s,
                                idle := i2,
                                has_rx_ack_window := true,
                                last_rx_ack_window := window,
                                agreed := a,
                                send :=
                                  {
                                    row.incarnation.send
                                      with
                                      max_window := i19, fin := f
                                  }
                            },
                          now := i17
                      } ack stamps
                  let row2 ←
                    arrive.Conn.take_window
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row1
                      row1.incarnation.recv.next row.incarnation.send.una ack
                      offered
                  let (s1, b4) ←
                    match row2.incarnation.agreed.stamps with
                    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
                    | conn.Stamps.On => ok (conn.Stamps.On, true)
                  let (i20, r, rc) ←
                    if b4
                    then
                      match stamps with
                      | none =>
                        ok (row2.incarnation.ts_recent, row2.incarnation.recv,
                          row2.incarnation.recv_cold)
                      | some p =>
                        do
                        let (value, _) := p
                        let (i21, rc1) ←
                          if row2.incarnation.recv.next <=
                            row2.incarnation.last_ack_sent
                          then
                            do
                            let b5 ← seq.le32 row2.incarnation.ts_recent value
                            let (i22, i23) ←
                              if b5
                              then ok (value, row2.now)
                              else
                                do
                                let i24 ←
                                  seq.sub0 row2.now
                                    row2.incarnation.recv_cold.ts_recent_at
                                let i25 ← arrive.TS_IDLE_LIMIT_MS
                                if i24 > i25
                                then ok (value, row2.now)
                                else
                                  ok (row2.incarnation.ts_recent,
                                    row2.incarnation.recv_cold.ts_recent_at)
                            ok (i22,
                              { row2.incarnation.recv_cold with ts_recent_at := i23
                              })
                          else
                            ok (row2.incarnation.ts_recent,
                              row2.incarnation.recv_cold)
                        ok (i21, row2.incarnation.recv, rc1)
                    else
                      ok (row2.incarnation.ts_recent, row2.incarnation.recv,
                        row2.incarnation.recv_cold)
                  let i21 ←
                    conn.Conn.unsent
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                      {
                        row2
                          with
                          incarnation :=
                            {
                              row2.incarnation
                                with
                                ts_recent := i20,
                                agreed :=
                                  { row2.incarnation.agreed with stamps := s1 },
                                recv := r,
                                recv_cold := rc
                            }
                      }
                  let (r1, b5) ←
                    match row2.incarnation.resend with
                    | conn.Resend.No => ok (conn.Resend.No, true)
                    | conn.Resend.First => ok (conn.Resend.First, false)
                    | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                  let (ka, b6) ←
                    match row2.incarnation.keep_alive_owed with
                    | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                    | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                  if (((row2.incarnation.ack_owed || (i21 > 0#u64)) || (¬ b5)) ||
                    b6) || (row2.incarnation.send.next = row2.incarnation.send.iss)
                  then
                    let t :=
                      row_mut_back (some
                        {
                          row2
                            with
                            incarnation :=
                              {
                                row2.incarnation
                                  with
                                  resend := r1,
                                  keep_alive_owed := ka,
                                  ts_recent := i20,
                                  agreed :=
                                    { row2.incarnation.agreed with stamps := s1 },
                                  recv := r,
                                  recv_cold := rc
                              },
                            owes := true
                        })
                    ok (some (Arrived.Row «at»), { self with rows := t })
                  else
                    let t :=
                      row_mut_back (some
                        {
                          row2
                            with
                            incarnation :=
                              {
                                row2.incarnation
                                  with
                                  resend := r1,
                                  keep_alive_owed := ka,
                                  ts_recent := i20,
                                  agreed :=
                                    { row2.incarnation.agreed with stamps := s1 },
                                  recv := r,
                                  recv_cold := rc
                              }
                        })
                    ok (some (Arrived.Row «at»), { self with rows := t })
              else
                let t :=
                  row_mut_back (some
                    {
                      row
                        with
                        incarnation :=
                          {
                            row.incarnation
                              with
                              state := s,
                              idle := i2,
                              agreed := a,
                              send := { row.incarnation.send with fin := f }
                          }
                    })
                ok (none, { self with rows := t })
          else
            let t :=
              row_mut_back (some
                {
                  row
                    with
                    incarnation :=
                      {
                        row.incarnation
                          with
                          state := s,
                          idle := i2,
                          agreed := a,
                          send := { row.incarnation.send with fin := f }
                      }
                })
            ok (none, { self with rows := t })
        else
          let b4 ←
            match s with
            | conn.State.Closed => ok false
            | conn.State.Listen => ok false
            | conn.State.SynSent => ok false
            | conn.State.SynReceived => ok true
            | conn.State.Established => ok false
            | conn.State.FinWait1 => ok true
            | conn.State.FinWait2 => ok false
            | conn.State.CloseWait => ok true
            | conn.State.Closing => ok true
            | conn.State.LastAck => ok true
            | conn.State.TimeWait => ok false
          if b4
          then
            let t :=
              row_mut_back (some
                {
                  row
                    with
                    incarnation :=
                      {
                        row.incarnation
                          with
                          state := s,
                          idle := i2,
                          send := { row.incarnation.send with fin := f }
                      }
                })
            Tcp.take_predicted_state_ack memoryMemoryInst { self with rows := t } «at»
              bytes now
          else
            let t :=
              row_mut_back (some
                {
                  row
                    with
                    incarnation :=
                      {
                        row.incarnation
                          with
                          state := s,
                          idle := i2,
                          send := { row.incarnation.send with fin := f }
                      }
                })
            ok (none, { self with rows := t })
    ) : Result ((Option Arrived) × (Tcp M Clause0_Buffer Clause0_Runs
    Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
