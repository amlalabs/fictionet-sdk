import FictionetLayerTcp.Groups.Tcp_tick_row_for_take

/-! # `Tcp::take_unmarked_with_mtu`, the one place proofs read it

The fast path for a segment without the CE mark: an in-order ACK or text
segment for an established row is taken in place; anything else goes to
`take_general` (route MTU `mtu = 0`) or `take_general_with_mtu`.

`Tcp.take_unmarked_with_mtu_eq` states the call as the translation writes
it. It is the only proof that unfolds
`fictionet_layer_tcp.Tcp.take_unmarked_with_mtu`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::take_unmarked_with_mtu` as the translation writes it. -/
theorem Tcp.take_unmarked_with_mtu_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns) (now : Std.U64) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.take_unmarked_with_mtu memoryMemoryInst self network bytes syns now mtu =
      ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      let i := Slice.len bytes
      if i >= 20#usize
      then
        let w0 ← be32 bytes 0#usize
        let i1 ← w0 >>> 16#i32
        let source_port ← lift (UScalar.cast .U16 i1)
        let i2 ← lift (w0 &&& 65535#u32)
        let destination_port ← lift (UScalar.cast .U16 i2)
        let seq_wire ← be32 bytes 4#usize
        let ack_wire ← be32 bytes 8#usize
        let w3 ← be32 bytes 12#usize
        let i3 ← w3 >>> 28#i32
        let data_offset ← lift (UScalar.cast .Usize i3)
        let i4 ← w3 >>> 16#i32
        let i5 ← lift (i4 &&& 255#u32)
        let flags ← lift (UScalar.cast .U8 i5)
        let i6 ← lift (w3 &&& 65535#u32)
        let window ← lift (UScalar.cast .U16 i6)
        let w4 ← be32 bytes 16#usize
        let header_len ← data_offset * 4#usize
        let i7 := Slice.len bytes
        let i8 ← lift (arrive.SYN ||| arrive.RST)
        let i9 ← lift (i8 ||| arrive.FIN)
        let i10 ← lift (i9 ||| arrive.URG)
        let i11 ← lift (i10 ||| arrive.ECE)
        let i12 ← lift (i11 ||| arrive.CWR)
        let i13 ← lift (i12 ||| arrive.ACK)
        let i14 ← lift (flags &&& i13)
        if (((data_offset = 5#usize) || (data_offset = 8#usize)) && (header_len <=
          i7)) && (i14 = arrive.ACK)
        then
          let o ←
            Tcp.find_for memoryMemoryInst self1 network source_port
              destination_port
          match o with
          | none =>
            if mtu = 0#u32
            then
              Tcp.take_general memoryMemoryInst self1 network bytes syns false now1
            else
              Tcp.take_general_with_mtu memoryMemoryInst self1 network bytes syns
                false now1 mtu
          | some «at» =>
            let (o1, row_mut_back) ←
              memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                self1.rows «at»
            match o1 with
            | none =>
              if mtu = 0#u32
              then
                let t := row_mut_back none
                Tcp.take_general memoryMemoryInst { self1 with rows := t } network
                  bytes syns false now1
              else
                let t := row_mut_back none
                Tcp.take_general_with_mtu memoryMemoryInst { self1 with rows := t }
                  network bytes syns false now1 mtu
            | some row =>
              let i15 := Slice.len bytes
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
              let i16 ← seq.wire row.incarnation.recv.next
              let (f, b1) ←
                match row.incarnation.send.fin with
                | conn.Fin.None => ok (conn.Fin.None, true)
                | conn.Fin.Queued => ok (conn.Fin.Queued, false)
                | conn.Fin.Sent _ => ok (row.incarnation.send.fin, false)
              let (i17, b2) ←
                match row.incarnation.idle with
                | conn.Idle.Off => ok (conn.Idle.Off, true)
                | conn.Idle.On => ok (conn.Idle.On, false)
              let b3 ← seq.reached row.incarnation.timers.wake now1
              if (((((((((i15 <= row.incarnation.tx_max_len) && b) && (seq_wire =
                i16)) && (row.early.len = 0#usize)) && b1) && b2) &&
                (row.incarnation.last_keep_alive = seq.FAR)) &&
                (row.incarnation.send.window > 0#u64)) && (window > 0#u16)) && (¬
                b3)
              then
                let (a, opt_ok, opt_sum, stamps) ←
                  if data_offset = 8#usize
                  then
                    do
                    let o0 ← be32 bytes 20#usize
                    let o11 ← be32 bytes 24#usize
                    let o2 ← be32 bytes 28#usize
                    let i18 ← lift (core.convert.num.FromU64U32.from o0)
                    let i19 ← lift (core.convert.num.FromU64U32.from o11)
                    let i20 ← i18 + i19
                    let i21 ← lift (core.convert.num.FromU64U32.from o2)
                    let sum ← i20 + i21
                    let (ok_ts, ts) ←
                      if o0 = 16844810#u32
                      then ok (true, some (o11, o2))
                      else
                        do
                        let i22 ← o0 >>> 16#i32
                        let i23 ← lift (UScalar.cast .U16 o2)
                        if (i22 = 2058#u32) && (i23 = 0#u16)
                        then
                          let i24 ← o0 <<< 16#i32
                          let i25 ← o11 >>> 16#i32
                          let i26 ← lift (i24 ||| i25)
                          let i27 ← o11 <<< 16#i32
                          let i28 ← o2 >>> 16#i32
                          let i29 ← lift (i27 ||| i28)
                          ok (true, some (i26, i29))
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
                                  idle := i17,
                                  send := { row.incarnation.send with fin := f }
                              }
                        } flags ts
                    let (b5, i22, o3) ←
                      if ok_ts
                      then
                        do
                        let b6 ← if b4
                                   then ok false
                                   else ok true
                        ok (b6, sum, ts)
                      else ok (false, sum, ts)
                    ok (row.incarnation.agreed, b5, i22, o3)
                  else
                    do
                    let (s1, b4) ←
                      match row.incarnation.agreed.stamps with
                      | conn.Stamps.Off => ok (conn.Stamps.Off, true)
                      | conn.Stamps.On => ok (conn.Stamps.On, false)
                    ok ({ row.incarnation.agreed with stamps := s1 }, b4, 0#u64,
                      none)
                if opt_ok
                then
                  let i18 := Slice.len bytes
                  let i19 ← lift (UScalar.cast .U64 i18)
                  let i20 ← row.incarnation.tx_base_sum + i19
                  let i21 ← lift (core.convert.num.FromU64U32.from seq_wire)
                  let i22 ← i20 + i21
                  let i23 ← lift (core.convert.num.FromU64U32.from ack_wire)
                  let i24 ← i22 + i23
                  let i25 ← lift (core.convert.num.FromU64U32.from w3)
                  let i26 ← i24 + i25
                  let i27 ← lift (core.convert.num.FromU64U32.from w4)
                  let i28 ← i26 + i27
                  let hdr_total ← i28 + opt_sum
                  let i29 := Slice.len bytes
                  let text ← i29 - header_len
                  if text > 0#usize
                  then
                    let text64 ← lift (UScalar.cast .U64 text)
                    let i30 ← seq.wire row.incarnation.send.una
                    let i31 ←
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
                                  idle := i17,
                                  agreed := a,
                                  send := { row.incarnation.send with fin := f }
                              }
                        }
                    let i32 ←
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
                                  idle := i17,
                                  agreed := a,
                                  send := { row.incarnation.send with fin := f }
                              }
                        }
                    let i33 ← row.incarnation.recv.next >>> 61#i32
                    if ((((ack_wire = i30) && (row.incarnation.send.una <=
                      row.incarnation.send.max)) && (text64 <= i31)) && (text64 <=
                      i32)) && (i33 = 0#u64)
                    then
                      let sum ←
                        fictionet_codec.checksum.Internet.of_total hdr_total
                      let s1 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                          bytes { start := header_len }
                      let (r, sum1) ←
                        ring.Ring.copy_into_free
                          memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                          row.recv_buffer sum s1
                      let i34 ← fictionet_codec.checksum.Internet.value sum1
                      if i34 != 0#u16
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
                                      idle := i17,
                                      agreed := a,
                                      send :=
                                        { row.incarnation.send with fin := f }
                                  },
                                recv_buffer := r
                            })
                        ok (Arrived.Dropped, { self1 with rows := t })
                      else
                        let i35 ← if now1 > row.now
                                    then ok now1
                                    else ok row.now
                        let i36 ← lift (core.convert.num.FromU64U16.from window)
                        let offered ← i36 <<< a.send_shift
                        let i37 ←
                          if offered > row.incarnation.send.max_window
                          then ok offered
                          else ok row.incarnation.send.max_window
                        let row1 ←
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
                                      idle := i17,
                                      has_rx_ack_window := true,
                                      last_rx_ack_window := window,
                                      agreed := a,
                                      send :=
                                        {
                                          row.incarnation.send
                                            with
                                            max_window := i37, fin := f
                                        }
                                  },
                                recovery_exit := none,
                                now := i35,
                                recv_buffer := r
                            } row.incarnation.recv.next row.incarnation.send.una
                            offered
                        let (s2, b4) ←
                          match row1.incarnation.agreed.stamps with
                          | conn.Stamps.Off => ok (conn.Stamps.Off, false)
                          | conn.Stamps.On => ok (conn.Stamps.On, true)
                        let (i38, r1, rc) ←
                          if b4
                          then
                            match stamps with
                            | none =>
                              ok (row1.incarnation.ts_recent,
                                row1.incarnation.recv, row1.incarnation.recv_cold)
                            | some p =>
                              do
                              let (value, _) := p
                              let (i39, rc1) ←
                                if row1.incarnation.recv.next <=
                                  row1.incarnation.last_ack_sent
                                then
                                  do
                                  let b5 ←
                                    seq.le32 row1.incarnation.ts_recent value
                                  let (i40, i41) ←
                                    if b5
                                    then ok (value, row1.now)
                                    else
                                      do
                                      let i42 ←
                                        seq.sub0 row1.now
                                          row1.incarnation.recv_cold.ts_recent_at
                                      let i43 ← arrive.TS_IDLE_LIMIT_MS
                                      if i42 > i43
                                      then ok (value, row1.now)
                                      else
                                        ok (row1.incarnation.ts_recent,
                                          row1.incarnation.recv_cold.ts_recent_at)
                                  ok (i40,
                                    {
                                      row1.incarnation.recv_cold
                                        with
                                        ts_recent_at := i41
                                    })
                                else
                                  ok (row1.incarnation.ts_recent,
                                    row1.incarnation.recv_cold)
                              ok (i39, row1.incarnation.recv, rc1)
                          else
                            ok (row1.incarnation.ts_recent, row1.incarnation.recv,
                              row1.incarnation.recv_cold)
                        let i39 ← row1.recv_buffer.len + text
                        let i40 ← r1.next + text64
                        let row2 ←
                          arrive.Conn.text_taken
                            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                            {
                              row1
                                with
                                incarnation :=
                                  {
                                    row1.incarnation
                                      with
                                      ts_recent := i38,
                                      agreed :=
                                        { row1.incarnation.agreed with stamps := s2
                                        },
                                      recv := { r1 with next := i40 },
                                      recv_cold := rc
                                  },
                                changed := true,
                                recv_buffer := { row1.recv_buffer with len := i39 }
                            }
                        if row2.incarnation.ack_owed
                        then
                          let t := row_mut_back (some { row2 with owes := true })
                          ok (Arrived.Row «at», { self1 with rows := t })
                        else
                          let i41 ←
                            conn.Conn.unsent
                              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                              row2
                          let (r2, b5) ←
                            match row2.incarnation.resend with
                            | conn.Resend.No => ok (conn.Resend.No, true)
                            | conn.Resend.First => ok (conn.Resend.First, false)
                            | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                          let (ka, b6) ←
                            match row2.incarnation.keep_alive_owed with
                            | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                            | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                          if (((i41 > 0#u64) || (¬ b5)) || b6) ||
                            (row2.incarnation.send.next =
                            row2.incarnation.send.iss)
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
                                          resend := r2, keep_alive_owed := ka
                                      },
                                    owes := true
                                })
                            ok (Arrived.Row «at», { self1 with rows := t })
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
                                          resend := r2, keep_alive_owed := ka
                                      }
                                })
                            ok (Arrived.Row «at», { self1 with rows := t })
                    else
                      if mtu = 0#u32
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
                                      idle := i17,
                                      agreed := a,
                                      send :=
                                        { row.incarnation.send with fin := f }
                                  }
                            })
                        Tcp.take_general memoryMemoryInst { self1 with rows := t }
                          network bytes syns false now1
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
                                      idle := i17,
                                      agreed := a,
                                      send :=
                                        { row.incarnation.send with fin := f }
                                  }
                            })
                        Tcp.take_general_with_mtu memoryMemoryInst
                          { self1 with rows := t } network bytes syns false now1
                          mtu
                  else
                    let ack ← seq.lift_seq row.incarnation.send.una ack_wire
                    if (row.incarnation.send.una < ack) && (ack <=
                      row.incarnation.send.max)
                    then
                      let i30 ←
                        fictionet_codec.checksum.Internet.of_total hdr_total
                      let i31 ← fictionet_codec.checksum.Internet.value i30
                      if i31 != 0#u16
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
                                      idle := i17,
                                      agreed := a,
                                      send :=
                                        { row.incarnation.send with fin := f }
                                  }
                            })
                        ok (Arrived.Dropped, { self1 with rows := t })
                      else
                        let i32 ← if now1 > row.now
                                    then ok now1
                                    else ok row.now
                        let i33 ← lift (core.convert.num.FromU64U16.from window)
                        let offered ← i33 <<< a.send_shift
                        let i34 ←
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
                                      idle := i17,
                                      has_rx_ack_window := true,
                                      last_rx_ack_window := window,
                                      agreed := a,
                                      send :=
                                        {
                                          row.incarnation.send
                                            with
                                            max_window := i34, fin := f
                                        }
                                  },
                                now := i32
                            } ack stamps
                        let row2 ←
                          arrive.Conn.take_window
                            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                            row1 row1.incarnation.recv.next
                            row.incarnation.send.una ack offered
                        let (s1, b4) ←
                          match row2.incarnation.agreed.stamps with
                          | conn.Stamps.Off => ok (conn.Stamps.Off, false)
                          | conn.Stamps.On => ok (conn.Stamps.On, true)
                        let (i35, r, rc) ←
                          if b4
                          then
                            match stamps with
                            | none =>
                              ok (row2.incarnation.ts_recent,
                                row2.incarnation.recv, row2.incarnation.recv_cold)
                            | some p =>
                              do
                              let (value, _) := p
                              let (i36, rc1) ←
                                if row2.incarnation.recv.next <=
                                  row2.incarnation.last_ack_sent
                                then
                                  do
                                  let b5 ←
                                    seq.le32 row2.incarnation.ts_recent value
                                  let (i37, i38) ←
                                    if b5
                                    then ok (value, row2.now)
                                    else
                                      do
                                      let i39 ←
                                        seq.sub0 row2.now
                                          row2.incarnation.recv_cold.ts_recent_at
                                      let i40 ← arrive.TS_IDLE_LIMIT_MS
                                      if i39 > i40
                                      then ok (value, row2.now)
                                      else
                                        ok (row2.incarnation.ts_recent,
                                          row2.incarnation.recv_cold.ts_recent_at)
                                  ok (i37,
                                    {
                                      row2.incarnation.recv_cold
                                        with
                                        ts_recent_at := i38
                                    })
                                else
                                  ok (row2.incarnation.ts_recent,
                                    row2.incarnation.recv_cold)
                              ok (i36, row2.incarnation.recv, rc1)
                          else
                            ok (row2.incarnation.ts_recent, row2.incarnation.recv,
                              row2.incarnation.recv_cold)
                        let i36 ←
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
                                      ts_recent := i35,
                                      agreed :=
                                        { row2.incarnation.agreed with stamps := s1
                                        },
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
                        if (((row2.incarnation.ack_owed || (i36 > 0#u64)) || (¬
                          b5)) || b6) || (row2.incarnation.send.next =
                          row2.incarnation.send.iss)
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
                                        ts_recent := i35,
                                        agreed :=
                                          {
                                            row2.incarnation.agreed
                                              with
                                              stamps := s1
                                          },
                                        recv := r,
                                        recv_cold := rc
                                    },
                                  owes := true
                              })
                          ok (Arrived.Row «at», { self1 with rows := t })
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
                                        ts_recent := i35,
                                        agreed :=
                                          {
                                            row2.incarnation.agreed
                                              with
                                              stamps := s1
                                          },
                                        recv := r,
                                        recv_cold := rc
                                    }
                              })
                          ok (Arrived.Row «at», { self1 with rows := t })
                    else
                      if mtu = 0#u32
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
                                      idle := i17,
                                      agreed := a,
                                      send :=
                                        { row.incarnation.send with fin := f }
                                  }
                            })
                        Tcp.take_general memoryMemoryInst { self1 with rows := t }
                          network bytes syns false now1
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
                                      idle := i17,
                                      agreed := a,
                                      send :=
                                        { row.incarnation.send with fin := f }
                                  }
                            })
                        Tcp.take_general_with_mtu memoryMemoryInst
                          { self1 with rows := t } network bytes syns false now1
                          mtu
                else
                  if mtu = 0#u32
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
                                  idle := i17,
                                  agreed := a,
                                  send := { row.incarnation.send with fin := f }
                              }
                        })
                    Tcp.take_general memoryMemoryInst { self1 with rows := t }
                      network bytes syns false now1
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
                                  idle := i17,
                                  agreed := a,
                                  send := { row.incarnation.send with fin := f }
                              }
                        })
                    Tcp.take_general_with_mtu memoryMemoryInst
                      { self1 with rows := t } network bytes syns false now1 mtu
              else
                if mtu = 0#u32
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
                                idle := i17,
                                send := { row.incarnation.send with fin := f }
                            }
                      })
                  Tcp.take_general memoryMemoryInst { self1 with rows := t }
                    network bytes syns false now1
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
                                idle := i17,
                                send := { row.incarnation.send with fin := f }
                            }
                      })
                  Tcp.take_general_with_mtu memoryMemoryInst
                    { self1 with rows := t } network bytes syns false now1 mtu
        else
          if mtu = 0#u32
          then
            Tcp.take_general memoryMemoryInst self1 network bytes syns false now1
          else
            Tcp.take_general_with_mtu memoryMemoryInst self1 network bytes syns
              false now1 mtu
      else
        if mtu = 0#u32
        then Tcp.take_general memoryMemoryInst self1 network bytes syns false now1
        else
          Tcp.take_general_with_mtu memoryMemoryInst self1 network bytes syns false
            now1 mtu
      ) : Result (Arrived × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
