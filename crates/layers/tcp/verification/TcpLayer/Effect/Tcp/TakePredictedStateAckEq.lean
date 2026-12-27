import FictionetLayerTcp.Groups.Tcp_take_predicted_state_ack

/-! # The translated take_predicted_state_ack equation

Only the stack's loopback proofs and `AckStateTailEq` read it. TCP's own proofs read
`TakePredictedStateAckRun`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The definitional equation of the translated call. -/
theorem Tcp.take_predicted_state_ack_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  («at» : Std.Usize) (bytes : Slice Std.U8) (now : Std.U64) :

  fictionet_layer_tcp.Tcp.take_predicted_state_ack memoryMemoryInst self «at» bytes now =
    ((do
      let i := Slice.len bytes
      if i < fictionet_proto_tcp.segment.FIXED_LEN
      then ok (none, self)
      else
        let seq_wire ← be32 bytes 4#usize
        let ack_wire ← be32 bytes 8#usize
        let w3 ← be32 bytes 12#usize
        let i1 ← w3 >>> 28#i32
        let data_offset ← lift (UScalar.cast .Usize i1)
        let i2 ← w3 >>> 16#i32
        let i3 ← lift (i2 &&& 255#u32)
        let flags ← lift (UScalar.cast .U8 i3)
        let i4 ← lift (w3 &&& 65535#u32)
        let window ← lift (UScalar.cast .U16 i4)
        let w4 ← be32 bytes 16#usize
        let header_len ← data_offset * 4#usize
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            self.rows «at»
        match o with
        | none => let t := row_mut_back none
                  ok (none, { self with rows := t })
        | some row =>
          let (s, b) ←
            match row.incarnation.state with
            | conn.State.Closed => ok (conn.State.Closed, false)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, false)
            | conn.State.SynReceived => ok (conn.State.SynReceived, true)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, true)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, true)
            | conn.State.Closing => ok (conn.State.Closing, true)
            | conn.State.LastAck => ok (conn.State.LastAck, true)
            | conn.State.TimeWait => ok (conn.State.TimeWait, false)
          let i5 := Slice.len bytes
          let i6 ← lift (arrive.SYN ||| arrive.RST)
          let i7 ← lift (i6 ||| arrive.FIN)
          let i8 ← lift (i7 ||| arrive.URG)
          let i9 ← lift (i8 ||| arrive.ECE)
          let i10 ← lift (i9 ||| arrive.CWR)
          let i11 ← lift (i10 ||| arrive.ACK)
          let i12 ← lift (flags &&& i11)
          let i13 ← seq.wire row.incarnation.recv.next
          let (i14, b1) ←
            match row.incarnation.idle with
            | conn.Idle.Off => ok (conn.Idle.Off, true)
            | conn.Idle.On => ok (conn.Idle.On, false)
          let b2 ← seq.reached row.incarnation.timers.wake now
          if ((((((((((b && ((data_offset = 5#usize) || (data_offset = 8#usize)))
            && (i5 = header_len)) && (i12 = arrive.ACK)) && (seq_wire = i13)) &&
            (row.early.len = 0#usize)) && b1) && (row.incarnation.last_keep_alive =
            seq.FAR)) && (row.incarnation.send.window > 0#u64)) && (window >
            0#u16)) && (¬ b2)) && (¬ row.incarnation.tw_at_far)
          then
            let (a, opt_ok, opt_sum, stamps) ←
              if data_offset = 8#usize
              then
                do
                let o0 ← be32 bytes 20#usize
                let o1 ← be32 bytes 24#usize
                let o2 ← be32 bytes 28#usize
                let i15 ← lift (core.convert.num.FromU64U32.from o0)
                let i16 ← lift (core.convert.num.FromU64U32.from o1)
                let i17 ← i15 + i16
                let i18 ← lift (core.convert.num.FromU64U32.from o2)
                let sum ← i17 + i18
                let (ok_ts, ts) ←
                  if o0 = 16844810#u32
                  then ok (true, some (o1, o2))
                  else
                    do
                    let i19 ← o0 >>> 16#i32
                    let i20 ← lift (UScalar.cast .U16 o2)
                    if (i19 = 2058#u32) && (i20 = 0#u16)
                    then
                      let i21 ← o0 <<< 16#i32
                      let i22 ← o1 >>> 16#i32
                      let i23 ← lift (i21 ||| i22)
                      let i24 ← o1 <<< 16#i32
                      let i25 ← o2 >>> 16#i32
                      let i26 ← lift (i24 ||| i25)
                      ok (true, some (i23, i26))
                    else ok (false, none)
                let b3 ←
                  arrive.Conn.paws_rejects_fields
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                    {
                      row
                        with
                        incarnation :=
                          { row.incarnation with state := s, idle := i14 }
                    } flags ts
                let (b4, i19, o3) ←
                  if ok_ts
                  then
                    do
                    let b5 ← if b3
                               then ok false
                               else ok true
                    ok (b5, sum, ts)
                  else ok (false, sum, ts)
                ok (row.incarnation.agreed, b4, i19, o3)
              else
                do
                let (s1, b3) ←
                  match row.incarnation.agreed.stamps with
                  | conn.Stamps.Off => ok (conn.Stamps.Off, true)
                  | conn.Stamps.On => ok (conn.Stamps.On, false)
                ok ({ row.incarnation.agreed with stamps := s1 }, b3, 0#u64, none)
            if opt_ok
            then
              let ack ← seq.lift_seq row.incarnation.send.una ack_wire
              if (row.incarnation.send.una < ack) && (ack <=
                row.incarnation.send.max)
              then
                let i15 ←
                  fictionet_proto_tcp.segment.pseudo_const
                    row.incarnation.ends.network
                let i16 ←
                  lift (core.convert.num.FromU64U16.from
                    row.incarnation.ends.local_port)
                let i17 ← i15 + i16
                let i18 ←
                  lift (core.convert.num.FromU64U16.from
                    row.incarnation.ends.remote_port)
                let i19 ← i17 + i18
                let i20 := Slice.len bytes
                let i21 ← lift (UScalar.cast .U64 i20)
                let i22 ← i19 + i21
                let i23 ← lift (core.convert.num.FromU64U32.from seq_wire)
                let i24 ← i22 + i23
                let i25 ← lift (core.convert.num.FromU64U32.from ack_wire)
                let i26 ← i24 + i25
                let i27 ← lift (core.convert.num.FromU64U32.from w3)
                let i28 ← i26 + i27
                let i29 ← lift (core.convert.num.FromU64U32.from w4)
                let i30 ← i28 + i29
                let hdr_total ← i30 + opt_sum
                let i31 ← fictionet_codec.checksum.Internet.of_total hdr_total
                let i32 ← fictionet_codec.checksum.Internet.value i31
                if i32 != 0#u16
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
                                state := s, idle := i14, agreed := a
                            }
                      })
                  ok (some Arrived.Dropped, { self with rows := t })
                else
                  let i33 ← if now > row.now
                              then ok now
                              else ok row.now
                  let b3 ←
                    match s with
                    | conn.State.Closed => ok false
                    | conn.State.Listen => ok false
                    | conn.State.SynSent => ok false
                    | conn.State.SynReceived => ok true
                    | conn.State.Established => ok false
                    | conn.State.FinWait1 => ok false
                    | conn.State.FinWait2 => ok false
                    | conn.State.CloseWait => ok false
                    | conn.State.Closing => ok false
                    | conn.State.LastAck => ok false
                    | conn.State.TimeWait => ok false
                  let row1 ←
                    if b3 || (row.incarnation.send.una = row.incarnation.send.iss)
                    then
                      do
                      let i34 ← lift (core.convert.num.FromU64U16.from window)
                      let i35 ← i34 <<< a.send_shift
                      arrive.Conn.ack_of_syn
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
                                  state := s, idle := i14, agreed := a
                              },
                            now := i33
                        } seq_wire i35 ack
                    else
                      ok
                        {
                          row
                            with
                            incarnation :=
                              {
                                row.incarnation
                                  with
                                  state := s, idle := i14, agreed := a
                              },
                            now := i33
                        }
                  let i34 ← lift (core.convert.num.FromU64U16.from window)
                  let offered ← i34 <<< row1.incarnation.agreed.send_shift
                  let i35 ←
                    if offered > row1.incarnation.send.max_window
                    then ok offered
                    else ok row1.incarnation.send.max_window
                  let row2 ←
                    arrive.Conn.advance_una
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
                                has_rx_ack_window := true,
                                last_rx_ack_window := window,
                                send :=
                                  { row1.incarnation.send with max_window := i35 }
                            }
                      } ack stamps
                  let row3 ←
                    arrive.Conn.take_window
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row2
                      row2.incarnation.recv.next row1.incarnation.send.una ack
                      offered
                  let (s1, row4) ←
                    arrive.Conn.after_ack
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row3
                  let b4 ←
                    match s1 with
                    | arrive.Step.Go => ok true
                    | arrive.Step.Drop => ok false
                    | arrive.Step.Reset _ => ok false
                  let (r, ka, i36, a1, s2, r1, rc, b5) ←
                    if b4
                    then
                      do
                      let (s3, b6) ←
                        match row4.incarnation.agreed.stamps with
                        | conn.Stamps.Off => ok (conn.Stamps.Off, false)
                        | conn.Stamps.On => ok (conn.Stamps.On, true)
                      let (i37, r2, rc1) ←
                        if b6
                        then
                          match stamps with
                          | none =>
                            ok (row4.incarnation.ts_recent, row4.incarnation.recv,
                              row4.incarnation.recv_cold)
                          | some p =>
                            do
                            let (value, _) := p
                            let (i38, rc2) ←
                              if row4.incarnation.recv.next <=
                                row4.incarnation.last_ack_sent
                              then
                                do
                                let b7 ←
                                  seq.le32 row4.incarnation.ts_recent value
                                let (i39, i40) ←
                                  if b7
                                  then ok (value, row4.now)
                                  else
                                    do
                                    let i41 ←
                                      seq.sub0 row4.now
                                        row4.incarnation.recv_cold.ts_recent_at
                                    let i42 ← arrive.TS_IDLE_LIMIT_MS
                                    if i41 > i42
                                    then ok (value, row4.now)
                                    else
                                      ok (row4.incarnation.ts_recent,
                                        row4.incarnation.recv_cold.ts_recent_at)
                                ok (i39,
                                  {
                                    row4.incarnation.recv_cold
                                      with
                                      ts_recent_at := i40
                                  })
                              else
                                ok (row4.incarnation.ts_recent,
                                  row4.incarnation.recv_cold)
                            ok (i38, row4.incarnation.recv, rc2)
                        else
                          ok (row4.incarnation.ts_recent, row4.incarnation.recv,
                            row4.incarnation.recv_cold)
                      let i38 ←
                        conn.Conn.unsent
                          memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                          memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                          {
                            row4
                              with
                              incarnation :=
                                {
                                  row4.incarnation
                                    with
                                    ts_recent := i37,
                                    agreed :=
                                      { row4.incarnation.agreed with stamps := s3 },
                                    recv := r2,
                                    recv_cold := rc1
                                }
                          }
                      let (f, b7) ←
                        match row4.incarnation.send.fin with
                        | conn.Fin.None => ok (conn.Fin.None, true)
                        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
                        | conn.Fin.Sent _ => ok (row4.incarnation.send.fin, false)
                      let (r3, b8) ←
                        match row4.incarnation.resend with
                        | conn.Resend.No => ok (conn.Resend.No, true)
                        | conn.Resend.First => ok (conn.Resend.First, false)
                        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                      let (ka1, b9) ←
                        match row4.incarnation.keep_alive_owed with
                        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                      let b10 ←
                        if ((((row4.incarnation.ack_owed || (i38 > 0#u64)) || (¬
                          b7)) || (¬ b8)) || b9) || (row4.incarnation.send.next =
                          row4.incarnation.send.iss)
                        then ok true
                        else ok row4.owes
                      ok (r3, ka1, i37,
                        { row4.incarnation.agreed with stamps := s3 },
                        { row4.incarnation.send with fin := f }, r2, rc1, b10)
                    else
                      do
                      let b6 ←
                        if row4.incarnation.ack_owed
                        then ok true
                        else ok row4.owes
                      ok (row4.incarnation.resend,
                        row4.incarnation.keep_alive_owed,
                        row4.incarnation.ts_recent, row4.incarnation.agreed,
                        row4.incarnation.send, row4.incarnation.recv,
                        row4.incarnation.recv_cold, b6)
                  if row4.reports.pending
                  then
                    let t :=
                      row_mut_back (some
                        {
                          row4
                            with
                            incarnation :=
                              {
                                row4.incarnation
                                  with
                                  resend := r,
                                  keep_alive_owed := ka,
                                  ts_recent := i36,
                                  agreed := a1,
                                  send := s2,
                                  recv := r1,
                                  recv_cold := rc
                              },
                            owes := b5
                        })
                    ok (some (Arrived.Row «at»),
                      { self with rows := t, reports_owed := true })
                  else
                    let t :=
                      row_mut_back (some
                        {
                          row4
                            with
                            incarnation :=
                              {
                                row4.incarnation
                                  with
                                  resend := r,
                                  keep_alive_owed := ka,
                                  ts_recent := i36,
                                  agreed := a1,
                                  send := s2,
                                  recv := r1,
                                  recv_cold := rc
                              },
                            owes := b5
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
                              state := s, idle := i14, agreed := a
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
                        { row.incarnation with state := s, idle := i14, agreed := a
                        }
                  })
              ok (none, { self with rows := t })
          else
            let t :=
              row_mut_back (some
                {
                  row
                    with
                    incarnation := { row.incarnation with state := s, idle := i14 }
                })
            ok (none, { self with rows := t })
    ) : Result ((Option Arrived) × (Tcp M Clause0_Buffer Clause0_Runs
    Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
