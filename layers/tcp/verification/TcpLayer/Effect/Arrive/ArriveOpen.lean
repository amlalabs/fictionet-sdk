import FictionetLayerTcp.Groups.arrive_Conn_advance_una
import FictionetLayerTcp.Groups.arrive_Conn_arrive_open

/-! # `Conn::arrive_open`, the one place proofs read it

`arrive_open` reads a segment on a synchronized row: in ESTABLISHED with
nothing unusual about the segment (header prediction) it takes the in-order
ACK or text directly; otherwise it is `arrive_open_general`.

`arrive_open_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.arrive.Conn.arrive_open`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `arrive.Conn.arrive_open` as the translation writes it. -/
theorem arrive_open_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice Std.U8) :
    fictionet_layer_tcp.arrive.Conn.arrive_open coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes =
      ((do
      let (s, b) ←
        match self.incarnation.state with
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
      let i ← lift (arrive.SYN ||| arrive.RST)
      let i1 ← lift (i ||| arrive.FIN)
      let i2 ← lift (i1 ||| arrive.URG)
      let i3 ← lift (i2 ||| arrive.ECE)
      let i4 ← lift (i3 ||| arrive.CWR)
      let i5 ← lift (i4 ||| arrive.ACK)
      let i6 ← lift (seg.flags &&& i5)
      let i7 ← seq.wire self.incarnation.recv.next
      let (f, b1) ←
        match self.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self.incarnation.send.fin, false)
      let (i8, b2) ←
        match self.incarnation.idle with
        | conn.Idle.Off => ok (conn.Idle.Off, true)
        | conn.Idle.On => ok (conn.Idle.On, false)
      let b3 := core.option.Option.is_some seg.stamps
      let (s1, b4) ←
        match self.incarnation.agreed.stamps with
        | conn.Stamps.Off => ok (conn.Stamps.Off, false)
        | conn.Stamps.On => ok (conn.Stamps.On, true)
      let b5 ←
        arrive.Conn.paws_rejects_fields coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst
          {
            self
              with
              incarnation :=
                {
                  self.incarnation
                    with
                    state := s,
                    idle := i8,
                    agreed := { self.incarnation.agreed with stamps := s1 },
                    send := { self.incarnation.send with fin := f }
                }
          } seg.flags seg.stamps
      if (((((((((b && (i6 = arrive.ACK)) && (seg.seq = i7)) && (self.early.len =
        0#usize)) && b1) && b2) && (self.incarnation.last_keep_alive = seq.FAR)) &&
        (self.incarnation.send.window > 0#u64)) && (seg.window > 0#u16)) && (b3 ||
        (¬ b4))) && (¬ b5)
      then
        if seg.text > 0#usize
        then
          let text ← lift (UScalar.cast .U64 seg.text)
          let i9 ← seq.wire self.incarnation.send.una
          let i10 ←
            conn.Conn.receive_window coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self
                  with
                  incarnation :=
                    {
                      self.incarnation
                        with
                        state := s,
                        idle := i8,
                        agreed := { self.incarnation.agreed with stamps := s1 },
                        send := { self.incarnation.send with fin := f }
                    }
              }
          let i11 ←
            conn.Conn.room coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self
                  with
                  incarnation :=
                    {
                      self.incarnation
                        with
                        state := s,
                        idle := i8,
                        agreed := { self.incarnation.agreed with stamps := s1 },
                        send := { self.incarnation.send with fin := f }
                    }
              }
          if (((seg.ack = i9) && (self.incarnation.send.una <=
            self.incarnation.send.max)) && (text <= i10)) && (text <= i11)
          then
            let i12 ← lift (core.convert.num.FromU64U16.from seg.window)
            let offered ← i12 <<< self.incarnation.agreed.send_shift
            let i13 ←
              if offered > self.incarnation.send.max_window
              then ok offered
              else ok self.incarnation.send.max_window
            let self1 ←
              arrive.Conn.update_window coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                {
                  self
                    with
                    incarnation :=
                      {
                        self.incarnation
                          with
                          state := s,
                          idle := i8,
                          has_rx_ack_window := true,
                          last_rx_ack_window := seg.window,
                          agreed := { self.incarnation.agreed with stamps := s1 },
                          send :=
                            {
                              self.incarnation.send
                                with
                                max_window := i13, fin := f
                            }
                      },
                    recovery_exit := none
                } self.incarnation.recv.next self.incarnation.send.una seg.window
            let (s2, b6) ←
              match self1.incarnation.agreed.stamps with
              | conn.Stamps.Off => ok (conn.Stamps.Off, false)
              | conn.Stamps.On => ok (conn.Stamps.On, true)
            let (i14, r, rc) ←
              if b6
              then
                match seg.stamps with
                | none =>
                  ok (self1.incarnation.ts_recent, self1.incarnation.recv,
                    self1.incarnation.recv_cold)
                | some p =>
                  do
                  let (value, _) := p
                  let (i15, rc1) ←
                    if self1.incarnation.recv.next <=
                      self1.incarnation.last_ack_sent
                    then
                      do
                      let b7 ← seq.le32 self1.incarnation.ts_recent value
                      let (i16, i17) ←
                        if b7
                        then ok (value, self1.now)
                        else
                          do
                          let i18 ←
                            seq.sub0 self1.now
                              self1.incarnation.recv_cold.ts_recent_at
                          let i19 ← arrive.TS_IDLE_LIMIT_MS
                          if i18 > i19
                          then ok (value, self1.now)
                          else
                            ok (self1.incarnation.ts_recent,
                              self1.incarnation.recv_cold.ts_recent_at)
                      ok (i16,
                        { self1.incarnation.recv_cold with ts_recent_at := i17 })
                    else
                      ok (self1.incarnation.ts_recent, self1.incarnation.recv_cold)
                  ok (i15, self1.incarnation.recv, rc1)
              else
                ok (self1.incarnation.ts_recent, self1.incarnation.recv,
                  self1.incarnation.recv_cold)
            let i15 ← seg.at + seg.text
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := seg.at, «end» := i15 }
            let (taken, r1) ←
              ring.Ring.write coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst self1.recv_buffer s3
            let i16 ← lift (UScalar.cast .U64 taken)
            let i17 ← r.next + i16
            let self2 ←
              arrive.Conn.text_taken coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                {
                  self1
                    with
                    incarnation :=
                      {
                        self1.incarnation
                          with
                          ts_recent := i14,
                          agreed := { self1.incarnation.agreed with stamps := s2 },
                          recv := { r with next := i17 },
                          recv_cold := rc
                      },
                    changed := true,
                    recv_buffer := r1
                }
            if self2.incarnation.recv.next >= seq.LIMIT
            then
              let self3 ←
                arrive.Conn.reset coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst self2
              ok (arrive.Reply.None, self3)
            else
              let i18 ←
                conn.Conn.unsent coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst self2
              let (r2, b7) ←
                match self2.incarnation.resend with
                | conn.Resend.No => ok (conn.Resend.No, true)
                | conn.Resend.First => ok (conn.Resend.First, false)
                | conn.Resend.Lost => ok (conn.Resend.Lost, false)
              let (ka, b8) ←
                match self2.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
              if (((self2.incarnation.ack_owed || (i18 > 0#u64)) || (¬ b7)) || b8)
                || (self2.incarnation.send.next = self2.incarnation.send.iss)
              then
                ok (arrive.Reply.None,
                  {
                    self2
                      with
                      incarnation :=
                        {
                          self2.incarnation
                            with
                            resend := r2, keep_alive_owed := ka
                        },
                      owes := true
                  })
              else
                ok (arrive.Reply.None,
                  {
                    self2
                      with
                      incarnation :=
                        {
                          self2.incarnation
                            with
                            resend := r2, keep_alive_owed := ka
                        }
                  })
          else
            arrive.Conn.arrive_open_general coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self
                  with
                  incarnation :=
                    {
                      self.incarnation
                        with
                        state := s,
                        idle := i8,
                        agreed := { self.incarnation.agreed with stamps := s1 },
                        send := { self.incarnation.send with fin := f }
                    }
              } seg bytes
        else
          let ack ← seq.lift_seq self.incarnation.send.una seg.ack
          if (self.incarnation.send.una < ack) && (ack <=
            self.incarnation.send.max)
          then
            let i9 ← lift (core.convert.num.FromU64U16.from seg.window)
            let offered ← i9 <<< self.incarnation.agreed.send_shift
            let i10 ←
              if offered > self.incarnation.send.max_window
              then ok offered
              else ok self.incarnation.send.max_window
            let self1 ←
              arrive.Conn.advance_una coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                {
                  self
                    with
                    incarnation :=
                      {
                        self.incarnation
                          with
                          state := s,
                          idle := i8,
                          has_rx_ack_window := true,
                          last_rx_ack_window := seg.window,
                          agreed := { self.incarnation.agreed with stamps := s1 },
                          send :=
                            {
                              self.incarnation.send
                                with
                                max_window := i10, fin := f
                            }
                      }
                } ack seg.stamps
            let self2 ←
              arrive.Conn.take_window coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst self1 self1.incarnation.recv.next
                self.incarnation.send.una ack offered
            let (s2, b6) ←
              match self2.incarnation.agreed.stamps with
              | conn.Stamps.Off => ok (conn.Stamps.Off, false)
              | conn.Stamps.On => ok (conn.Stamps.On, true)
            let (i11, r, rc) ←
              if b6
              then
                match seg.stamps with
                | none =>
                  ok (self2.incarnation.ts_recent, self2.incarnation.recv,
                    self2.incarnation.recv_cold)
                | some p =>
                  do
                  let (value, _) := p
                  let (i12, rc1) ←
                    if self2.incarnation.recv.next <=
                      self2.incarnation.last_ack_sent
                    then
                      do
                      let b7 ← seq.le32 self2.incarnation.ts_recent value
                      let (i13, i14) ←
                        if b7
                        then ok (value, self2.now)
                        else
                          do
                          let i15 ←
                            seq.sub0 self2.now
                              self2.incarnation.recv_cold.ts_recent_at
                          let i16 ← arrive.TS_IDLE_LIMIT_MS
                          if i15 > i16
                          then ok (value, self2.now)
                          else
                            ok (self2.incarnation.ts_recent,
                              self2.incarnation.recv_cold.ts_recent_at)
                      ok (i13,
                        { self2.incarnation.recv_cold with ts_recent_at := i14 })
                    else
                      ok (self2.incarnation.ts_recent, self2.incarnation.recv_cold)
                  ok (i12, self2.incarnation.recv, rc1)
              else
                ok (self2.incarnation.ts_recent, self2.incarnation.recv,
                  self2.incarnation.recv_cold)
            if r.next >= seq.LIMIT
            then
              let self3 ←
                arrive.Conn.reset coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst
                  {
                    self2
                      with
                      incarnation :=
                        {
                          self2.incarnation
                            with
                            ts_recent := i11,
                            agreed :=
                              { self2.incarnation.agreed with stamps := s2 },
                            recv := r,
                            recv_cold := rc
                        }
                  }
              ok (arrive.Reply.None, self3)
            else
              let i12 ←
                conn.Conn.unsent coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst
                  {
                    self2
                      with
                      incarnation :=
                        {
                          self2.incarnation
                            with
                            ts_recent := i11,
                            agreed :=
                              { self2.incarnation.agreed with stamps := s2 },
                            recv := r,
                            recv_cold := rc
                        }
                  }
              let (r1, b7) ←
                match self2.incarnation.resend with
                | conn.Resend.No => ok (conn.Resend.No, true)
                | conn.Resend.First => ok (conn.Resend.First, false)
                | conn.Resend.Lost => ok (conn.Resend.Lost, false)
              let (ka, b8) ←
                match self2.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
              if (((self2.incarnation.ack_owed || (i12 > 0#u64)) || (¬ b7)) || b8)
                || (self2.incarnation.send.next = self2.incarnation.send.iss)
              then
                ok (arrive.Reply.None,
                  {
                    self2
                      with
                      incarnation :=
                        {
                          self2.incarnation
                            with
                            resend := r1,
                            keep_alive_owed := ka,
                            ts_recent := i11,
                            agreed :=
                              { self2.incarnation.agreed with stamps := s2 },
                            recv := r,
                            recv_cold := rc
                        },
                      owes := true
                  })
              else
                ok (arrive.Reply.None,
                  {
                    self2
                      with
                      incarnation :=
                        {
                          self2.incarnation
                            with
                            resend := r1,
                            keep_alive_owed := ka,
                            ts_recent := i11,
                            agreed :=
                              { self2.incarnation.agreed with stamps := s2 },
                            recv := r,
                            recv_cold := rc
                        }
                  })
          else
            arrive.Conn.arrive_open_general coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self
                  with
                  incarnation :=
                    {
                      self.incarnation
                        with
                        state := s,
                        idle := i8,
                        agreed := { self.incarnation.agreed with stamps := s1 },
                        send := { self.incarnation.send with fin := f }
                    }
              } seg bytes
      else
        arrive.Conn.arrive_open_general coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst
          {
            self
              with
              incarnation :=
                {
                  self.incarnation
                    with
                    state := s,
                    idle := i8,
                    agreed := { self.incarnation.agreed with stamps := s1 },
                    send := { self.incarnation.send with fin := f }
                }
          } seg bytes
      ) : Result (arrive.Reply × (conn.Conn B E))) := rfl

end TcpEffect
