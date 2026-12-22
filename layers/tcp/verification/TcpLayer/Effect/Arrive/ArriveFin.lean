import FictionetLayerTcp.Groups.conn_MSL_MS
import FictionetLayerTcp.Groups.arrive_Conn_arrive_fin

/-! # `Conn::arrive_fin`, the one place proofs read it

`arrive_fin` takes a FIN: the first one advances RCV.NXT past it, drops the
early runs, refreshes the cold mask and moves the state on (CLOSE-WAIT,
CLOSING with the idle timer armed when keep-alives or the user timeout are on,
TIME-WAIT); a FIN seen again only owes an ACK (in TIME-WAIT it restarts the 2
MSL wait).

`arrive_fin_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.arrive.Conn.arrive_fin`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `arrive.Conn.arrive_fin` as the translation writes it. -/
theorem arrive_fin_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) :
    fictionet_layer_tcp.arrive.Conn.arrive_fin coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self =
      ((do
      if self.incarnation.recv.fin
      then
        let (s, b) ←
          match self.incarnation.state with
          | conn.State.Closed => ok (conn.State.Closed, false)
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, true)
        if b
        then
          let self1 ←
            conn.Conn.enter_time_wait coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              { self with incarnation := { self.incarnation with state := s } }
              self.now
          ok
            { self1 with incarnation := { self1.incarnation with ack_owed := true }
            }
        else
          ok
            {
              self
                with
                incarnation :=
                  { self.incarnation with state := s, ack_owed := true }
            }
      else
        let i ← self.incarnation.recv.next + 1#u64
        let r ←
          assemble.Runs.clear coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst self.early
        let self1 ←
          conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst
            {
              self
                with
                incarnation :=
                  {
                    self.incarnation
                      with
                      recv := { self.incarnation.recv with next := i, fin := true }
                  },
                early := r
            }
        match self1.incarnation.state with
        | conn.State.Closed =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
        | conn.State.Listen =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
        | conn.State.SynSent =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
        | conn.State.SynReceived =>
          let b ←
            alive.Conn.idle_on coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        state := conn.State.CloseWait, ack_owed := true
                    },
                  changed := true
              }
          if b
          then
            alive.Conn.arm_idle coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        state := conn.State.CloseWait, ack_owed := true
                    },
                  changed := true
              }
          else
            ok
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        state := conn.State.CloseWait, ack_owed := true
                    },
                  changed := true
              }
        | conn.State.Established =>
          let b ←
            alive.Conn.idle_on coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        state := conn.State.CloseWait, ack_owed := true
                    },
                  changed := true
              }
          if b
          then
            alive.Conn.arm_idle coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        state := conn.State.CloseWait, ack_owed := true
                    },
                  changed := true
              }
          else
            ok
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        state := conn.State.CloseWait, ack_owed := true
                    },
                  changed := true
              }
        | conn.State.FinWait1 =>
          let (f, acked) ←
            match self1.incarnation.send.fin with
            | conn.Fin.None => ok (conn.Fin.None, false)
            | conn.Fin.Queued => ok (conn.Fin.Queued, false)
            | conn.Fin.Sent «at» =>
              ok (self1.incarnation.send.fin, self1.incarnation.send.una > «at»)
          if acked
          then
            conn.Conn.enter_time_wait coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self1
                  with
                  incarnation :=
                    {
                      self1.incarnation
                        with
                        ack_owed := true,
                        send := { self1.incarnation.send with fin := f }
                    },
                  changed := true
              } self1.now
          else
            let b ←
              alive.Conn.idle_on coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                {
                  self1
                    with
                    incarnation :=
                      {
                        self1.incarnation
                          with
                          state := conn.State.Closing,
                          ack_owed := true,
                          send := { self1.incarnation.send with fin := f }
                      },
                    changed := true
                }
            if b
            then
              alive.Conn.arm_idle coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                {
                  self1
                    with
                    incarnation :=
                      {
                        self1.incarnation
                          with
                          state := conn.State.Closing,
                          ack_owed := true,
                          send := { self1.incarnation.send with fin := f }
                      },
                    changed := true
                }
            else
              ok
                {
                  self1
                    with
                    incarnation :=
                      {
                        self1.incarnation
                          with
                          state := conn.State.Closing,
                          ack_owed := true,
                          send := { self1.incarnation.send with fin := f }
                      },
                    changed := true
                }
        | conn.State.FinWait2 =>
          conn.Conn.enter_time_wait coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            } self1.now
        | conn.State.CloseWait =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
        | conn.State.Closing =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
        | conn.State.LastAck =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
        | conn.State.TimeWait =>
          ok
            {
              self1
                with
                incarnation := { self1.incarnation with ack_owed := true },
                changed := true
            }
      ) : Result (conn.Conn B E)) := rfl

end TcpEffect
