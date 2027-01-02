import FictionetLayerTcp.Groups.user_invalid_remote
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.Tcp.HasMemory
import FictionetLayerTcp.Groups.Tcp_host_open_active
import FictionetLayerTcp.Groups.user_Conn_open_active
import FictionetLayerTcp.Groups.user_Conn_open_active_on_device
import FictionetLayerTcp.Groups.user_Conn_open_active_refusal
import FictionetLayerTcp.Groups.user_Conn_open_active_with_mtu

/-! # `Tcp::host_open_active`, the one place proofs read it

`Tcp.host_open_active_eq` states the call as the translation writes it. It
is the only proof that unfolds `fictionet_layer_tcp.Tcp.host_open_active`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `open_active_on_device` is `open_active_with_mtu` at every MTU: at `0` it
calls `open_active`, which is `open_active_with_mtu` at `0`. -/
theorem open_active_on_device_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (ends : conn.Ends) (now generation : U64) (mtu : U32) :
    user.Conn.open_active_on_device iR iM eR eM c ends now generation mtu =
      user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu := by
  unfold user.Conn.open_active_on_device
  split
  · rename_i h; subst h; rfl
  · rfl

/-- `Tcp::host_open_active` as the translation writes it. -/
theorem Tcp.host_open_active_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (row : Std.Usize) (local_address : fictionet_core.addresses.Address) (local_port : Std.U16) (remote_address : fictionet_core.addresses.Address) (remote_port : Std.U16) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.host_open_active memoryMemoryInst self now row
      (local_address, local_port) (remote_address, remote_port) mtu =
      ((do
      let o ← network_of local_address remote_address
      match o with
      | none =>
        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
          fictionet_interface_streams.tcp.TcpError.InvalidRemote, self)
      | some network =>
        let b ← Tcp.has_memory memoryMemoryInst self row
        if b
        then
          let b1 ←
            Tcp.ends_in_use memoryMemoryInst self row
              { network, local_port, remote_port }
          if b1
          then
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
              fictionet_interface_streams.tcp.TcpError.ConnectionAlreadyExists,
              self)
          else
            let o1 ←
              memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
                self.rows row
            match o1 with
            | none =>
              let b2 ← Tcp.row_reusable memoryMemoryInst self row
              if b2
              then
                if deviceMss network mtu = 0#u64
                then
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                    fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                    self)
                else
                  if local_port = 0#u16
                  then
                    ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                      fictionet_interface_streams.tcp.TcpError.ConnectionIllegal,
                      self)
                  else
                    let i1 ←
                      Tcp.resets_first memoryMemoryInst self row
                        { network, local_port, remote_port }
                    let s ←
                      memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                        self.owed
                    let i2 := Slice.len s
                    let i3 ← i2 - self.owed_len
                    if i1 > i3
                    then
                      ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                        fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                        self)
                    else
                      let self1 ←
                        Tcp.flush_resets_first memoryMemoryInst self row
                          { network, local_port, remote_port } true
                      let generation ← self1.generation + 1#u64
                      let (o2, row_mut_back) ←
                        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                          self1.rows row
                      match o2 with
                      | none =>
                        let t := row_mut_back none
                        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                          fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                          { self1 with rows := t })
                      | some c =>
                        let (r, c1) ←
                          user.Conn.open_active_on_device
                            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                            c { network, local_port, remote_port } now generation
                            mtu
                        match r with
                        | core.result.Result.Ok _ =>
                          let t := row_mut_back (some c1)
                          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named
                            { row, generation },
                            {
                              self1
                                with
                                rows := t, generation, text_untimed := true
                            })
                        | core.result.Result.Err e =>
                          let te ← tcp_error_of e
                          let t := row_mut_back (some c1)
                          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                            te, { self1 with rows := t })
              else
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                  self)
            | some c =>
              let (s, b2) ←
                match c.incarnation.state with
                | conn.State.Closed => ok (conn.State.Closed, false)
                | conn.State.Listen => ok (conn.State.Listen, true)
                | conn.State.SynSent => ok (conn.State.SynSent, false)
                | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                | conn.State.Established => ok (conn.State.Established, false)
                | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                | conn.State.Closing => ok (conn.State.Closing, false)
                | conn.State.LastAck => ok (conn.State.LastAck, false)
                | conn.State.TimeWait => ok (conn.State.TimeWait, false)
              if b2
              then
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                  self)
              else
                let o2 ←
                  user.Conn.open_active_refusal
                    { c with incarnation := { c.incarnation with state := s } }
                    { network, local_port, remote_port }
                match o2 with
                | none =>
                  let b3 ← Tcp.row_reusable memoryMemoryInst self row
                  if b3
                  then
                    if deviceMss network mtu = 0#u64
                    then
                      ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                        fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                        self)
                    else
                      if local_port = 0#u16
                      then
                        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                          fictionet_interface_streams.tcp.TcpError.ConnectionIllegal,
                          self)
                      else
                        let i1 ←
                          Tcp.resets_first memoryMemoryInst self row
                            { network, local_port, remote_port }
                        let s1 ←
                          memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                            self.owed
                        let i2 := Slice.len s1
                        let i3 ← i2 - self.owed_len
                        if i1 > i3
                        then
                          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                            fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                            self)
                        else
                          let self1 ←
                            Tcp.flush_resets_first memoryMemoryInst self row
                              { network, local_port, remote_port } true
                          let generation ← self1.generation + 1#u64
                          let (o3, row_mut_back) ←
                            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                              self1.rows row
                          match o3 with
                          | none =>
                            let t := row_mut_back none
                            ok
                              (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                              fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                              { self1 with rows := t })
                          | some c1 =>
                            let (r, c2) ←
                              user.Conn.open_active_on_device
                                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                                c1 { network, local_port, remote_port } now
                                generation mtu
                            match r with
                            | core.result.Result.Ok _ =>
                              let t := row_mut_back (some c2)
                              ok
                                (fictionet_interface_streams.tcp.TcpHostAnswer.Named
                                { row, generation },
                                {
                                  self1
                                    with
                                    rows := t, generation, text_untimed := true
                                })
                            | core.result.Result.Err e =>
                              let te ← tcp_error_of e
                              let t := row_mut_back (some c2)
                              ok
                                (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                                te, { self1 with rows := t })
                  else
                    ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                      fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                      self)
                | some e =>
                  let te ← tcp_error_of e
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te,
                    self)
        else
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.InsufficientResources, self)
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := by
  simp only [fictionet_layer_tcp.Tcp.host_open_active, device_mss_eq, bind_ok]
  rfl

end TcpEffect
