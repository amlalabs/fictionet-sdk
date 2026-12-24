import StackProofs.Top.Accept.KeepsTcpClose
import StackProofs.Top.Accept.KeepsTcpRefused
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsTcpClose

/-! # `removeTcp`, `releaseTcp` and `abortTcp`, whatever they answer

For each: it tells its caller what is true of the records (`TellsCall`), and it keeps the ledger (`KeepsProgram`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem tellsCall_removeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    TellsCall codeOffsets s (PublicCall.removeTcp (p := p) (before := before) handle minted answer next ran) := by
  cases answer with
  | Ok done =>
    obtain ⟨_, named, -⟩ := public_tcp_remove_calls (laws := p.storage.tcpLayer) (mtu := 0#u32) (timed := true)
      p.storage.tcpLayer.rows ran
    exact tellsCall_tcp named fun _ step stands _ _ reached _ =>
      ⟨_, tellsTcp_remove_ok stands minted reached ran named rfl rfl step⟩
  | Err e => exact tellsCall_removeTcp_refused handle minted e next ran

theorem keepsProgram_removeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    KeepsProgram codeOffsets s (PublicCall.removeTcp (p := p) (before := before) handle minted answer next ran) := by
  cases answer with
  | Ok done => exact keepsProgram_removeTcp_ok handle minted next ran
  | Err e => exact keepsProgram_removeTcp_refused handle minted e next ran

theorem tellsCall_releaseTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    TellsCall codeOffsets s (PublicCall.releaseTcp (p := p) (before := before) handle minted answer next ran) := by
  cases answer with
  | Ok done =>
    obtain ⟨_, named, -⟩ := public_tcp_release_calls (laws := p.storage.tcpLayer) (mtu := 0#u32) (timed := true)
      p.storage.tcpLayer.rows ran
    exact tellsCall_tcp named fun _ step stands _ _ reached _ =>
      ⟨_, tellsTcp_release_ok stands minted reached ran named rfl rfl step⟩
  | Err e => exact tellsCall_releaseTcp_refused handle minted e next ran

theorem keepsProgram_releaseTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
    KeepsProgram codeOffsets s (PublicCall.releaseTcp (p := p) (before := before) handle minted answer next ran) := by
  cases answer with
  | Ok done => exact keepsProgram_releaseTcp_ok handle minted next ran
  | Err e => exact keepsProgram_releaseTcp_refused handle minted e next ran

theorem tellsCall_abortTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
    TellsCall codeOffsets s (PublicCall.abortTcp (p := p) (before := before) handle minted answer next ran) := by
  cases answer with
  | Ok done =>
    obtain ⟨_, named, -⟩ := public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
      (opens := fun _ => True) (timed := true) p.storage.tcpLayer.rows ran
    exact tellsCall_tcp named fun _ step stands _ _ reached _ =>
      ⟨_, tellsTcp_abort_ok stands minted reached ran named rfl rfl step⟩
  | Err e => exact tellsCall_abortTcp_refused handle minted e next ran

theorem keepsProgram_abortTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
    KeepsProgram codeOffsets s (PublicCall.abortTcp (p := p) (before := before) handle minted answer next ran) := by
  cases answer with
  | Ok done => exact keepsProgram_abortTcp_ok handle minted next ran
  | Err e => exact keepsProgram_abortTcp_refused handle minted e next ran

#print axioms tellsCall_removeTcp
#print axioms keepsProgram_removeTcp
#print axioms tellsCall_releaseTcp
#print axioms keepsProgram_releaseTcp
#print axioms tellsCall_abortTcp
#print axioms keepsProgram_abortTcp

end StackAccept
