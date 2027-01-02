import FictionetLayerTcp.Groups.stream_Tcp_read_recv_at
import Library
import TcpLayer.Effect.Tcp.StepClock

/-! # A read by place does not read the device MTU

`read_recv_at` runs the same on a host with another device MTU: the same answer and the same octets, and the host after it
differs in that MTU alone. So it does not change it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (step_clock_eq stepped_eq)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}

theorem read_recv_at_any_mtu {now : U64} {place : Usize} {out filled : Slice U8} {answer}
    (ran : stream.Tcp.read_recv_at mem s now place out = ok (answer, s', filled)) (mtu : U32) :
    stream.Tcp.read_recv_at mem { s with device_mtu := mtu } now place out =
      ok (answer, { s' with device_mtu := mtu }, filled) := by
  unfold stream.Tcp.read_recv_at at ran ⊢
  simp only [step_clock_eq, stepped_eq, bind_ok, uncurry_apply_pair] at ran ⊢
  obtain ⟨⟨found, back⟩, place, ran⟩ := Library.bind_ok_inv ran
  rw [place, bind_ok]
  cases found with
  | none => cases Library.ok_inj ran; rfl
  | some row =>
    dsimp only [Std.uncurry] at ran ⊢
    repeat' first
      | (cases Library.ok_inj ran; rfl)
      | (obtain ⟨_, one, ran⟩ := Library.bind_ok_inv ran
         rw [one, bind_ok]
         try dsimp only [Std.uncurry] at ran ⊢)
      | (split at ran <;> rename_i is <;> first | rw [ite_eq_left is] | rw [ite_eq_right is])
      | (split at ran <;> cases Library.ok_inj ran <;> rfl)

theorem read_recv_at_keeps_mtu {now : U64} {place : Usize} {out filled : Slice U8} {answer}
    (ran : stream.Tcp.read_recv_at mem s now place out = ok (answer, s', filled)) : s'.device_mtu = s.device_mtu :=
  congrArg (·.2.1.device_mtu) (Library.ok_inj (ran.symm.trans (read_recv_at_any_mtu ran s.device_mtu)))

end TcpTop
