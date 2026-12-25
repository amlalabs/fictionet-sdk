import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Stream.SendRoom
import TcpLayer.Effect.Stream.WriteSendAt

/-! # A SEND in place does not read the device MTU

`write_send_at` and `send_room` run the same on a host with another device MTU: the same answer, and the
host after it differs in that MTU alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}

theorem write_send_at_any_mtu {now : U64} {place : Usize} {data : Slice U8}
    {answer : core.result.Result Usize fictionet_interface_streams.tcp.TcpError}
    (ran : stream.Tcp.write_send_at mem s now place data = ok (answer, s')) (mtu : U32) :
    stream.Tcp.write_send_at mem { s with device_mtu := mtu } now place data =
      ok (answer, { s' with device_mtu := mtu }) :=
  TcpEffect.write_send_at_any_mtu mem ran mtu

private theorem named_any_mtu {nm : fictionet_interface_streams.tcp.TcpName} {row : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow}
    (named : stream.Tcp.named_mut mem s nm = ok (row, back)) (mtu : U32) :
    ∃ back', stream.Tcp.named_mut mem { s with device_mtu := mtu } nm = ok (row, back') := by
  cases (TcpEffect.named_mut_effect mem s nm row back).mp named with
  | missing lookup => exact ⟨_, (TcpEffect.named_mut_effect _ _ _ _ _).mpr (.missing lookup)⟩
  | stale lookup expired => exact ⟨_, (TcpEffect.named_mut_effect _ _ _ _ _).mpr (.stale lookup expired)⟩
  | live lookup current => exact ⟨_, (TcpEffect.named_mut_effect _ _ _ _ _).mpr (.live lookup current)⟩

theorem send_room_any_mtu {nm : fictionet_interface_streams.tcp.TcpName} {runs : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (ran : stream.Tcp.send_room mem s nm = ok (runs, back)) (mtu : U32) :
    ∃ back', stream.Tcp.send_room mem { s with device_mtu := mtu } nm = ok (runs, back') := by
  cases (TcpEffect.send_room_effect mem s nm runs back).mp ran with
  | missing named =>
    obtain ⟨_, again⟩ := named_any_mtu named mtu
    exact ⟨_, (TcpEffect.send_room_effect _ _ _ _ _).mpr (.missing again)⟩
  | live named free =>
    obtain ⟨_, again⟩ := named_any_mtu named mtu
    exact ⟨_, (TcpEffect.send_room_effect _ _ _ _ _).mpr (.live again free)⟩

end TcpTop
