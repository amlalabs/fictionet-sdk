import TcpLayer.Top.CallForm.CookieClosedRows
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Effect.Tcp.StepClock

/-! # The device MTU on a host whose rows are all CLOSED

The device MTU reaches the general receive path only through the cookie
SYN,ACK's MSS (`cookie_overflow`), a confirmed cookie's seating, a TIME-WAIT
handoff and a listener's reset test. On a host whose rows are all CLOSED no
row matches a segment (`find_for_closed`) and no listener answers a cookie
(`cookie_overflow_closed`), so the general path at any device MTU is the one
at zero (`take_general_with_mtu_closed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

theorem take_general_looked_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) (mtu : U32) :
    Tcp.take_general_looked mem s net bytes syns ce now mtu .Unlooked =
      Tcp.take_general_looked mem s net bytes syns ce now 0#u32 .Unlooked := by
  unfold Tcp.take_general_looked
  simp only [find_for_closed hRows s n hcl, cookie_overflow_closed hRows s n hcl, bind_ok]

theorem take_general_with_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) (mtu : U32) :
    Tcp.take_general_with_mtu mem s net bytes syns ce now mtu =
      Tcp.take_general mem s net bytes syns ce now := by
  have rows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  have hcl' : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n
      (TcpLayerStepClock.stepped s now).rows := rows ▸ hcl
  unfold Tcp.take_general Tcp.take_general_with_mtu
  rw [TcpLayerStepClock.step_clock_eq, bind_ok, bind_ok]
  exact take_general_looked_mtu_closed hRows _ n hcl' net bytes syns ce _ mtu

end TcpLayerTop
