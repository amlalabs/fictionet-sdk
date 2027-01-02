import TcpLayer.Top.Calls.AnyMtu
import TcpLayer.Top.Calls.OpenKeeps
import TcpLayer.Top.Calls.RowOver
import TcpLayer.Top.DeviceMtu.Write

/-! # A row that a settlement kept

`Tcp::settle` keeps a row that has something left or a report to pull. Where a later pull answers that there is no report,
the row has something left. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s after host there next : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {at_ : Usize}
  {row : conn.Conn Bf Rn} {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- `s` is the host at the settlement, `host` one that still has the row, with the relation at the device's MTU. -/
theorem settle_kept_left (rel : TcpRel mem laws config key cookieKey deviceMtu there l h)
    (mtu : Tcp.set_device_mtu mem host deviceMtu = ok there) {now : U64}
    (none_ : (tcpTakes mem).pull host now = ok (.Nothing, next)) (held : SlotSome mem host at_ row)
    (run : settleWith mem memoryOf s at_ sizes = ok (false, after))
    (sized : SettleSized mem memoryOf sizes) (fits : LengthsFit sizes) (slot : SlotSome mem s at_ row) : ¬ RowOver row := by
  obtain ⟨_, none_⟩ := (pull_any_mtu now).ran mtu none_
  obtain rfl := TcpDeviceMtu.tcp_set_device_mtu_eq.mp mtu
  exact (settle_left laws run sized fits slot).2 (NoReports.of_pull rel (clock := host.clock) none_ _ _ held)

#print axioms settle_kept_left

end TcpTop
