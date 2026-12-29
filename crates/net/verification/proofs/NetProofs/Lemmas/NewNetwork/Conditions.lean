import NetProofs.Acceptance.NewNetwork
import NetProofs.Lemmas.Calls.Interface
import NetProofs.Top.Calls.SetOf

/-! # The conditions of the statement are the ones `Builder::build` checks -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetAccept

theorem etherOf_eq (hardware : fictionet_net.address.HardwareAddress) : NetCalls.macOf hardware = etherOf hardware := by
  cases hardware <;> rfl

theorem station_iff (a : Std.Array U8 6#usize) : LinkEffect.StationAddress a ↔
    (∃ first, a.val[0]? = some first ∧ first.val % 2 = 0) ∧ ∃ octet ∈ a.val, octet ≠ 0#u8 := by
  unfold LinkEffect.StationAddress
  simp

theorem serves_iff (caps : device.DeviceCapabilities) (hardware : fictionet_net.address.HardwareAddress) :
    StackGlue.Poll.DeviceSuits caps (NetCalls.macOf hardware) ↔ Serves caps hardware := by
  constructor
  · rintro ⟨addressed, mtu, station⟩
    refine ⟨mtu, ?_, fun ether => ?_⟩
    · rintro a ether rfl
      exact (station_iff a).mp (station ether a rfl)
    · cases hardware
      · cases addressed ether
      · exact ⟨_, rfl⟩
  · rintro ⟨mtu, station, addressed⟩
    refine ⟨fun ether => ?_, mtu, fun ether a is => (station_iff a).mpr (station a ether ?_)⟩
    · obtain ⟨_, rfl⟩ := addressed ether
      rfl
    · cases hardware <;> cases is
      rfl

theorem numbered_iff (cfg : sockets.layout.SocketConfig) : NetCalls.Numbered cfg ↔ RowsNumbered cfg :=
  ⟨fun ⟨resets, connections, sockets⟩ => ⟨connections, sockets, resets⟩,
    fun ⟨connections, sockets, resets⟩ => ⟨resets, connections, sockets⟩⟩

end NetAccept
