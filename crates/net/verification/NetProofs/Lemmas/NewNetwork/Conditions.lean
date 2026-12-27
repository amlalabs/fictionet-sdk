import IpLayer.Top.DataIn
import NetProofs.Acceptance.NewNetwork
import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Lemmas.Calls.Interface
import NetProofs.Top.Calls.SetOf

/-! # The conditions of the statement are the ones `Builder::build` checks -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetAccept

theorem etherOf_eq (hardware : fictionet_net.wire.HardwareAddress) : NetCalls.macOf hardware = etherOf hardware := by
  cases hardware <;> rfl

theorem ports_iff (config : NetConfig) (limits : NetLimits) :
    NetCalls.HasPorts config limits ↔ PortsGiven config limits := by
  unfold NetCalls.HasPorts PortsGiven
  cases config.udp_ports <;> simp

/-- The IP MTU of the statement is the one the interface uses. -/
theorem uses_mtu_iff (R MB : Usize) (caps : device.DeviceCapabilities) (hardware : fictionet_net.wire.HardwareAddress)
    (mtu : Nat) : UsesMtu R MB caps hardware mtu ↔ mtu = StackGlue.Poll.usedMtu R MB caps (NetCalls.macOf hardware) := by
  obtain ⟨most, run, val⟩ := StackDifftest.arena_mtu_val R MB
  have same : UsesMtu R MB caps hardware mtu ↔ ∃ most, arena_mtu R MB = ok most ∧
      mtu = min most.val (StackGlue.Poll.deviceMtu caps (NetCalls.macOf hardware)) := by
    unfold UsesMtu StackGlue.Poll.deviceMtu
    cases caps.medium <;> cases hardware <;> rfl
  rw [same, StackGlue.Poll.usedMtu, ← val, Nat.min_comm]
  exact ⟨fun ⟨_, other, is⟩ => Library.ok_inj (other.symm.trans run) ▸ is, fun is => ⟨most, run, is⟩⟩

theorem station_iff (a : Std.Array U8 6#usize) : LinkEffect.StationAddress a ↔
    (∃ first, a.val[0]? = some first ∧ first.val % 2 = 0) ∧ ∃ octet ∈ a.val, octet ≠ 0#u8 := by
  unfold LinkEffect.StationAddress
  simp

theorem serves_iff (R MB : Usize) (caps : device.DeviceCapabilities) (hardware : fictionet_net.wire.HardwareAddress) :
    StackGlue.Poll.DeviceSuits R MB caps (NetCalls.macOf hardware) ↔ Serves R MB caps hardware := by
  obtain ⟨data, run, val⟩ := IpEffect.data_in_val R
  have most : StackGlue.Poll.usedMtu R MB caps (NetCalls.macOf hardware) ≤ MB.val / 4 := by
    unfold StackGlue.Poll.usedMtu StackDifftest.arenaMtu
    omega
  constructor
  · rintro ⟨mtu, station, holds, message, whole, whole6⟩
    rw [← val] at whole whole6
    refine ⟨_, data, (uses_mtu_iff R MB caps hardware _).mpr rfl, run, mtu, whole, fun six => ?_, message, ?_⟩
    · have := whole6 six
      omega
    · rintro a ether rfl
      exact (station_iff a).mp (station ether a rfl)
  · rintro ⟨mtu, other, uses, otherRun, least, whole, whole6, message, station⟩
    obtain rfl := Library.ok_inj (otherRun.symm.trans run)
    obtain rfl := (uses_mtu_iff R MB caps hardware mtu).mp uses
    refine ⟨least, fun ether a is => (station_iff a).mpr (station a ether ?_), most, message, val ▸ whole, fun six => ?_⟩
    · cases hardware <;> cases is
      rfl
    · have := whole6 six
      omega

theorem fits_iff (cfg : sockets.layout.SocketConfig) : StackTop.SocketLayout.Fits cfg ↔ Fits cfg := by
  unfold StackTop.SocketLayout.Fits StackTop.SocketLayout.rowRuns Fits
  constructor
  · rintro ⟨bytes, allBytes, _, runs, allRuns, queues, metas, octets⟩
    exact ⟨allBytes, allRuns, bytes, runs, queues, metas, octets⟩
  · rintro ⟨allBytes, allRuns, bytes, runs, queues, metas, octets⟩
    exact ⟨bytes, allBytes, by omega, runs, allRuns, queues, metas, octets⟩

theorem room_iff (cfg : sockets.layout.SocketConfig) : NetCalls.MemoryGiven cfg ↔ Room cfg := by
  constructor
  · rintro ⟨⟨table, row⟩, owed, entries, ⟨udpTable, udpRow⟩, udpEntries⟩
    exact ⟨table, fun some => ⟨(row some).receive, (row some).send, (row some).early, (row some).sacked,
      (row some).flights⟩, owed, entries, udpTable, fun some => ⟨(udpRow some).entries, (udpRow some).payload⟩,
      udpEntries⟩
  · rintro ⟨table, row, owed, entries, udpTable, udpRow, udpEntries⟩
    exact ⟨⟨table, fun some => have ⟨receive, send, early, sacked, flights⟩ := row some
      ⟨receive, send, early, sacked, flights⟩⟩, owed, entries,
      ⟨udpTable, fun some => ⟨(udpRow some).1, (udpRow some).2⟩⟩, udpEntries⟩

theorem numbered_iff (cfg : sockets.layout.SocketConfig) : NetCalls.Numbered cfg ↔ RowsNumbered cfg :=
  ⟨fun ⟨resets, connections, sockets⟩ => ⟨connections, sockets, resets⟩,
    fun ⟨connections, sockets, resets⟩ => ⟨resets, connections, sockets⟩⟩

end NetAccept
