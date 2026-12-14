import TcpLayer.Lemmas.Frame.Fields

/-! # The frame of `RowMatchesInc.v6_device`

The field reads the row's four-tuple and its network. A step keeps it when it makes
a row live only where it was live and keeps the network (`v6_device_frame`);
`v6_device_kept` is the case of a step that keeps the state and the ends.
`v6_device_of_device` gives it for a row seated on a network the device carries.
`RowMatchesInc.v6_version` reads it off a matched row: an IPv6 pair runs on a device
MTU of 0 or at least 1280 octets, which carries the 32 octets of a timestamped header
(`tcpDeviceMms_ge_32_of_range`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

section
variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB lwB' : PoolProofs.Lawful bR bM} {lwE lwE' : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- `v6_device` after a step that makes a row live only where it was live and keeps its
network. -/
theorem v6_device_frame (h : HasFourTuple row.state → TcpEffect.V6Device row.ends.network deviceMtu)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (network : row'.ends.network = row.ends.network) :
    HasFourTuple row'.state → TcpEffect.V6Device row'.ends.network deviceMtu := by
  intro hft
  show TcpEffect.V6Device row'.ends.network deviceMtu
  rw [network]
  exact h (four hft)

/-- `v6_device` after a step that keeps the row's state and ends. -/
theorem v6_device_kept (h : HasFourTuple row.state → TcpEffect.V6Device row.ends.network deviceMtu)
    (state : row'.state = row.state) (ends : row'.ends = row.ends) :
    HasFourTuple row'.state → TcpEffect.V6Device row'.ends.network deviceMtu :=
  v6_device_frame h (by rw [state]; exact id) (by rw [ends])

/-- `v6_device` of a row on a network the device carries. -/
theorem v6_device_of_device (h : TcpEffect.V6Device row'.ends.network deviceMtu) :
    HasFourTuple row'.state → TcpEffect.V6Device row'.ends.network deviceMtu :=
  fun _ => h

/-- A pair's IPv6 network on a device that carries the pair's ends runs at a device MTU of
0 or at least 1280 octets. -/
theorem v6_version_of_ends {e : conn.Ends} {net : Network}
    (device : TcpEffect.V6Device e.network deviceMtu)
    (hnet : network (endsToPair e) = some net) :
    net.version = .v6 → deviceMtu = 0#u32 ∨ 1280 ≤ deviceMtu.val := by
  intro hv6
  cases hn : e.network with
  | V4 a b =>
    simp [endsToPair, hn, network] at hnet
    subst hnet
    simp [Network.version] at hv6
  | V6 a b =>
    rw [hn] at device
    exact device

end

end TcpLayerTopFrame

namespace TcpLayerTopInv

variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A matched live row on an IPv6 pair runs at a device MTU of 0 or at least 1280 octets
(`v6_device`, RFC 8200 section 5). -/
theorem RowMatchesInc.v6_version (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) {net : Network} (hnet : network inc.pair = some net) :
    net.version = .v6 → deviceMtu = 0#u32 ∨ 1280 ≤ deviceMtu.val :=
  TcpLayerTopFrame.v6_version_of_ends (hm.v6_device four) (by rw [hm.pair_eq four]; exact hnet)

end TcpLayerTopInv
