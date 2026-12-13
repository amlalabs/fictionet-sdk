import TcpLayer.Lemmas.Frame.Fields

/-! # The frame of `RowMatchesInc.device_mss_sync`

The field reads the row's state, its send MSS, its Timestamps agreement and its
network. A step keeps it when it keeps the four-tuple, enters SYN-SENT only from
SYN-SENT without raising the send MSS, turns Timestamps on only where they were on,
and keeps the network (`device_mss_sync_frame`); `device_mss_sync_kept` is the case
of a step that keeps all three parts.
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

/-- `device_mss_sync` after a step that keeps the four-tuple and the network, enters
SYN-SENT only from SYN-SENT without raising the send MSS, and turns Timestamps on only
where they were on. -/
theorem device_mss_sync_frame (h : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (synSent : row'.state = .SynSent →
      row.state = .SynSent ∧ row'.agreed.send_mss.val ≤ row.agreed.send_mss.val)
    (stamps : row'.agreed.stamps = .On → row.agreed.stamps = .On)
    (network : row'.ends.network = row.ends.network) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' := by
  intro hft
  have old := h (four hft)
  refine ⟨fun hss => ?_, fun hon => ?_⟩
  · obtain ⟨hss0, hle⟩ := synSent hss
    have := old.1 hss0
    rw [network]
    omega
  · rw [network]
    exact old.2 (stamps hon)

/-- `device_mss_sync` after a step that keeps the row's state, agreement and ends. -/
theorem device_mss_sync_kept (h : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc)
    (state : row'.state = row.state) (agreed : row'.agreed = row.agreed)
    (ends : row'.ends = row.ends) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' :=
  device_mss_sync_frame h (by rw [state]; exact id)
    (fun hss => ⟨state ▸ hss, by rw [agreed]⟩) (by rw [agreed]; exact id) (by rw [ends])

/-- `device_mss_sync` of a row outside SYN-SENT with Timestamps off. -/
theorem device_mss_sync_of_off (hss : row'.state ≠ .SynSent)
    (stamps : row'.agreed.stamps = .Off) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' :=
  fun _ => ⟨fun h => absurd h hss, fun h => by rw [stamps] at h; cases h⟩

end

end TcpLayerTopFrame
