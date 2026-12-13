import TcpLayer.Lemmas.Frame.Fields

/-! # The frame of `RowMatchesInc.device_mss_sync`

The field reads the row's four-tuple, its send MSS, its Timestamps agreement and its
network. A step keeps it when it keeps the four-tuple, the Timestamps agreement and the
network and does not raise the send MSS (`device_mss_sync_frame`); `device_mss_sync_kept`
is the case of a step that keeps the agreement and the ends. `device_mss_sync_of_agreed`
gives it from `agreed_sync`'s bound and a nonzero send MSS (the arrival's send room).
`stamps_device_mss` reads the Timestamps room off it: 32 octets within MMS_S.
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

/-- `device_mss_sync` after a step that keeps the four-tuple, the Timestamps agreement and
the network, and does not raise the send MSS. -/
theorem device_mss_sync_frame (h : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (sendMss : row'.agreed.send_mss.val ≤ row.agreed.send_mss.val)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (network : row'.ends.network = row.ends.network) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' := by
  intro hft
  have old : row.agreed.send_mss.val + (match row.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val := h (four hft)
  show row'.agreed.send_mss.val + (match row'.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row'.ends.network deviceMtu).val
  rw [network, stamps]
  omega

/-- `device_mss_sync` after a step that keeps the row's agreement and ends. -/
theorem device_mss_sync_kept (h : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : row'.agreed = row.agreed) (ends : row'.ends = row.ends) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' :=
  device_mss_sync_frame h four (by rw [agreed]) (by rw [agreed]) (by rw [ends])

/-- `device_mss_sync` from `agreed_sync`'s bound on the send MSS and a nonzero send MSS. -/
theorem device_mss_sync_of_agreed {sendMss : Nat}
    (bound : HasFourTuple row'.state →
      row'.agreed.send_mss.val ≤ min sendMss (TcpEffect.deviceMss row'.ends.network deviceMtu).val -
        (match row'.agreed.stamps with | .On => 12 | .Off => 0))
    (room : HasFourTuple row'.state → row'.agreed.send_mss ≠ 0#u64) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' := by
  intro hft
  have b := bound hft
  have pos : row'.agreed.send_mss.val ≠ 0 := fun z => room hft (UScalar.eq_of_val_eq (by simpa using z))
  show row'.agreed.send_mss.val + (match row'.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row'.ends.network deviceMtu).val
  cases hs : row'.agreed.stamps <;> simp only [hs] at b ⊢ <;> omega

/-- `device_mss_sync` of a row with Timestamps off whose send MSS is at most the device MSS. -/
theorem device_mss_sync_of_off
    (sendMss : HasFourTuple row'.state →
      row'.agreed.send_mss.val ≤ (TcpEffect.deviceMss row'.ends.network deviceMtu).val)
    (stamps : HasFourTuple row'.state → row'.agreed.stamps = .Off) :
    Fld.device_mss_sync.holds deviceMtu lwB' lwE' l' nm' row' inc' := by
  intro hft
  show row'.agreed.send_mss.val + (match row'.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row'.ends.network deviceMtu).val
  rw [stamps hft]
  exact sendMss hft

/-- The send MSS is at most the device MSS. -/
theorem send_mss_le_device (h : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) :
    row.agreed.send_mss.val ≤ (TcpEffect.deviceMss row.ends.network deviceMtu).val := by
  have b : row.agreed.send_mss.val + (match row.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val := h hft
  omega

/-- With Timestamps agreed, the device MSS holds the option's 12 octets. -/
theorem stamps_device_mss (h : Fld.device_mss_sync.holds deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (on : row.agreed.stamps = .On) :
    12 ≤ (TcpEffect.deviceMss row.ends.network deviceMtu).val := by
  have b : row.agreed.send_mss.val + (match row.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val := h hft
  simp only [on] at b
  omega

end

end TcpLayerTopFrame
