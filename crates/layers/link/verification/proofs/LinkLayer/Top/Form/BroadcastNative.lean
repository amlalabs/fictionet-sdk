import LinkLayer.Effect.Constants
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Form.Broadcasts

/-! # The Link's broadcast test is the form's -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Under `ArpBroadcastsAgree`, native `Link.broadcast_hop4` matches
`Station.Config.isIpv4Broadcast` (and `isIpv4BroadcastBool`) on every `U32`. -/
theorem broadcast_hop4_iff_station_isIpv4Broadcast {s : lm.State}
    {sc : _root_.Link.Station.Config}
    (hagree : ArpBroadcastsAgree s sc) (address : U32) :
    Link.broadcast_hop4 lm.mem s address = ok (isIpv4BroadcastBool sc (bytes4 address)) := by
  obtain ⟨r, hr, hiff⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.broadcast_hop4_spec lm.mem s s.ipv4_broadcasts.to_slice rfl address)
  rw [hr]; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [hiff, isIpv4BroadcastBool_eq_true_iff]
  simp only [Array.val_to_slice]
  have hbytes : bytes4 address =
      [_root_.Link.ofWire (Wire.byte (address.val / 256 ^ 3)),
       _root_.Link.ofWire (Wire.byte (address.val / 256 ^ 2)),
       _root_.Link.ofWire (Wire.byte (address.val / 256)),
       _root_.Link.ofWire (Wire.byte address.val)] := by
    simp [bytes4, Wire.beBytes]
  have hmask : (address &&& 3#u32).val = address.val % 4 := by
    rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hlow : (_root_.Link.ofWire (Wire.byte address.val)).toNat % 4 = 3 ↔
      (address &&& 3#u32) = 3#u32 := by
    rw [LinkStationSend.ofWire_toNat, Wire.byte_val]
    constructor
    · intro h; apply UScalar.eq_of_val_eq; rw [hmask]; change address.val % 4 = 3; omega
    · intro h; have hv := congrArg UScalar.val h; rw [hmask] at hv; change address.val % 4 = 3 at hv; omega
  have hmax : bytes4 address = [255, 255, 255, 255] ↔ address = core.num.U32.MAX := by
    rw [← show bytes4 core.num.U32.MAX = [255, 255, 255, 255] by decide]
    exact ⟨bytes4_inj, congrArg bytes4⟩
  have hlocal : bytes4 address = [169, 254, 255, 255] ↔ address = LINK_LOCAL_BROADCAST := by
    rw [← show bytes4 LINK_LOCAL_BROADCAST = [169, 254, 255, 255] by
      rw [LinkEffect.link_local_broadcast_eq]; decide]
    exact ⟨bytes4_inj, congrArg bytes4⟩
  unfold _root_.Link.Station.Config.isIpv4Broadcast
  constructor
  · rintro (h | ⟨h3, hmem⟩ | h)
    · exact Or.inl (hmax.mpr h)
    · exact Or.inr (Or.inr ⟨_, _, _, _, hbytes, hlow.mpr h3, (hagree.mem address).mpr hmem⟩)
    · exact Or.inr (Or.inl (hlocal.mpr h))
  · rintro (hlim | hloc | ⟨a, b, d, last, heq, hmod, hmem⟩)
    · exact Or.inl (hmax.mp hlim)
    · exact Or.inr (Or.inr (hlocal.mp hloc))
    · have hlast : last = _root_.Link.ofWire (Wire.byte address.val) := by
        rw [hbytes] at heq; cases heq; rfl
      have h3 : (address &&& 3#u32) = 3#u32 := hlow.mp (hlast ▸ hmod)
      exact Or.inr (Or.inl ⟨h3, (hagree.mem address).mp hmem⟩)

end LinkLayerForm
