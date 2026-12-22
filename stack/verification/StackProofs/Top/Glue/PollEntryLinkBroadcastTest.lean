import StackProofs.Top.Glue.PollEntryLinkConfigNative
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Form.Broadcasts

/-! # The Link's broadcast test is the form's -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- Under `ArpBroadcastsAgree`, native `Link.broadcast4` matches
`Station.Config.isIpv4Broadcast` (and `isIpv4BroadcastBool`) on every `U32`. -/
theorem broadcast4_iff_station_isIpv4Broadcast {s : StackDriven.LinkState}
    {sc : _root_.Link.Station.Config}
    (hagree : ArpBroadcastsAgree s sc) (address : U32) :
    Link.broadcast4 StackEffect.Tx.linkMem s address = ok (isIpv4BroadcastBool sc (bytes4 address)) := by
  obtain ⟨r, hr, hiff⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s s.ipv4_broadcasts.to_slice rfl address)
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
  unfold _root_.Link.Station.Config.isIpv4Broadcast
  constructor
  · rintro (rfl | ⟨h3, hmem⟩)
    · exact Or.inl (hmax.mpr rfl)
    · exact Or.inr ⟨_, _, _, _, hbytes, hlow.mpr h3, (hagree address h3).mpr hmem⟩
  · rintro (hlim | ⟨a, b, d, last, heq, hmod, hmem⟩)
    · exact Or.inl (hmax.mp hlim)
    · have hlast : last = _root_.Link.ofWire (Wire.byte address.val) := by
        rw [hbytes] at heq; cases heq; rfl
      have h3 : (address &&& 3#u32) = 3#u32 := hlow.mp (hlast ▸ hmod)
      exact Or.inr ⟨h3, (hagree address h3).mp hmem⟩

#print axioms broadcast4_iff_station_isIpv4Broadcast

end StackGlue.Poll
