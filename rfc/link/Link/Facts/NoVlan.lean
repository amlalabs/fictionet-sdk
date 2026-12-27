import Link.Facts.WireFormat
import Link.Spec.Wire.NoVlan

/-! # What a frame carries, by its octets -/

set_option autoImplicit false

namespace Link.Eth

/-- A frame that is received can be read once its header is whole, with no limit on its length. -/
private theorem header_read {b : Bytes} {f : Frame} (received : Receives b (.ok f)) :
    decodeLeast (headerSize b) .envelope false b = .ok f := by
  obtain ⟨limit, enforce, read | read⟩ := received <;> [unfold decodeFor at read; skip] <;>
    unfold decodeLeast at read ⊢ <;> unfold headerSize at * <;> grind [minFrameNoFcs]

/-- A frame carries what the receive rules read of it, when it is on no VLAN and has one tag at most. -/
theorem carried_iff {b : Bytes} {type : Nat} {data : Bytes} :
    carried b = some (type, data) ↔
      ∃ f, Receives b (.ok f) ∧ f.NoVlan ∧ f.payload = .typed type data ∧ type ≠ tpidCTag := by
  constructor
  · intro is
    unfold carried at is
    split at is
    · cases is
    rename_i f read
    split at is
    · cases is
    rename_i typed
    split at is
    · rename_i taken
      cases is
      exact ⟨f, ⟨.envelope, false, .inr read⟩, taken.1, typed, taken.2⟩
    · cases is
  · rintro ⟨f, received, free, typed, one⟩
    simp [carried, header_read received, typed, free, one]

/-- With no tag: the type is at octet 12 and the packet begins at octet 14. -/
theorem carried_untagged {b : Bytes} (whole : 14 ≤ b.length) (typed : minType ≤ be16At b 12)
    (untagged : be16At b 12 ≠ tpidCTag) : carried b = some (be16At b 12, b.drop 14) := by
  have : ¬ be16At b 12 ≤ maxClientData := by unfold minType at typed; unfold maxClientData; omega
  simp [carried, decodeLeast, headerSize, untagged, Nat.not_lt.mpr whole, Nat.not_lt.mpr typed, this, Frame.NoVlan]

private theorem vid_zero (b : Bytes) : (tciOf (byteAt b 14) (byteAt b 15)).vid = 0 ↔ be16At b 14 % 4096 = 0 := by
  have : byteAt b 15 < 256 := UInt8.toNat_lt _
  simp only [Fin.ext_iff, tciOf, Fin.val_zero, be16At, Nat.reduceAdd]
  omega

/-- With a tag of VLAN number 0: the type is at octet 16 and the packet begins at octet 18. -/
theorem carried_priority {b : Bytes} (whole : 18 ≤ b.length) (tagged : be16At b 12 = tpidCTag)
    (zero : be16At b 14 % 4096 = 0) (typed : minType ≤ be16At b 16) (one : be16At b 16 ≠ tpidCTag) :
    carried b = some (be16At b 16, b.drop 18) := by
  have : ¬ be16At b 16 ≤ maxClientData := by unfold minType at typed; unfold maxClientData; omega
  simp [carried, decodeLeast, headerSize, tagged, Nat.not_lt.mpr whole, Nat.not_lt.mpr typed, this, Frame.NoVlan,
    (vid_zero b).mpr zero, one, reservedVid]

/-- With a tag of another VLAN number: nothing. -/
theorem carried_of_vlan {b : Bytes} (tagged : be16At b 12 = tpidCTag) (vlan : be16At b 14 % 4096 ≠ 0) : carried b = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  rintro ⟨type, data⟩ is
  obtain ⟨f, received, free, -, -⟩ := carried_iff.mp is
  have read := header_read received
  unfold decodeLeast at read
  exact vlan ((vid_zero b).mp (free _ (by grind)))

end Link.Eth
