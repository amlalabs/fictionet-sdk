import StackProofs.Top.Glue.PollPublicUdpLifecycleAddGeneration
import StackProofs.Top.Glue.PollPublicUdpLifecycleSettled

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem row_u32_cast_back {slot : Usize} {row : U32} (hR32 : sockets.row_u32 slot = ok (some row)) :
    slot = UScalar.cast .Usize row := by
    have hSlotCast : slot = UScalar.cast .Usize row := by
      unfold sockets.row_u32 at hR32
      simp only [lift, Std.bind_ok] at hR32
      split at hR32
      · cases Library.ok_inj hR32
      · rename_i hNotGt
        have hRowEq : UScalar.cast UScalarTy.U32 slot = row := Option.some.inj (Library.ok_inj hR32)
        rw [← hRowEq]
        apply UScalar.eq_of_val_eq
        have hLeMax : slot.val ≤ core.num.U32.MAX.val := by
          have hB32 : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
            have hM32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
            rw [hM32]
            cases System.Platform.numBits_eq with
            | inl hnb => simp [UScalarTy.numBits, hnb]
            | inr hnb => simp [UScalarTy.numBits, hnb]
          have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = core.num.U32.MAX.val := by
            rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hB32]
          have : ¬ (slot.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val) := hNotGt
          omega
        have h1 : (UScalar.cast UScalarTy.U32 slot : U32).val = slot.val := by
          have h32 : 2 ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
          have hM32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
          rw [UScalar.cast_val_eq, h32, Nat.mod_eq_of_lt (by omega)]
        rw [UScalar.cast_val_eq, h1, Nat.mod_eq_of_lt slot.hmax]
    exact hSlotCast

/-- A closed handle's original generation survives its native Leaving or
immediate-Free entry write. The nonzero original tag is rejected at once. -/
theorem UdpNativeClose.retains_generation
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : h.tag ≠ 0#u64)
    (closed : UdpNativeClose udp before after h capacity (.Ok ())) :
    ∃ (entries final : Slice sockets.UdpEntry) (old new : sockets.UdpEntry),
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok final ∧
      entries[UScalar.cast .Usize h.row]? = some old ∧ final[UScalar.cast .Usize h.row]? = some new ∧
      new.generation = old.generation ∧ sockets.tag_of before.set old.generation = ok h.tag ∧
      sockets.udp.UdpSockets.row_of udp after h = ok (.Err ()) := by
  cases closed with
  | @closed mid slot entries old oldRow lookup named inside atSlot marked reclaimed stale =>
      obtain ⟨seen, identified, read, slotEq, _, seenAt, _, sameTag⟩ := table.named_of_lookup minted lookup
      have sameEntries := Library.ok_inj (read.symm.trans marked.priorEntries)
      subst seen
      have sameEntry := Option.some.inj (seenAt.symm.trans atSlot)
      subst identified
      obtain ⟨actual, entriesRef, _, _, facts⟩ := table.backing
      have sameEntries := Library.ok_inj (entriesRef.symm.trans read)
      subst actual
      have prior := facts slot old inside atSlot
      rw [named] at prior
      have tag := prior.2.1.trans (congrArg Result.ok sameTag)
      have storageBound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm ▸ atSlot)).1
      let midEntries := entries.set_opt slot (some (udpClosingEntry old))
      have midRead := slice_set_opt_some_getElem?_self entries slot (udpClosingEntry old) storageBound
      cases reclaimed with
      | kept _ same =>
          subst after
          exact ⟨entries, midEntries, old, udpClosingEntry old, read, marked.entriesRead,
            slotEq ▸ atSlot, slotEq ▸ midRead, rfl, tag, stale⟩
      | freed _ _ _ written _ _ =>
          have midBound : slot.val < midEntries.val.length := by
            simpa only [midEntries, Slice.set_opt_val_eq, list_set_opt_some, List.length_set] using storageBound
          let new := { udpClosingEntry old with state := sockets.Use.Free }
          have finalRead := slice_set_opt_some_getElem?_self midEntries slot new midBound
          exact ⟨entries, _, old, new, read, written, slotEq ▸ atSlot, slotEq ▸ finalRead, rfl, tag, stale⟩

/-- Generation bump and stale-handle rejection on slot reuse: removing `h₁` and
subsequently re-allocating the same slot via `add_udp` produces a strictly newer
generation, a distinct nonzero tag `h₂.tag ≠ h₁.tag`, rejects stale `h₁`, and
resolves fresh `h₂` to the reused slot. -/
theorem socketSet_occupied_reuse_generation_rejects_stale
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss₀ ss₁ ss₂ : Socks} {h₁ h₂ : sockets.UdpHandle} {capacity : Usize}
    (beforeTable : UdpSocketOccupiedTable udp ss₀.udp capacity) (hNz₁ : h₁.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss₀ h₁ = ok (.Ok (), ss₁))
    (hAdd : sockets.SocketSet.add_udp tcp udp ss₁ = ok (.Ok h₂, ss₂))
    (hSameRow : h₂.row = h₁.row) :
    h₂.tag ≠ 0#u64 ∧
    h₂.tag ≠ h₁.tag ∧
    sockets.udp.UdpSockets.row_of udp ss₁.udp h₁ = ok (.Err ()) ∧
    sockets.udp.UdpSockets.row_of udp ss₂.udp h₁ = ok (.Err ()) ∧
    sockets.udp.UdpSockets.row_of udp ss₂.udp h₂ = ok (.Ok (UScalar.cast .Usize h₂.row)) := by
  obtain ⟨closed, midTable, _⟩ := socketSet_remove_udp_native_exact udpRows entriesLaw beforeTable hNz₁ hRem
  obtain ⟨_, midEntries, original, retired, _, midRead, _, wasRetired, keepGeneration, priorTag, stale⟩ :=
    closed.retains_generation beforeTable hNz₁
  obtain ⟨added, _, _⟩ := socketSet_add_udp_native_exact udpRows entriesLaw midTable hAdd
  have readback := added.returned_generation udpRows entriesLaw midTable
  obtain ⟨slot, scanEntries, final, input, generation, _, _, width, readScan, finalRead, picked,
    allocated, advanced, freshTag, freshNonzero⟩ := readback.selected
  have cast : slot = UScalar.cast .Usize h₂.row := row_u32_cast_back width
  have oldSlot : UScalar.cast .Usize h₁.row = slot := by rw [cast, hSameRow]
  rw [oldSlot] at wasRetired
  have sameEntries := Library.ok_inj (readScan.symm.trans midRead)
  subst scanEntries
  have sameInput := Option.some.inj (picked.symm.trans wasRetired)
  subst input
  have midSet := congrArg sockets.udp.UdpSockets.set closed.facade_fields
  rw [midSet] at freshTag
  have uniqueGeneration : generation ≠ original.generation := by
    intro repeated
    rw [repeated, keepGeneration] at advanced
    omega
  have tagNe := tag_of_inj freshTag priorTag uniqueGeneration
  have rejected : sockets.udp.UdpSockets.row_of udp ss₂.udp h₁ = ok (.Err ()) := by
    unfold sockets.udp.UdpSockets.row_of
    rw [← oldSlot] at allocated
    simp only [lift, finalRead, Std.bind_ok, core.slice.Slice.get, allocated, udpMintedEntry, tagNe, ↓reduceIte]
  have named : sockets.udp.UdpSockets.row_of udp ss₂.udp h₂ = ok (.Ok (UScalar.cast .Usize h₂.row)) := by
    unfold sockets.udp.UdpSockets.row_of
    rw [cast] at allocated
    simp only [lift, finalRead, Std.bind_ok, core.slice.Slice.get, allocated, udpMintedEntry, ↓reduceIte]
  exact ⟨freshNonzero, tagNe, stale, rejected, named⟩

/-- The same-slot stale generation receipt for the legacy table invariant. -/
theorem socketSet_reuse_generation_rejects_stale
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss₀ ss₁ ss₂ : Socks} {h₁ h₂ : sockets.UdpHandle}
    (inv₀ : UdpSocketTableInv udp ss₀.udp) (hNz₁ : h₁.tag ≠ 0#u64)
    (hRem : sockets.SocketSet.remove_udp tcp udp ss₀ h₁ = ok (.Ok (), ss₁))
    (hAdd : sockets.SocketSet.add_udp tcp udp ss₁ = ok (.Ok h₂, ss₂))
    (hSameRow : h₂.row = h₁.row) :
    h₂.tag ≠ 0#u64 ∧
    h₂.tag ≠ h₁.tag ∧
    sockets.udp.UdpSockets.row_of udp ss₁.udp h₁ = ok (.Err ()) ∧
    sockets.udp.UdpSockets.row_of udp ss₂.udp h₁ = ok (.Err ()) ∧
    sockets.udp.UdpSockets.row_of udp ss₂.udp h₂ = ok (.Ok (UScalar.cast .Usize h₂.row)) := by
  obtain ⟨_, beforeTable⟩ := inv₀.to_occupied
  exact socketSet_occupied_reuse_generation_rejects_stale udpRows entriesLaw beforeTable hNz₁ hRem hAdd hSameRow

#print axioms row_u32_cast_back
#print axioms UdpNativeClose.retains_generation
#print axioms socketSet_occupied_reuse_generation_rejects_stale
#print axioms socketSet_reuse_generation_rejects_stale

end StackGlue.Poll
