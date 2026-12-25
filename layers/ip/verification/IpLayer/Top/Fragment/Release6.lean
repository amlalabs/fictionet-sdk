import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Rfc.IpRefusedV6

/-! # IP gives up the packet it holds, and lets its slot go

`held`, `release` and `held_refused` of IP while it holds an IPv6 packet put together from fragments. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

open Ip.Insts.Fictionet_coreLayerHoldsOptionRefused renaming release → nativeRelease
open Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused renaming
  held → nativeHeld, held_refused → nativeHeldRefused, refused → nativeRefused

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {k : Key} {entries : List (Key × Reassembly)}
  {tables : HostConfig} {cast : fictionet_interface_packets.LinkCast} {made : Slice U8}

/-- The slot `i` that IP holds has the IPv6 packet `made`, whose first fragment came as `cast`. -/
structure HeldSlot6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (i : Usize) (cast : fictionet_interface_packets.LinkCast) (made : Slice U8) : Prop where
  holding : s.reasm.holding = i
  inside : i < s.reasm.count
  slot : ∃ slot, reasm.Reassembly.slot mem s.reasm i = ok slot ∧ slot.key.version = .V6 ∧ slot.cast = cast
  unit : reasm.Reassembly.unit mem s.reasm i = ok made

theorem _root_.IpLayerReassemble.ReasmHeldInv.slot6 (inv : ReasmHeldInv mem tables s.reasm entries i k)
    (slot : ∀ slots, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok slots →
      ∃ within : i.val < slots.val.length, (slots.val[i.val]'within).key.version = .V6 ∧
        (slots.val[i.val]'within).cast = cast)
    (unit : reasm.Reassembly.unit mem s.reasm i = ok made) : HeldSlot6 mem s i cast made := by
  obtain ⟨slots, _, table⟩ := inv.wf.memSlices
  obtain ⟨_, version, cast_⟩ := slot slots table.slots_ref
  obtain ⟨_, run⟩ := reasm_slot_spec mem s.reasm i inv.wf inv.heldLt slots table.slots_ref
  exact ⟨inv.holdingEq, inv.heldLt, ⟨_, run, version, cast_⟩, unit⟩

theorem HeldSlot6.held (at_ : HeldSlot6 mem s i cast made) :
    (ipCompletionNativeLayer mem).held s = v6.held cast made := by
  obtain ⟨holding, inside, ⟨slot, run, version, rfl⟩, unit⟩ := at_
  have open_ : ¬ i ≥ s.reasm.count := Nat.not_le.mpr inside
  unfold reasm.Reassembly.slot at run
  obtain ⟨slots, slots_, read⟩ := Library.bind_ok_inv run
  show nativeHeld mem s = _
  unfold nativeHeld
  simp only [holding, open_, ↓reduceIte, slots_, read, unit, bind_ok, version]

/-- Released with no word from a transport, IP is as before with the slot free. Released with what `held_refused` made
of a refusal, it is as when it refuses a packet that came whole. -/
theorem HeldSlot6.release (at_ : HeldSlot6 mem s i cast made) (some_ : 0 < made.length)
    (six : byteAt (wire made.val) 0 / 16 = 6) {free : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (frees : reasm.Reassembly.release mem s.reasm = ok free) {above : RfcFormIpReading.IpLayerUp}
    (packet : ∀ protocol d, above = .Upward (.Transport protocol d) → d.packet = made ∧ d.link = cast) (now : U64) :
    (ipCompletionNativeLayer mem).HoldsInst.release s now none = ok { s with reasm := free } ∧
      ∀ why, RfcFormIpReading.ipBackUp why above → ∃ kept, (ipCompletionNativeLayer mem).held_refused s why = ok kept ∧
        (ipCompletionNativeLayer mem).HoldsInst.release s now (some kept) =
          (ipCompletionNativeLayer mem).refused { s with reasm := free } now why := by
  obtain ⟨holding, inside, ⟨slot, run, version, rfl⟩, unit⟩ := at_
  have quiet : ∀ kept : Option (Option Refused), (∀ which, kept ≠ some (some which)) →
      nativeRelease mem s now kept = ok { s with reasm := free } := by
    intro kept no
    unfold nativeRelease
    rcases kept with _ | _ | which
    on_goal 3 => exact absurd rfl (no which)
    all_goals simp only [holding, inside, ↓reduceIte, run, unit, bind_ok, frees]
  have refuses : ∀ d which why, refusal_of why = ok (some (d, which)) → d.packet = made ∧ d.link = slot.cast →
      ∃ kept, (ipCompletionNativeLayer mem).held_refused s why = ok kept ∧
        (ipCompletionNativeLayer mem).HoldsInst.release s now (some kept) =
          (ipCompletionNativeLayer mem).refused { s with reasm := free } now why := by
    rintro d which why refusal ⟨rfl, link⟩
    obtain ⟨first, nibble, reads⟩ := ip_refused_version _ some_
    obtain rfl : nibble = 6#u8 := UScalar.eq_of_val_eq (reads.ver_val.trans six)
    obtain ⟨clock, host, ticked⟩ := host_tick_val mem s.host now
    refine ⟨some which, ?_, ?_⟩
    · show nativeHeldRefused mem s why = _
      unfold nativeHeldRefused
      simp only [refusal, bind_ok]
      rfl
    · show nativeRelease mem s now (some (some which)) = nativeRefused mem _ now why
      unfold nativeRelease nativeRefused
      simp only [holding, inside, ↓reduceIte, run, unit, bind_ok, frees, version, refusal, ticked.run]
      simp only [Std.uncurry, reads.not_empty, reads.first_eq, reads.shift_eq, link, bind_ok, Bool.false_eq_true,
        ↓reduceIte]
  refine ⟨quiet none nofun, ?_⟩
  rintro _ (rfl | ⟨protocol, d, rfl, rfl⟩)
  · rcases above with (⟨protocol, d⟩ | _) | _
    · exact refuses d .Protocol _ (by simp only [refusal_of]) (packet _ _ rfl)
    all_goals
      refine ⟨none, ?_, (quiet (some none) nofun).trans ?_⟩
      · show nativeHeldRefused mem s _ = _
        unfold nativeHeldRefused
        simp only [refusal_of, bind_ok]
      · show _ = nativeRefused mem _ now _
        unfold nativeRefused
        simp only [refusal_of, bind_ok]
  · exact refuses d .Port _ (by simp only [refusal_of]) (packet _ _ rfl)

#print axioms HeldSlot6.held
#print axioms HeldSlot6.release

end IpLayerTop
