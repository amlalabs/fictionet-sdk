import StackProofs.Top.Glue.PollPublicUdpLifecycleAddCompatibility
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_udp_UdpSockets_row_of
import FictionetStack.Groups.sockets_SocketSet_udp_at
import FictionetStack.Groups.sockets_SocketSet_add_udp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `SocketSet.add_udp` never modifies `ss.udp.udp`, `ss.tcp`, or
`ss.config_gen`, preserves `UdpSocketTableInv`, and on `Ok h` allocates a
nonzero-tag handle with incremented generation that resolves via `row_of` and
`udp_at`. -/
theorem socketSet_add_udp_spec
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss ss' : Socks} {res : core.result.Result sockets.UdpHandle sockets.Full}
    (inv : UdpSocketTableInv udp ss.udp)
    (hAdd : sockets.SocketSet.add_udp tcp udp ss = ok (res, ss')) :
    ss'.udp.udp = ss.udp.udp ∧
    ss'.tcp = ss.tcp ∧
    ss'.config_gen = ss.config_gen ∧
    UdpSocketTableInv udp ss'.udp ∧
    match res with
    | .Err _ => True
    | .Ok h =>
        h.tag ≠ 0#u64 ∧
        ∃ (slot : Usize) (es es' : Slice sockets.UdpEntry) (eOld eNew : sockets.UdpEntry),
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok es ∧
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss'.udp.entries = ok es' ∧
          slot = UScalar.cast .Usize h.row ∧
          es[slot]? = some eOld ∧ es'[slot]? = some eNew ∧
          eOld.state = .Free ∧ eNew.state = .Named ∧
          eNew.generation.val = eOld.generation.val + 1 ∧
          sockets.tag_of ss.udp.set eNew.generation = ok h.tag ∧
          sockets.udp.UdpSockets.row_of udp ss'.udp h = ok (.Ok slot) ∧
          sockets.SocketSet.udp_at tcp udp ss' slot = ok (some h) := by
  unfold sockets.SocketSet.add_udp at hAdd
  obtain ⟨⟨returned, us⟩, added, wrapped⟩ := Library.bind_ok_inv hAdd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj wrapped)
  obtain ⟨capacity, table⟩ := inv.to_occupied
  have clean := inv.without_leaving
  obtain ⟨scan, after, afterClean⟩ := udpSockets_add_without_leaving entriesLaw table clean added
  obtain ⟨sameLayer, _, minted⟩ := scan.no_leaving_readback table clean
  refine ⟨sameLayer, rfl, rfl, after.to_legacy afterClean, ?_⟩
  cases returned with
  | Err _ => trivial
  | Ok h =>
    obtain ⟨slot, es, es', eOld, generation, _, _, hR32, hRef, hRef', hRead, hRead', hFree,
      hGen, hTag, hTagNz⟩ := minted.selected
    have hSlotCast : slot = UScalar.cast .Usize h.row := by
      unfold sockets.row_u32 at hR32
      simp only [lift, Std.bind_ok] at hR32
      split at hR32
      · cases Library.ok_inj hR32
      · rename_i hNotGt
        have hRowEq : UScalar.cast UScalarTy.U32 slot = h.row := Option.some.inj (Library.ok_inj hR32)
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
    have hRowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot) := by
      unfold sockets.udp.UdpSockets.row_of
      simp only [lift, hRef', Std.bind_ok, core.slice.Slice.get, ← hSlotCast, hRead', udpMintedEntry, ↓reduceIte]
    have hUdpAt : sockets.SocketSet.udp_at tcp udp { ss with udp := us } slot = ok (some h) := by
      unfold sockets.SocketSet.udp_at sockets.udp.UdpSockets.handle_at
      cases h
      simp only [hRef', Std.bind_ok, core.slice.Slice.get, hRead', hR32, udpMintedEntry]
    exact ⟨hTagNz, slot, es, es', eOld, udpMintedEntry generation h.tag, hRef, hRef', hSlotCast,
      hRead, hRead', hFree, rfl, hGen, hTag, hRowOf, hUdpAt⟩

#print axioms socketSet_add_udp_spec

end StackGlue.Poll
