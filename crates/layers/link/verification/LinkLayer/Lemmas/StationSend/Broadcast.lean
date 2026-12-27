import LinkLayer.Effect.Constants
import LinkLayer.Lemmas.StationSend.Lookup

/-! # IPv4 broadcast addresses, as the link sees them -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkStationSend

section Memory

variable {M A N O N6 R6 D6 W OU : Type} (mi : memory.Memory M A N O N6 R6 D6 W OU)

/-- The limited broadcast, the active prefix of directed broadcasts
configured on the link's broadcast arena, and the broadcast address of the
link-local prefix (RFC 3927 2.6.2). -/
def IsIpv4Broadcast (bcast : Slice U32) (len : Usize) (p : Link.Bytes) : Prop :=
  p = [255, 255, 255, 255] ∨
    ∃ a : Std.Array U8 4#usize, p = a.val.map Link.ofWire ∧
      let address := core.num.U32.from_be_bytes a
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take len.val ∨ address = LINK_LOCAL_BROADCAST

private theorem broadcast4_loop_spec (len : Usize) (address : U32) (bcast : Slice U32)
    (at_ : Usize) :
    Link.broadcast4_loop len address bcast at_ ⦃ b => b = true ↔
      address ∈ (bcast.val.take len.val).drop at_.val ⦄ := by
  have hl := Slice.len_val bcast
  have htakeLen : (bcast.val.take len.val).length = min len.val bcast.val.length :=
    List.length_take
  generalize hf : min len.val bcast.val.length - at_.val = fuel
  induction fuel generalizing at_ with
  | zero =>
    rw [Link.broadcast4_loop.eq_1]
    have hge : ¬ ((at_ < len) && (at_ < Slice.len bcast)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨h1, h2⟩
      have : at_.val < len.val := h1
      have : at_.val < bcast.val.length := by simpa [hl] using (h2 : at_.val < (Slice.len bcast).val)
      omega
    have rest : (bcast.val.take len.val).drop at_.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [ite_eq_right hge]
    simp [rest]
  | succ fuel ih =>
    rw [Link.broadcast4_loop.eq_1]
    have hlt1 : at_.val < len.val := by omega
    have hlt2 : at_.val < bcast.val.length := by omega
    have hcond : ((at_ < len) && (at_ < Slice.len bcast)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt1, by simpa [hl] using hlt2⟩
    simp only [hcond, ↓reduceIte]
    obtain ⟨entry, he, heval⟩ := ok_of_spec (Slice.index_usize_spec bcast at_ hlt2)
    rw [he, bind_ok]
    have hinside : at_.val < (bcast.val.take len.val).length := by omega
    have hgetTake : (bcast.val.take len.val)[at_.val]'hinside = entry := by
      rw [List.getElem_take]
      exact heval.symm
    split
    · rename_i same
      simp [List.drop_eq_getElem_cons hinside, hgetTake, same]
    · rename_i different
      obtain ⟨next, hnext, hnextval⟩ := ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [hnext, bind_ok]
      have tail : min len.val bcast.val.length - next.val = fuel := by scalar_tac
      have nextAt : next.val = at_.val + 1 := by scalar_tac
      simpa [nextAt, List.drop_eq_getElem_cons hinside, hgetTake, different, Ne.symm different] using
        ih next tail

theorem broadcast4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.broadcast4 mi s address ⦃ b => b = true ↔
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ⦄ := by
  unfold Link.broadcast4
  by_cases hmax : address = core.num.U32.MAX
  · simp [hmax]
  · simp only [hmax, ↓reduceIte, lift, bind_ok]
    by_cases hlow : (address &&& 3#u32) = 3#u32
    · simp only [hlow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb, bind_ok]
      simpa [hlow] using broadcast4_loop_spec s.broadcasts_len address bcast 0#usize
    · simp [hlow]

/-- A next hop goes to all stations when it is a broadcast address of
`broadcast4` or the one of the link-local prefix. -/
theorem broadcast_hop4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.broadcast_hop4 mi s address ⦃ b => b = true ↔
      address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ∨
          address = LINK_LOCAL_BROADCAST ⦄ := by
  unfold Link.broadcast_hop4
  by_cases linkLocal : address = LINK_LOCAL_BROADCAST
  · simp [linkLocal]
  · simpa only [linkLocal, ↓reduceIte, or_false] using broadcast4_spec mi s bcast hb address

/-- Every broadcast address of `broadcast4` is a next hop that goes to all stations. -/
theorem broadcast_hop4_of_broadcast4 (s : Link M A N O N6 R6 D6 W OU) (address : U32)
    (all : Link.broadcast4 mi s address = ok true) : Link.broadcast_hop4 mi s address = ok true := by
  unfold Link.broadcast_hop4
  split
  · rfl
  · exact all

/-- With a zero-length broadcast arena or zero active broadcasts, `broadcast4`
still recognizes the limited broadcast `255.255.255.255` and rejects every
other address. -/
theorem broadcast4_zero_capacity (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (hzero : s.broadcasts_len.val = 0 ∨ bcast.val.length = 0) (address : U32) :
    Link.broadcast4 mi s address = ok (decide (address = core.num.U32.MAX)) := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (broadcast4_spec mi s bcast hb address)
  have hnil : bcast.val.take s.broadcasts_len.val = [] := by
    rcases hzero with h0 | h0
    · simp [h0]
    · simp [List.eq_nil_of_length_eq_zero h0]
  rw [hnil] at hr
  simp only [List.not_mem_nil, and_false, or_false] at hr
  rw [er]
  cases r <;> by_cases hmax : address = core.num.U32.MAX <;> simp_all

/-- Any stale entry residing past `s.broadcasts_len` in the physical tail of
the broadcast arena is ignored by `broadcast4` whenever it is not also in the
live prefix and is not the limited broadcast. -/
theorem broadcast4_ignores_physical_tail (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) (hnotMax : address ≠ core.num.U32.MAX)
    (hnotLive : address ∉ bcast.val.take s.broadcasts_len.val) :
    Link.broadcast4 mi s address = ok false := by
  obtain ⟨r, er, hr⟩ := ok_of_spec (broadcast4_spec mi s bcast hb address)
  rw [er]
  cases r with
  | false => rfl
  | true =>
    rcases hr.mp rfl with hmax | ⟨_, hmem⟩
    · exact absurd hmax hnotMax
    · exact absurd hmem hnotLive

/-- The native ARP exclusion recognizes IPv4 multicast, the limited
broadcast, and the active prefix of configured directed broadcasts. -/
theorem arp_group4_spec (s : Link M A N O N6 R6 D6 W OU) (bcast : Slice U32)
    (hb : mi.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.ipv4_broadcasts = ok bcast)
    (address : U32) :
    Link.arp_group4 mi s address ⦃ b => b = true ↔
      address.val / 2 ^ 28 = 14 ∨ address = core.num.U32.MAX ∨
        (address &&& 3#u32) = 3#u32 ∧ address ∈ bcast.val.take s.broadcasts_len.val ⦄ := by
  unfold Link.arp_group4
  obtain ⟨high, read, value, _⟩ := ok_of_spec
    (U32.ShiftRight_IScalar_spec address 28#i32 (by decide) (by decide))
  rw [read, bind_ok]
  have highValue : high.val = address.val / 2 ^ 28 := by
    rw [value, Nat.shiftRight_eq_div_pow]
    rfl
  have group : high = 14#u32 ↔ address.val / 2 ^ 28 = 14 := by
    rw [← highValue]
    exact ⟨congrArg UScalar.val, fun equal =>
      UScalar.eq_of_val_eq (show high.val = (14#u32 : U32).val from equal)⟩
  by_cases multicast : high = 14#u32
  · rw [ite_eq_left multicast]
    simp only [WP.spec_ok, group.mp multicast, true_or]
  · rw [ite_eq_right multicast]
    have unicast : address.val / 2 ^ 28 ≠ 14 := fun h => multicast (group.mpr h)
    simpa only [unicast, false_or] using broadcast4_spec mi s bcast hb address

end Memory

end LinkStationSend
