import IpLayerReassembleFrame
import IpLayerReassembleSlotOps

/-! # Reassembly: `unit`, `unit_mut` and `held`

The datagram slot `idx` holds, once assembled: its kept headers and its data,
the octets `128 - head` to `128 + unitLen` of the assembly area. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The data length of a slot's datagram: its end, or the furthest end held before. -/
def unitLen (sl : reasm.Slot) : Nat := if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val

theorem unitLen_le {dm pages : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWf dm bs pages sl) (hnf : sl.phase ≠ .Free) : unitLen sl ≤ dm := by
  unfold unitLen
  split_ifs with ht
  · exact h.reachBound
  · rcases h.totalBound hnf with h1 | h1
    · exact absurd h1 ht
    · exact h1.2

theorem length_spec (sl : reasm.Slot) :
    (if sl.total = reasm.UNKNOWN then ok sl.reach else ok sl.total : Result Usize) =
      ok (if sl.total = reasm.UNKNOWN then sl.reach else sl.total) := by
  split_ifs <;> rfl

theorem length_val (sl : reasm.Slot) :
    (if sl.total = reasm.UNKNOWN then sl.reach else sl.total).val = unitLen sl := by
  unfold unitLen; split_ifs <;> rfl

theorem reasm_unit_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hasm : r.assembled = idx)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8),
        reasm.Reassembly.unit mem r idx = ok u ∧
        u.val = areaBytes bs.val (ss.val[idx.val]'h).head.val (unitLen (ss.val[idx.val]'h)) ∧
        u.length = (ss.val[idx.val]'h).head.val + unitLen (ss.val[idx.val]'h) := by
  intro ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hm⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  have hnf := hnotfree ss hss hidx_vl
  have hswf := hm.slots idx.val hidx
  have hhd : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := hswf.headBound hnf
  have hul := unitLen_le hswf hnf
  have harena := hm.arenaLe
  unfold arenaNat at harena
  obtain ⟨x, hx, hxv⟩ := slice_index_ok ss idx hidx_vl
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok reasm.HEAD x.head (by rw [head_val, hxv]; exact hhd)
  have hbmax : bs.val.length ≤ Usize.max := bs.property
  have hb : 128 + unitLen x ≤ bs.val.length := by
    rw [hxv]; have : bs.length = bs.val.length := rfl; omega
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok reasm.HEAD (if x.total = reasm.UNKNOWN then x.reach else x.total)
    (by rw [head_val, length_val]; omega)
  rw [head_val] at hiv hi1v
  rw [length_val] at hi1v
  obtain ⟨u, hu, huv, hul'⟩ := slice_range_index_ok bs i i1 (by omega)
    (by rw [hi1v, hxv]; show _ ≤ bs.val.length; omega)
  refine ⟨hidx_vl, u, ?_, ?_, ?_⟩
  · unfold reasm.Reassembly.unit
    have hne : (r.assembled != idx) = false := by rw [hasm]; simp
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hss, bind_ok, hx, length_spec, hbs, hi, hi1]
    exact hu
  · rw [huv, hiv, hi1v, hxv]; rfl
  · rw [hul', hi1v, hiv, hxv]; omega

theorem reasm_unit_none_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hasm : r.assembled ≠ idx) :
    reasm.Reassembly.unit mem r idx = ok (Array.to_slice (Std.Array.empty U8)) := by
  unfold reasm.Reassembly.unit
  have hne : (r.assembled != idx) = true := by simpa using hasm
  simp only [hne, ↓reduceIte]

theorem reasm_held_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    reasm.Reassembly.held mem r = reasm.Reassembly.unit mem r heldAt := by
  unfold reasm.Reassembly.held
  rw [hheld.holdingEq]
  have hnotge : ¬ (heldAt >= r.count) := by
    show ¬ (heldAt.val ≥ r.count.val)
    have := hheld.heldLt; omega
  simp only [hnotge, ↓reduceIte]

theorem reasm_held_empty_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.held mem r = ok (Array.to_slice (Std.Array.empty U8)) := by
  unfold reasm.Reassembly.held
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

theorem slice_setSlice_same (l x : List U8) (a : Nat) (hx : a + x.length ≤ l.length) :
    (l.setSlice! a x).slice a (a + x.length) = x := by
  apply List.ext_getElem
  · simp only [List.slice_length, List.length_setSlice!]; omega
  · intro k h1 h2
    have hk : k < x.length := h2
    have hg := List.getElem?_slice a (a + x.length) k (l.setSlice! a x)
      ⟨by rw [List.length_setSlice!]; omega, by omega⟩
    rw [List.getElem?_eq_getElem h1, List.setSlice!_getElem?_middle _ _ _ _
      ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk] at hg
    exact Option.some.inj hg

theorem reasm_unit_mut_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hasm : r.assembled = idx)
    (hnotfree : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase ≠ .Free) :
    ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      ∃ (h : idx.val < ss.val.length) (u : Slice U8)
        (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        reasm.Reassembly.unit_mut mem r idx = ok (u, back) ∧
        u.val = areaBytes bs.val (ss.val[idx.val]'h).head.val (unitLen (ss.val[idx.val]'h)) ∧
        u.length = (ss.val[idx.val]'h).head.val + unitLen (ss.val[idx.val]'h) ∧
        ∀ (u' : Slice U8), u'.length = u.length →
          ∃ (t : Re) (bs' : Slice U8), back u' = { r with memory := t } ∧
            ReasmWf mem { r with memory := t } ∧
            reasm.Reassembly.unit mem { r with memory := t } idx = ok u' ∧
            mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs' ∧
            bs'.length = bs.length ∧
            (∀ k, k < 128 - (ss.val[idx.val]'h).head.val ∨
                128 + unitLen (ss.val[idx.val]'h) ≤ k → bs'.val[k]? = bs.val[k]?) := by
  intro ss bs hss hbs
  obtain ⟨hidx_vl, u0, hu0, hu0v, hu0l⟩ := reasm_unit_spec mem r idx hwf hidx hasm hnotfree ss bs hss hbs
  obtain ⟨ss0, bs0, hss0, hbs0, hm⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hnf := hnotfree ss hss hidx_vl
  have hswf := hm.slots idx.val hidx
  have hhd : (ss.val[idx.val]'hidx_vl).head.val ≤ 128 := hswf.headBound hnf
  have hul := unitLen_le hswf hnf
  have harena := hm.arenaLe
  unfold arenaNat at harena
  have hbmax : bs.val.length ≤ Usize.max := bs.property
  obtain ⟨x, hx, hxv⟩ := slice_index_ok ss idx hidx_vl
  rw [← hxv] at hhd hul
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok reasm.HEAD x.head (by rw [head_val]; exact hhd)
  have hb : 128 + unitLen x ≤ bs.val.length := by omega
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok reasm.HEAD (if x.total = reasm.UNKNOWN then x.reach else x.total)
    (by rw [head_val, length_val]; omega)
  rw [head_val] at hiv hi1v
  rw [length_val] at hi1v
  obtain ⟨backM, hmut, hback⟩ := sliceLawful_as_mut hwf.laws.2 r.memory bs hbs
  obtain ⟨u, ib, hu, huv, hul', hib⟩ := slice_range_index_mut_ok bs i i1 (by omega)
    (by show i1.val ≤ bs.val.length; rw [hi1v]; exact hb)
  have hft : (if r.assembled = idx then (do
        let s ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots
        let slot ← Slice.index_usize s idx
        let length ← if slot.total = reasm.UNKNOWN then ok slot.reach else ok slot.total
        let i ← reasm.HEAD - slot.head
        let i1 ← reasm.HEAD + length
        ok (i, i1)) else ok (0#usize, 0#usize)) = ok (i, i1) := by
    simp only [hasm, ↓reduceIte, hss, bind_ok, hx, length_spec, hi, hi1]
  refine ⟨hidx_vl, u, fun u' => { r with memory := backM (ib u') }, ?_, ?_, ?_, ?_⟩
  · unfold reasm.Reassembly.unit_mut
    rw [hft]
    simp only [bind_ok, uncurry_apply_pair, hmut, hu]
  · rw [huv, hiv, hi1v, hxv]; rfl
  · rw [hul', hi1v, hiv, ← hxv]; omega
  · intro u' hu'l
    have hu'l' : u'.val.length = unitLen x + x.head.val := by
      have : u'.length = u.length := hu'l
      simp only [Slice.length] at this hul'
      rw [this, hul', hi1v, hiv]; omega
    let bs' := ib u'
    have hbs'v : bs'.val = bs.val.setSlice! i.val u'.val := by show (ib u').val = _; rw [hib, Slice.setSlice!_val]
    have hbs'l : bs'.val.length = bs.val.length := by rw [hbs'v, List.length_setSlice!]
    have hbs'r := hback bs' hbs'l
    have hfr : ∀ k, k < 128 - x.head.val ∨ 128 + unitLen x ≤ k → bs'.val[k]? = bs.val[k]? := by
      intro k hk
      rw [hbs'v]
      exact List.setSlice!_getElem?_same _ _ _ _ (by rw [hiv, hu'l']; omega)
    have hwf' := ReasmWf.ofArea hwf (backM bs') bs bs' hbs hbs'r hbs'l
      (fun k hk => hfr k (Or.inr (by omega)))
    refine ⟨backM bs', bs', rfl, hwf', ?_, hbs'r, hbs'l, fun k hk => hfr k (by rw [hxv]; exact hk)⟩
    obtain ⟨_, u2, hu2, hu2v, _⟩ := reasm_unit_spec mem { r with memory := backM bs' } idx hwf' hidx hasm
      hnotfree ss bs' hss hbs'r
    rw [hu2]
    congr 1
    apply Subtype.ext
    rw [hu2v]
    unfold areaBytes
    rw [← hxv, hbs'v, hiv]
    have := slice_setSlice_same bs.val u'.val (128 - x.head.val) (by rw [hu'l']; omega)
    rw [hu'l'] at this
    rw [show 128 + unitLen x = 128 - x.head.val + (unitLen x + x.head.val) by omega]
    exact this

end IpLayerReassemble
