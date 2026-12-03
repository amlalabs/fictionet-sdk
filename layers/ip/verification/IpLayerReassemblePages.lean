import IpLayerReassembleLayout

/-! # Reassembly: the page operations of `layers/ip/src/reasm.rs`

The arena writes of one page, as list operations: `setHdr` (what `set_page`
does: a page's next page and index) and `clearPg` (what `clear_page` does:
no next page, the index `FREE_PAGE`, no block marked); and the specs of
`page_base`, `next_page`, `page_index`, `set_page`, `clear_page` and `span`
against them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

/-! ### Two octets, little endian -/

def leBits : List (BitVec 8) → Nat
  | [] => 0
  | x :: l => x.toNat + 256 * leBits l

theorem fromLEBytes_toNat : ∀ (l : List (BitVec 8)),
    (BitVec.fromLEBytes l).toNat = leBits l
  | [] => by simp [BitVec.fromLEBytes, leBits]
  | x :: l => by
    have ih := fromLEBytes_toNat l
    have hlt := (BitVec.fromLEBytes l).isLt
    have hx := x.isLt
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, leBits, List.length_cons]
    have h1 : 2 ^ 8 ≤ 2 ^ (8 * (l.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : 2 ^ (8 * l.length) ≤ 2 ^ (8 * (l.length + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 2 ^ 8 := by
      rw [← pow_add]; ring_nf
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hx h1), Nat.mod_eq_of_lt (lt_of_lt_of_le hlt h0),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [h2]; exact Nat.mul_lt_mul_of_pos_right hlt (by norm_num)),
      Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, ih]
    ring

theorem u16_from_le2 (a b : U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [a, b])).val = a.val + 256 * b.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U16.from_le_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromLEBytes_toNat]
  simp [leBits, Array.make]

/-- The two octets of `x`, least significant first (`to_le_bytes`). -/
def le2 (x : U16) : List U8 := (core.num.U16.to_le_bytes x).val

theorem le2_vals (x : U16) : (le2 x).map UScalar.val = [x.val % 256, x.val / 256] := by
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx
  unfold le2 core.num.U16.to_le_bytes
  simp [BitVec.toLEBytes]
  constructor
  · show (BitVec.setWidth 8 x.bv).toNat = _
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat]
  · show (BitVec.setWidth 8 (x.bv >>> 8)).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem le2_length (x : U16) : (le2 x).length = 2 := by
  have := congrArg List.length (le2_vals x); simpa using this

theorem le2_get0 (x : U16) : ∃ h : 0 < (le2 x).length, ((le2 x)[0]'h).val = x.val % 256 := by
  have hv := le2_vals x
  refine ⟨by rw [le2_length]; omega, ?_⟩
  have := congrArg (fun l => l[0]?) hv
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by rw [le2_length]; omega)] at this
  simpa using this

theorem le2_get1 (x : U16) : ∃ h : 1 < (le2 x).length, ((le2 x)[1]'h).val = x.val / 256 := by
  have hv := le2_vals x
  refine ⟨by rw [le2_length]; omega, ?_⟩
  have := congrArg (fun l => l[1]?) hv
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by rw [le2_length]; omega)] at this
  simpa using this

/-! ### Page writes as list operations -/

/-- The arena `bs` with page `p`'s next page `next` and index `idx` (`set_page`). -/
def setHdr (bs : List U8) (dm p : Nat) (next idx : U16) : List U8 :=
  (bs.setSlice! (pageBase dm p) (le2 next)).setSlice! (pageBase dm p + 2) (le2 idx)

/-- The arena `bs` with page `p` freed (`clear_page`): no next page, the index
`FREE_PAGE`, no block marked; its data kept. -/
def clearPg (bs : List U8) (dm p : Nat) : List U8 :=
  (setHdr bs dm p 65535#u16 65534#u16).setSlice! (pageBase dm p + 516) (List.replicate 64 0#u8)

theorem setHdr_length (bs : List U8) (dm p : Nat) (next idx : U16) :
    (setHdr bs dm p next idx).length = bs.length := by
  unfold setHdr; simp only [List.length_setSlice!]

theorem clearPg_length (bs : List U8) (dm p : Nat) : (clearPg bs dm p).length = bs.length := by
  unfold clearPg; simp only [List.length_setSlice!, setHdr_length]

/-- `setHdr` changes only the four octets of page `p`'s header. -/
theorem setHdr_frame (bs : List U8) (dm p : Nat) (next idx : U16) (k : Nat)
    (hk : k < pageBase dm p ∨ pageBase dm p + 4 ≤ k) :
    (setHdr bs dm p next idx)[k]? = bs[k]? := by
  unfold setHdr
  rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [le2_length]; omega),
    List.setSlice!_getElem?_same _ _ _ _ (by rw [le2_length]; omega)]

theorem setHdr_rd_frame (bs : List U8) (dm p : Nat) (next idx : U16) (k : Nat)
    (hk : k < pageBase dm p ∨ pageBase dm p + 4 ≤ k) :
    rd (setHdr bs dm p next idx) k = rd bs k :=
  rd_of_getElem?_eq (setHdr_frame bs dm p next idx k hk)

theorem setHdr_rd_at (bs : List U8) (dm p : Nat) (next idx : U16)
    (hlen : pageBase dm p + 4 ≤ bs.length) :
    rd (setHdr bs dm p next idx) (pageBase dm p) = next.val % 256 ∧
    rd (setHdr bs dm p next idx) (pageBase dm p + 1) = next.val / 256 ∧
    rd (setHdr bs dm p next idx) (pageBase dm p + 2) = idx.val % 256 ∧
    rd (setHdr bs dm p next idx) (pageBase dm p + 3) = idx.val / 256 := by
  obtain ⟨hn0, hn0v⟩ := le2_get0 next
  obtain ⟨hn1, hn1v⟩ := le2_get1 next
  obtain ⟨hi0, hi0v⟩ := le2_get0 idx
  obtain ⟨hi1, hi1v⟩ := le2_get1 idx
  have hl1 : (bs.setSlice! (pageBase dm p) (le2 next)).length = bs.length := List.length_setSlice! ..
  have hn2 := le2_length next
  have hi2 := le2_length idx
  unfold rd setHdr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.setSlice!_getElem?_same _ _ _ _ (by rw [hi2]; omega),
      List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by rw [hn2]; omega, by omega⟩]
    simp only [Nat.sub_self, List.getElem?_eq_getElem hn0, Option.getD_some, hn0v]
  · rw [List.getD_eq_getElem?_getD, List.setSlice!_getElem?_same _ _ _ _ (by rw [hi2]; omega),
      List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by rw [hn2]; omega, by omega⟩]
    simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hn1, Option.getD_some, hn1v]
  · rw [List.getD_eq_getElem?_getD,
      List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by rw [hi2]; omega, by rw [hl1]; omega⟩]
    simp only [Nat.sub_self, List.getElem?_eq_getElem hi0, Option.getD_some, hi0v]
  · rw [List.getD_eq_getElem?_getD,
      List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by rw [hi2]; omega, by rw [hl1]; omega⟩]
    have : pageBase dm p + 3 - (pageBase dm p + 2) = 1 := by omega
    simp only [this, List.getElem?_eq_getElem hi1, Option.getD_some, hi1v]

theorem setHdr_next (bs : List U8) (dm p : Nat) (next idx : U16)
    (hlen : pageBase dm p + 4 ≤ bs.length) :
    pgNext (setHdr bs dm p next idx) dm p = next.val := by
  obtain ⟨h0, h1, _, _⟩ := setHdr_rd_at bs dm p next idx hlen
  unfold pgNext; rw [h0, h1]; omega

theorem setHdr_index (bs : List U8) (dm p : Nat) (next idx : U16)
    (hlen : pageBase dm p + 4 ≤ bs.length) :
    pgIndex (setHdr bs dm p next idx) dm p = idx.val := by
  obtain ⟨_, _, h2, h3⟩ := setHdr_rd_at bs dm p next idx hlen
  unfold pgIndex; rw [h2, h3]; omega

theorem setHdr_mark (bs : List U8) (dm p : Nat) (next idx : U16) (j : Nat) :
    pgMark (setHdr bs dm p next idx) dm p j = pgMark bs dm p j := by
  unfold pgMark; exact setHdr_rd_frame _ _ _ _ _ _ (by omega)

theorem setHdr_data (bs : List U8) (dm p : Nat) (next idx : U16) (j : Nat) :
    pgData (setHdr bs dm p next idx) dm p j = pgData bs dm p j := by
  unfold pgData; exact getD_of_getElem?_eq (setHdr_frame _ _ _ _ _ _ (by omega))

/-- `clearPg` changes only page `p`'s header and marks. -/
theorem clearPg_frame (bs : List U8) (dm p : Nat) (k : Nat)
    (hk : k < pageBase dm p ∨ (pageBase dm p + 4 ≤ k ∧ k < pageBase dm p + 516) ∨
      pageBase dm p + 580 ≤ k) :
    (clearPg bs dm p)[k]? = bs[k]? := by
  unfold clearPg
  rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [List.length_replicate]; omega),
    setHdr_frame _ _ _ _ _ _ (by omega)]

/-- Octets outside page `p` are kept by `clearPg`. -/
theorem clearPg_out (bs : List U8) (dm p : Nat) (k : Nat)
    (hk : k < pageBase dm p ∨ pageBase dm p + 580 ≤ k) :
    (clearPg bs dm p)[k]? = bs[k]? := clearPg_frame bs dm p k (by omega)

theorem setHdr_out (bs : List U8) (dm p : Nat) (next idx : U16) (k : Nat)
    (hk : k < pageBase dm p ∨ pageBase dm p + 580 ≤ k) :
    (setHdr bs dm p next idx)[k]? = bs[k]? := setHdr_frame bs dm p next idx k (by omega)

theorem clearPg_next (bs : List U8) (dm p : Nat) (hlen : pageBase dm p + 580 ≤ bs.length) :
    pgNext (clearPg bs dm p) dm p = 65535 := by
  have h := setHdr_next bs dm p 65535#u16 65534#u16 (by omega)
  unfold pgNext at h ⊢
  unfold clearPg
  rw [rd_of_getElem?_eq (List.setSlice!_getElem?_same _ _ _ _ (by rw [List.length_replicate]; omega)),
    rd_of_getElem?_eq (List.setSlice!_getElem?_same _ _ _ _ (by rw [List.length_replicate]; omega)), h]
  rfl

theorem clearPg_index (bs : List U8) (dm p : Nat) (hlen : pageBase dm p + 580 ≤ bs.length) :
    pgIndex (clearPg bs dm p) dm p = 65534 := by
  have h := setHdr_index bs dm p 65535#u16 65534#u16 (by omega)
  unfold pgIndex at h ⊢
  unfold clearPg
  rw [rd_of_getElem?_eq (List.setSlice!_getElem?_same _ _ _ _ (by rw [List.length_replicate]; omega)),
    rd_of_getElem?_eq (List.setSlice!_getElem?_same _ _ _ _ (by rw [List.length_replicate]; omega)), h]
  rfl

theorem clearPg_mark (bs : List U8) (dm p : Nat) (hlen : pageBase dm p + 580 ≤ bs.length)
    (j : Nat) (hj : j < 64) : pgMark (clearPg bs dm p) dm p j = 0 := by
  unfold pgMark rd clearPg
  rw [List.getD_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
    ⟨by omega, by rw [List.length_replicate]; omega, by rw [setHdr_length]; omega⟩]
  rw [List.getElem?_replicate]
  simp only [show pageBase dm p + 516 + j - (pageBase dm p + 516) < 64 by omega, ↓reduceIte,
    Option.getD_some]
  rfl

theorem clearPg_data (bs : List U8) (dm p j : Nat) (hj : j < 512) :
    pgData (clearPg bs dm p) dm p j = pgData bs dm p j := by
  unfold pgData; exact getD_of_getElem?_eq (clearPg_frame _ _ _ _ (by omega))

/-! ### Pages are apart -/

/-- Distinct pages take octets that do not meet. -/
theorem pageBase_apart {dm p q : Nat} (hpq : p ≠ q) (k : Nat) (hk : k < 580) :
    pageBase dm q + k < pageBase dm p ∨ pageBase dm p + 580 ≤ pageBase dm q + k := by
  unfold pageBase
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · right
    have : (p + 1) * 580 ≤ q * 580 := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at this; omega
  · left
    have : (q + 1) * 580 ≤ p * 580 := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at this; omega

/-- The assembly area is apart from every page. -/
theorem area_apart {dm p k : Nat} (hk : k < 128 + dm) : k < pageBase dm p := by
  unfold pageBase; omega

/-- A write within page `p` keeps every other page. -/
theorem pageAgree_other {bs bs' : List U8} {dm p q : Nat} (hpq : p ≠ q)
    (h : ∀ k, (k < pageBase dm p ∨ pageBase dm p + 580 ≤ k) → bs'[k]? = bs[k]?) :
    PageAgree bs bs' dm q :=
  pageAgree_of fun k hk => h _ (pageBase_apart hpq k hk)

/-! ### Specs of the page functions -/

theorem page_bytes_spec : ∃ z : Usize, reasm.PAGE_BYTES = ok z ∧ z.val = 580 := by
  unfold reasm.PAGE_BYTES reasm.PAGE
  have h4 : (4#usize).val + (512#usize).val ≤ Usize.max := by
    have := usize_max_ge; simp; omega
  obtain ⟨a, ha, hav⟩ := usize_add_ok 4#usize 512#usize h4
  obtain ⟨d, hd, hdv⟩ := usize_div8_ok 512#usize
  obtain ⟨z, hz, hzv⟩ := usize_add_ok a d (by rw [hav, hdv]; have := usize_max_ge; simp; omega)
  refine ⟨z, ?_, ?_⟩
  · rw [ha, bind_ok, hd, bind_ok, hz]
  · rw [hzv, hav, hdv]; simp

theorem page_val : reasm.PAGE.val = 512 := by unfold reasm.PAGE; rfl

theorem page_base_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (p : Usize)
    (h : pageBase r.data_max.val p.val ≤ Usize.max) :
    ∃ z : Usize, reasm.Reassembly.page_base mem r p = ok z ∧
      z.val = pageBase r.data_max.val p.val := by
  unfold pageBase at h
  obtain ⟨a, ha, hav⟩ := usize_add_ok reasm.HEAD r.data_max (by rw [head_val]; omega)
  obtain ⟨pb, hpb, hpbv⟩ := page_bytes_spec
  obtain ⟨m, hm, hmv⟩ := usize_mul_ok p pb (by rw [hpbv]; omega)
  obtain ⟨z, hz, hzv⟩ := usize_add_ok a m (by rw [hav, hmv, hpbv, head_val]; omega)
  refine ⟨z, ?_, ?_⟩
  · unfold reasm.Reassembly.page_base
    rw [ha, bind_ok, hpb, bind_ok, hm, bind_ok, hz]
  · rw [hzv, hav, hmv, hpbv, head_val]; rfl

theorem rd_of_lt (bs : Slice U8) (k : Nat) (hk : k < bs.length) :
    rd bs.val k = (bs.val[k]'(by simpa [Slice.length] using hk)).val := by
  unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

theorem next_page_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (p : Usize) (bs : Slice U8)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hlen : pageBase r.data_max.val p.val + 4 ≤ bs.length) :
    ∃ v : U16, reasm.Reassembly.next_page mem r p = ok v ∧
      v.val = pgNext bs.val r.data_max.val p.val := by
  have hmax : bs.length ≤ Usize.max := bs.property
  obtain ⟨at_, hat, hatv⟩ := page_base_spec mem r p (by omega)
  obtain ⟨x0, hx0, hx0v⟩ := slice_index_ok bs at_ (by omega)
  obtain ⟨a1, ha1, ha1v⟩ := usize_add1_ok at_ (by omega)
  obtain ⟨x1, hx1, hx1v⟩ := slice_index_ok bs a1 (by omega)
  refine ⟨core.num.U16.from_le_bytes (Array.make 2#usize [x0, x1]), ?_, ?_⟩
  · unfold reasm.Reassembly.next_page
    rw [hat, bind_ok, hbs, bind_ok, hx0, bind_ok, ha1, bind_ok, hx1, bind_ok]
  · rw [u16_from_le2, hx0v, hx1v]
    unfold pgNext
    rw [rd_of_lt bs (pageBase r.data_max.val p.val) (by omega), rd_of_lt bs (pageBase r.data_max.val p.val + 1) (by omega)]
    simp only [hatv, ha1v]

theorem page_index_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (p : Usize) (bs : Slice U8)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hlen : pageBase r.data_max.val p.val + 4 ≤ bs.length) :
    ∃ v : U16, reasm.Reassembly.page_index mem r p = ok v ∧
      v.val = pgIndex bs.val r.data_max.val p.val := by
  have hmax : bs.length ≤ Usize.max := bs.property
  obtain ⟨at0, hat0, hat0v⟩ := page_base_spec mem r p (by omega)
  obtain ⟨at_, hat, hatv⟩ := usize_add2_ok at0 (by omega)
  obtain ⟨x0, hx0, hx0v⟩ := slice_index_ok bs at_ (by omega)
  obtain ⟨a1, ha1, ha1v⟩ := usize_add1_ok at_ (by omega)
  obtain ⟨x1, hx1, hx1v⟩ := slice_index_ok bs a1 (by omega)
  refine ⟨core.num.U16.from_le_bytes (Array.make 2#usize [x0, x1]), ?_, ?_⟩
  · unfold reasm.Reassembly.page_index
    rw [hat0, bind_ok, hat, bind_ok, hbs, bind_ok, hx0, bind_ok, ha1, bind_ok, hx1, bind_ok]
  · rw [u16_from_le2, hx0v, hx1v]
    unfold pgIndex
    rw [rd_of_lt bs (pageBase r.data_max.val p.val + 2) (by omega), rd_of_lt bs (pageBase r.data_max.val p.val + 3) (by omega)]
    simp only [hatv, ha1v, hat0v, Nat.add_assoc]

theorem no_page_eq : reasm.NO_PAGE = 65535#u16 := by
  unfold reasm.NO_PAGE core.num.U16.MAX; rfl

theorem no_page_val : reasm.NO_PAGE.val = 65535 := by rw [no_page_eq]; rfl

theorem free_page_eq : reasm.FREE_PAGE = ok 65534#u16 := by
  unfold reasm.FREE_PAGE
  have hM : core.num.U16.MAX.val = 65535 := by rfl
  have h1 : (1#u16).val ≤ core.num.U16.MAX.val := by rw [hM]; decide
  obtain ⟨z, hz, hv, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := core.num.U16.MAX) (y := 1#u16) h1)
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hv, hM]; rfl

theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

theorem to_slice_le2 (x : U16) : (Array.to_slice (core.num.U16.to_le_bytes x)).val = le2 x := by
  simp [Array.to_slice, le2]

theorem to_slice_le2_length (x : U16) : (Array.to_slice (core.num.U16.to_le_bytes x)).length = 2 := by
  simp only [Slice.length]; rw [to_slice_le2, le2_length]

theorem set_page_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (hl : ReasmSliceLaws mem)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (p : Usize) (next idx : U16)
    (bs : Slice U8)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hlen : pageBase r.data_max.val p.val + 4 ≤ bs.length) :
    ∃ (t : Re) (bs' : Slice U8),
      reasm.Reassembly.set_page mem r p next idx = ok { r with memory := t } ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs' ∧
      bs'.val = setHdr bs.val r.data_max.val p.val next idx := by
  have hmax : bs.length ≤ Usize.max := bs.property
  obtain ⟨at_, hat, hatv⟩ := page_base_spec mem r p (by omega)
  obtain ⟨back, hmut, hback⟩ := sliceLawful_as_mut hl.2 r.memory bs hbs
  obtain ⟨i, hi, hiv⟩ := usize_add2_ok at_ (by omega)
  obtain ⟨s, ib, hs, hsv, hsl, hib⟩ := slice_range_index_mut_ok bs at_ i (by omega) (by omega)
  have hc1 := slice_copy_u8_ok s (Array.to_slice (core.num.U16.to_le_bytes next))
    (by rw [hsl, to_slice_le2_length]; omega)
  let m1 := ib (Array.to_slice (core.num.U16.to_le_bytes next))
  have hm1v : m1.val = bs.val.setSlice! at_.val (le2 next) := by
    simp only [m1]; rw [hib, Slice.setSlice!_val, to_slice_le2]
  have hm1l : m1.length = bs.length := by
    simp only [Slice.length]; rw [hm1v, List.length_setSlice!]
  obtain ⟨i1, hi1, hi1v⟩ := usize_add4_ok at_ (by omega)
  obtain ⟨s3, ib1, hs3, hs3v, hs3l, hib1⟩ := slice_range_index_mut_ok m1 i i1 (by omega) (by omega)
  have hc2 := slice_copy_u8_ok s3 (Array.to_slice (core.num.U16.to_le_bytes idx))
    (by rw [hs3l, to_slice_le2_length]; omega)
  let m2 := ib1 (Array.to_slice (core.num.U16.to_le_bytes idx))
  have hm2v : m2.val = setHdr bs.val r.data_max.val p.val next idx := by
    simp only [m2]; rw [hib1, Slice.setSlice!_val, hm1v, hiv, hatv, to_slice_le2]; rfl
  have hm2l : m2.length = bs.length := by
    simp only [Slice.length]; rw [hm2v, setHdr_length]
  refine ⟨back m2, m2, ?_, hback m2 hm2l, hm2v⟩
  unfold reasm.Reassembly.set_page
  simp only [hat, bind_ok, hmut, uncurry_apply_pair, hi, hs, lift, hc1, hi1]
  rw [show ib (Array.to_slice (core.num.U16.to_le_bytes next)) = m1 from rfl]
  simp only [hs3, bind_ok, uncurry_apply_pair, hc2]
  rfl

theorem clear_page_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (hl : ReasmSliceLaws mem)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (p : Usize)
    (bs : Slice U8)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hlen : pageBase r.data_max.val p.val + 580 ≤ bs.length) :
    ∃ (t : Re) (bs' : Slice U8),
      reasm.Reassembly.clear_page mem r p = ok { r with memory := t } ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs' ∧
      bs'.val = clearPg bs.val r.data_max.val p.val := by
  have hmax : bs.length ≤ Usize.max := bs.property
  obtain ⟨t1, bs1, hset, hbs1, hbs1v⟩ := set_page_spec mem hl r p 65535#u16 65534#u16 bs hbs (by omega)
  have hbs1l : bs1.length = bs.length := by
    simp only [Slice.length]; rw [hbs1v, setHdr_length]
  obtain ⟨at_, hat, hatv⟩ := page_base_spec mem { r with memory := t1 } p (by dsimp only; omega)
  dsimp only at hatv
  obtain ⟨i2, hi2, hi2v⟩ := usize_add4_ok at_ (by omega)
  obtain ⟨blocks, hbl, hblv⟩ := usize_add_ok i2 reasm.PAGE (by rw [page_val]; omega)
  obtain ⟨back, hmut, hback⟩ := sliceLawful_as_mut hl.2 t1 bs1 hbs1
  obtain ⟨i3, hi3, hi3v⟩ := usize_div8_ok reasm.PAGE
  obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok blocks i3 (by rw [hblv, hi3v, page_val]; omega)
  have hpb : blocks.val = pageBase r.data_max.val p.val + 516 := by
    rw [hblv, hi2v, page_val, hatv]
  have hi4v' : i4.val = pageBase r.data_max.val p.val + 580 := by
    rw [hi4v, hpb, hi3v, page_val]
  obtain ⟨s1, ib, hs1, hs1v, hs1l, hib⟩ := slice_range_index_mut_ok bs1 blocks i4 (by omega) (by omega)
  obtain ⟨s2, hs2, hs2l, hs2v⟩ := slice_fill_u8_ok s1 0#u8
  let m := ib s2
  have hmv : m.val = clearPg bs.val r.data_max.val p.val := by
    show (ib s2).val = _
    rw [hib s2, Slice.setSlice!_val, hs2v, hs1l, hi4v', hpb, hbs1v]
    unfold clearPg
    rw [show pageBase r.data_max.val p.val + 580 - (pageBase r.data_max.val p.val + 516) = 64 by omega]
  have hml : m.length = bs1.length := by
    have h1 := congrArg List.length hmv
    rw [clearPg_length] at h1
    simp only [Slice.length] at hbs1l ⊢
    omega
  refine ⟨back m, m, ?_, hback m hml, hmv⟩
  unfold reasm.Reassembly.clear_page
  rw [free_page_eq, bind_ok, no_page_eq, hset, bind_ok]
  simp only [hat, bind_ok, hi2, hbl, hmut, uncurry_apply_pair, hi3, hi4, hs1, hs2]
  rfl

theorem span_spec (index start end_ : Usize) (hlow : index.val * 512 + 512 ≤ Usize.max)
    (hend : index.val * 512 ≤ end_.val) :
    ∃ f t : Usize, reasm.span index start end_ = ok (f, t) ∧
      f.val = start.val - index.val * 512 ∧ t.val = min (end_.val - index.val * 512) 512 := by
  have hpv := page_val
  have hum := usize_max_ge
  have hmulv : index.val * reasm.PAGE.val = index.val * 512 := by rw [hpv]
  obtain ⟨low, hlo, hlov⟩ := usize_mul_ok index reasm.PAGE (by omega)
  rw [hmulv] at hlov
  obtain ⟨i, hi, hiv⟩ := usize_add_ok low reasm.PAGE (by omega)
  unfold reasm.span
  rw [hlo, bind_ok]
  simp only [lift, bind_ok]
  rw [hi, bind_ok]
  by_cases hlt : end_ < i
  · have hltv : end_.val < i.val := hlt
    obtain ⟨t, ht, htv⟩ := usize_sub_ok end_ low (by omega)
    simp only [hlt, ↓reduceIte]
    rw [ht, bind_ok]
    refine ⟨_, _, rfl, by rw [usize_sat_sub_val, hlov], by rw [htv, hlov]; omega⟩
  · have hltv : ¬ end_.val < i.val := hlt
    simp only [hlt, ↓reduceIte]
    refine ⟨_, _, rfl, by rw [usize_sat_sub_val, hlov], by omega⟩

end IpLayerReassemble
