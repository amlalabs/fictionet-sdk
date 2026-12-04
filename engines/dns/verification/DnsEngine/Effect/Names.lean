import FictionetEngineDns
import Dns.Witnesses.Fixtures

/-! # Domain names and zone hierarchy in `engines/dns` against `rfc/dns`

Every top theorem connects the Aeneas translation of `engines/dns/src/names.rs`
and `engines/dns/src/zones.rs` directly to `DnsProtoSpec` (RFC 1034 3.1,
RFC 1035 2.3.3/2.3.4/3.1, RFC 2181 11, RFC 4343 3).

* `name_valid_rfc`: `names::Name::valid` returns `true` iff the wire octets are
  `Dns.Name.flat n` for some `Dns.Name.Valid n`.
* `zones_same_name_rfc`: on two valid uncompressed wire names, `zones::same_name`
  returns `true` iff `Dns.Name.Equiv` holds (case-insensitive ASCII comparison).
* `zones_below_rfc`: on two valid uncompressed wire names, `zones::below`
  returns `true` iff `Dns.Name.AtOrBelow` holds (domain tree containment). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineNames

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv.1⟩

private theorem u8_add_ok (a b : Std.U8) (h : a.val + b.val ≤ 255) :
    ∃ z : Std.U8, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private def u8ToByte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

private theorem u8ToByte_toNat (b : Std.U8) : (u8ToByte b).toNat = b.val := rfl

private theorem fold_case_eq (b : Std.U8) :
    ∃ r, fictionet_proto_domain_names.fold_case b = ok r ∧
      u8ToByte r = Dns.foldCase (u8ToByte b) := by
  unfold fictionet_proto_domain_names.fold_case
  by_cases h1 : 65#u8 <= b
  · by_cases h2 : b <= 90#u8
    · have hge : 65 ≤ b.val := by scalar_tac
      have hle : b.val ≤ 90 := by scalar_tac
      have hnot1 : ¬ (b.val < 65) := by omega
      have hnot2 : ¬ (90 < b.val) := by omega
      obtain ⟨z, hz, hzv⟩ := u8_add_ok b 32#u8 (by simp; omega)
      refine ⟨z, by simp [h1, h2, hnot1, hnot2, hz], ?_⟩
      unfold Dns.foldCase
      have hcond : 65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90 := ⟨hge, hle⟩
      simp only [hcond, and_self, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change z.val = (b.val + 32) % 256
      simp at hzv
      omega
    · have hgt : 90 < b.val := by scalar_tac
      refine ⟨b, by simp [h1, h2, show ¬ (b.val < 65) by scalar_tac, hgt], ?_⟩
      unfold Dns.foldCase
      have hnot : ¬ (65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90) := by
        intro ⟨_, hle⟩; rw [u8ToByte_toNat] at hle; omega
      simp [hnot]
  · have hlt : b.val < 65 := by scalar_tac
    refine ⟨b, by simp [h1, hlt], ?_⟩
    unfold Dns.foldCase
    have hnot : ¬ (65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90) := by
      intro ⟨hge, _⟩; rw [u8ToByte_toNat] at hge; omega
    simp [hnot]

private theorem name_flat_length (n : Dns.Name) :
    (Dns.Name.flat n).length = Dns.Name.wireLength n := by
  induction n with
  | nil => simp [Dns.Name.flat, Dns.Name.wireLength]
  | cons l ls ih =>
    simp [Dns.Name.flat, Dns.Name.wireLength] at ih ⊢
    omega

private theorem name_flat_cons (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.flat (l :: ls) = l.length.toUInt8 :: (l ++ Dns.Name.flat ls) := by
  simp [Dns.Name.flat]

private theorem valid_from_loop_spec (wire : Array Std.U8 255#usize) (len : Std.Usize)
    (hlen : len.val ≤ 255) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = len.val →
      ∃ r, names.valid_from_loop wire len at_ = ok r ∧
        (r = true ↔ ∃ n : Dns.Name, (∀ l ∈ n, Dns.Label.Valid l) ∧
          ((wire.val.take len.val).drop at_.val).map u8ToByte = Dns.Name.flat n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro at_ hk
    cases k with
    | zero =>
      have hge : ¬ (at_ < len) := by scalar_tac
      refine ⟨false, ?_, ?_⟩
      · unfold names.valid_from_loop; simp [hge]
      · constructor
        · intro h; cases h
        · rintro ⟨n, _, hflat⟩
          have hlen0 : ((wire.val.take len.val).drop at_.val).length = 0 := by
            simp [List.length_drop, List.length_take, wire.property]; omega
          have := congrArg List.length hflat
          rw [List.length_map, hlen0, name_flat_length] at this
          have hpos : 1 ≤ Dns.Name.wireLength n := by
            cases n with
            | nil => decide
            | cons l ls => simp [Dns.Name.wireLength]; omega
          omega
    | succ k' =>
      have hlt : at_ < len := by scalar_tac
      have hlt255 : at_.val < 255 := by omega
      have hwlen : wire.val.length = 255 := wire.property
      have hidx : Array.index_usize wire at_ = ok (wire.val[at_.val]'(by omega)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem (by omega : at_.val < wire.val.length)]
      set tagU8 := wire.val[at_.val]'(by omega)
      set tag : Std.Usize := UScalar.cast .Usize tagU8
      have htagv : tag.val = tagU8.val := by scalar_tac
      have hhead : ((wire.val.take len.val).drop at_.val).map u8ToByte =
          u8ToByte tagU8 :: ((wire.val.take len.val).drop (at_.val + 1)).map u8ToByte := by
        have h1 : at_.val < (wire.val.take len.val).length := by
          simp [List.length_take, hwlen]; omega
        rw [List.drop_eq_getElem_cons h1, List.map_cons]
        simp [List.getElem_take, tagU8]
      by_cases hz : tag = 0#usize
      · have hz0 : tagU8.val = 0 := by
          have := congrArg UScalar.val hz
          rw [htagv] at this; exact this
        obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
        refine ⟨decide (at1 = len), ?_, ?_⟩
        · unfold names.valid_from_loop
          simp [hlt, hidx, lift, bind_ok, tag, hz, hat1]
        · constructor
          · intro hdec
            have heq : at_.val + 1 = len.val := by
              have := congrArg UScalar.val (of_decide_eq_true hdec)
              simp at hat1v; omega
            refine ⟨[], by simp, ?_⟩
            rw [hhead]
            have hrem : ((wire.val.take len.val).drop (at_.val + 1)) = [] := by
              rw [List.drop_eq_nil_iff, List.length_take, hwlen]; omega
            rw [hrem, List.map_nil]
            have h0 : u8ToByte tagU8 = 0 := by
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              exact hz0
            rw [h0]; rfl
          · rintro ⟨n, hvalid, hflat⟩
            rw [hhead] at hflat
            cases n with
            | nil =>
              simp [Dns.Name.flat, hwlen] at hflat
              apply decide_eq_true
              apply UScalar.eq_of_val_eq
              simp at hat1v; omega
            | cons l ls =>
              rw [name_flat_cons] at hflat
              have hfirst := congrArg List.head? hflat
              simp at hfirst
              have hl := hvalid l (List.mem_cons_self ..)
              have hlt64 : l.length < 256 := by have := hl.2; omega
              have hmod : l.length.toUInt8.toNat = l.length := by
                simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
              have h0 : (u8ToByte tagU8).toNat = 0 := hz0
              rw [hfirst, hmod] at h0
              exact absurd h0 (by have := hl.1; omega)
      · by_cases hbig : tag > 63#usize
        · refine ⟨false, ?_, ?_⟩
          · unfold names.valid_from_loop
            have hgt63 : 63 < tagU8.val := by scalar_tac
            simp [hlt, hidx, lift, bind_ok, tag, hz, hbig, show ¬ (tagU8.val ≤ 63) by omega]
          · constructor
            · intro h; cases h
            · rintro ⟨n, hvalid, hflat⟩
              rw [hhead] at hflat
              cases n with
              | nil =>
                simp [Dns.Name.flat] at hflat
                have : tagU8.val = 0 := congrArg UInt8.toNat hflat.1
                have : 63 < tag.val := by scalar_tac
                omega
              | cons l ls =>
                rw [name_flat_cons] at hflat
                have hfirst := congrArg List.head? hflat
                simp at hfirst
                have hl := hvalid l (List.mem_cons_self ..)
                have hlt64 : l.length < 256 := by simp only [Dns.Label.Valid] at hl; omega
                have hmod : l.length.toUInt8.toNat = l.length := by
                  simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
                have htv : tagU8.val = l.length := by
                  have := congrArg UInt8.toNat hfirst
                  rwa [u8ToByte_toNat, hmod] at this
                have : 63 < tag.val := by scalar_tac
                simp only [Dns.Label.Valid] at hl; omega
        · have htag_pos : 1 ≤ tagU8.val := by
            have : tag.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
            omega
          have htag_le : tagU8.val ≤ 63 := by scalar_tac
          obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok tag 1#usize (by scalar_tac)
          obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ i1 (by simp at hi1v; scalar_tac)
          have hat1_eq : at1.val = at_.val + tagU8.val + 1 := by
            simp at hi1v hat1v; omega
          by_cases hfit : at1.val ≤ len.val
          · obtain ⟨r, hr, hiff⟩ := ih (len.val - at1.val) (by omega) at1 (by omega)
            refine ⟨r, ?_, ?_⟩
            · unfold names.valid_from_loop
              simp [hlt, hidx, lift, bind_ok, tag, hz, hbig, show ¬ (63 < tagU8.val) by omega, hi1, hat1, hr]
            · rw [hiff]
              constructor
              · rintro ⟨ls, hls, hls_flat⟩
                set lbl : Dns.Label :=
                  (((wire.val.take len.val).drop (at_.val + 1)).take tagU8.val).map u8ToByte
                have hlbllen : lbl.length = tagU8.val := by
                  simp [lbl, List.length_map, List.length_take, List.length_drop, hwlen]; omega
                refine ⟨lbl :: ls, ?_, ?_⟩
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · exact ⟨by omega, by omega⟩
                  · exact hls x hmem
                · rw [name_flat_cons, hhead]
                  have htag_byte : lbl.length.toUInt8 = u8ToByte tagU8 := by
                    rw [hlbllen]
                    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tagU8.val < 256)]
                    rfl
                  rw [htag_byte]
                  congr 1
                  have hsplit : ((wire.val.take len.val).drop (at_.val + 1)) =
                      ((wire.val.take len.val).drop (at_.val + 1)).take tagU8.val ++
                      ((wire.val.take len.val).drop (at_.val + 1)).drop tagU8.val :=
                    (List.take_append_drop tagU8.val _).symm
                  conv_lhs => rw [hsplit]
                  rw [List.map_append, List.drop_drop]
                  have hsum : at_.val + 1 + tagU8.val = at1.val := by omega
                  rw [hsum, hls_flat]
              · rintro ⟨n, hvalid, hflat⟩
                rw [hhead] at hflat
                cases n with
                | nil =>
                  simp [Dns.Name.flat] at hflat
                  have : tagU8.val = 0 := congrArg UInt8.toNat hflat.1
                  omega
                | cons l ls =>
                  rw [name_flat_cons] at hflat
                  have hfirst := congrArg List.head? hflat
                  simp at hfirst
                  have hl := hvalid l (List.mem_cons_self ..)
                  have hlt256 : l.length < 256 := by have := hl.2; omega
                  have hmod : l.length.toUInt8.toNat = l.length := by
                    simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
                  have hlen_l : l.length = tagU8.val := by
                    have := congrArg UInt8.toNat hfirst
                    rw [u8ToByte_toNat, hmod] at this; exact this.symm
                  have htail : ((wire.val.take len.val).drop (at_.val + 1)).map u8ToByte =
                      l ++ Dns.Name.flat ls := by
                    simpa using congrArg List.tail hflat
                  have hdrop := congrArg (List.drop tagU8.val) htail
                  rw [← List.map_drop, List.drop_drop, List.drop_append_of_le_length (by omega),
                    ← hlen_l, List.drop_length, List.nil_append] at hdrop
                  have hsum : at_.val + 1 + l.length = at1.val := by omega
                  rw [hsum] at hdrop
                  exact ⟨ls, fun x hx => hvalid x (List.mem_cons_of_mem _ hx), hdrop⟩
          · have hge : ¬ (at1 < len) := by scalar_tac
            refine ⟨false, ?_, ?_⟩
            · unfold names.valid_from_loop
              simp only [hlt, ↓reduceIte, hidx, bind_ok, lift]
              simp only [tag, hz, ↓reduceIte, hbig, hi1, hat1, bind_ok]
              unfold names.valid_from_loop
              simp [hge]
            · constructor
              · intro hf; cases hf
              · rintro ⟨n, hvalid, hflat⟩
                rw [hhead] at hflat
                cases n with
                | nil =>
                  simp [Dns.Name.flat] at hflat
                  have : tagU8.val = 0 := congrArg UInt8.toNat hflat.1
                  omega
                | cons l ls =>
                  rw [name_flat_cons] at hflat
                  have hfirst := congrArg List.head? hflat
                  simp at hfirst
                  have hl := hvalid l (List.mem_cons_self ..)
                  have hlt256 : l.length < 256 := by have := hl.2; omega
                  have hmod : l.length.toUInt8.toNat = l.length := by
                    simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
                  have hlen_l : l.length = tagU8.val := by
                    have := congrArg UInt8.toNat hfirst
                    rw [u8ToByte_toNat, hmod] at this; exact this.symm
                  have hlen_eq := congrArg List.length hflat
                  simp [List.length_map, List.length_drop, List.length_take, hwlen,
                    name_flat_length] at hlen_eq
                  have hpos : 1 ≤ Dns.Name.wireLength ls := by
                    cases ls with
                    | nil => decide
                    | cons x xs => simp [Dns.Name.wireLength]; omega
                  omega

/-- RFC 1035 2.3.4, 3.1 and RFC 2181 11: `names::Name::valid` holds iff the
name's octets are the uncompressed wire encoding (`Dns.Name.flat`) of a valid
domain name (`Dns.Name.Valid`). -/
theorem name_valid_rfc (nm : names.Name) :
    ∃ r, names.Name.valid nm = ok r ∧
      (r = true ↔ ∃ n : Dns.Name, Dns.Name.Valid n ∧
        (nm.wire.val.take nm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
          Dns.Name.flat n) := by
  have hlen : (UScalar.cast .Usize nm.len).val = nm.len.val := by scalar_tac
  have hle255 : (UScalar.cast .Usize nm.len).val ≤ 255 := by scalar_tac
  obtain ⟨r, hr, hiff⟩ := valid_from_loop_spec nm.wire (UScalar.cast .Usize nm.len)
    hle255 (UScalar.cast .Usize nm.len).val 0#usize (by simp)
  refine ⟨r, ?_, ?_⟩
  · unfold names.Name.valid names.valid_from
    simpa [lift, bind_ok] using hr
  · rw [hiff]
    simp only [hlen, show (0#usize).val = 0 from rfl, List.drop_zero]
    constructor
    · rintro ⟨n, hls, hflat⟩
      refine ⟨n, ⟨hls, ?_⟩, hflat⟩
      have hlen_eq := congrArg List.length hflat
      rw [List.length_map, List.length_take, nm.wire.property, name_flat_length] at hlen_eq
      omega
    · rintro ⟨n, ⟨hls, _⟩, hflat⟩
      exact ⟨n, hls, hflat⟩

/-! ## `zones.same_name`, `zones.below` -/

private theorem case_equal_loop_spec (a b : Slice Std.U8) (heq_len : a.length = b.length) :
    ∀ (k : Nat) (i : Std.Usize), i.val + k = a.length →
      ∃ r, fictionet_proto_domain_names.case_equal_loop a b i = ok r ∧
        (r = true ↔ ∀ j (hja : j < a.length) (hjb : j < b.length), i.val ≤ j →
          Dns.foldCase (u8ToByte (a.val[j]'hja)) = Dns.foldCase (u8ToByte (b.val[j]'hjb))) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hge : ¬ (i < Slice.len a) := by scalar_tac
    refine ⟨true, ?_, ?_⟩
    · rw [fictionet_proto_domain_names.case_equal_loop, loop]
      unfold fictionet_proto_domain_names.case_equal_loop.body
      simp [hge]
    · constructor
      · intro _ j hja _ h1; omega
      · intro _; rfl
  | succ k ih =>
    intro i hi
    have hlt : i < Slice.len a := by scalar_tac
    have hlt_a : i.val < a.val.length := by scalar_tac
    have hlt_b : i.val < b.val.length := by rw [← Slice.length, ← heq_len]; exact hlt_a
    have hia : Slice.index_usize a i = ok (a.val[i.val]'hlt_a) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt_a]
    have hib : Slice.index_usize b i = ok (b.val[i.val]'hlt_b) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt_b]
    obtain ⟨fa, hfa, hfa_eq⟩ := fold_case_eq (a.val[i.val]'hlt_a)
    obtain ⟨fb, hfb, hfb_eq⟩ := fold_case_eq (b.val[i.val]'hlt_b)
    by_cases hfeq : fa = fb
    · obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok i 1#usize (by scalar_tac)
      obtain ⟨r, hr, hiff⟩ := ih i1 (by simp at hi1v; omega)
      refine ⟨r, ?_, ?_⟩
      · rw [fictionet_proto_domain_names.case_equal_loop, loop]
        unfold fictionet_proto_domain_names.case_equal_loop.body
        simp only [hlt, ↓reduceIte, hia, hib, hfa, hfb, hfeq, bne_self_eq_false,
          Bool.false_eq_true, hi1, bind_ok]
        exact hr
      · constructor
        · intro hr1 j hja hjb h1
          by_cases hj : j = i.val
          · subst hj; rw [← hfa_eq, ← hfb_eq, hfeq]
          · exact hiff.mp hr1 j hja hjb (by simp at hi1v; omega)
        · intro hall
          exact hiff.mpr (fun j hja hjb h1 => hall j hja hjb (by simp at hi1v; omega))
    · refine ⟨false, ?_, ?_⟩
      · have hne_v : fa.val ≠ fb.val := fun h => hfeq (UScalar.eq_of_val_eq h)
        rw [fictionet_proto_domain_names.case_equal_loop, loop]
        unfold fictionet_proto_domain_names.case_equal_loop.body
        simp [hlt, hia, hib, hfa, hfb, hne_v, bind_ok]
      · constructor
        · intro hf; cases hf
        · intro hall
          have hEq := hall i.val hlt_a hlt_b (le_refl _)
          rw [← hfa_eq, ← hfb_eq] at hEq
          have : fa = fb := UScalar.eq_of_val_eq (congrArg UInt8.toNat hEq)
          exact absurd this hfeq

private theorem same_label_spec (x y : Slice Std.U8) (here there : Std.Usize)
    (l1 l2 : Dns.Label) (r1 r2 : Dns.Bytes)
    (hl1 : Dns.Label.Valid l1) (_hl2 : Dns.Label.Valid l2) (heq_len : l1.length = l2.length)
    (hx : (x.val.drop here.val).map u8ToByte = l1.length.toUInt8 :: (l1 ++ r1))
    (hy : (y.val.drop there.val).map u8ToByte = l2.length.toUInt8 :: (l2 ++ r2)) :
    ∃ b, zones.same_label x here y there = ok b ∧
      (b = true ↔ Dns.Label.canon l1 = Dns.Label.canon l2) := by
  have hxlen : here.val + 1 + l1.length ≤ x.val.length := by
    have := congrArg List.length hx
    simp [List.length_map, List.length_drop] at this
    omega
  have hylen : there.val + 1 + l2.length ≤ y.val.length := by
    have := congrArg List.length hy
    simp [List.length_map, List.length_drop] at this
    omega
  have hlt_x : ¬ (here >= Slice.len x) := by scalar_tac
  have hlt_y : ¬ (there >= Slice.len y) := by scalar_tac
  have hx_lt : here.val < x.val.length := by omega
  have hy_lt : there.val < y.val.length := by omega
  have hix : Slice.index_usize x here = ok (x.val[here.val]'hx_lt) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem hx_lt]
  have htag_eq : (x.val[here.val]'hx_lt).val = l1.length := by
    have hhead := congrArg List.head? hx
    rw [List.drop_eq_getElem_cons hx_lt, List.map_cons] at hhead
    simp at hhead
    have hlt256 : l1.length < 256 := by have := hl1.2; omega
    have := congrArg UInt8.toNat hhead
    simpa [u8ToByte_toNat, Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256] using this
  set nU : Std.Usize := UScalar.cast .Usize (x.val[here.val]'hx_lt)
  have hnv : nU.val = l1.length := by
    have : nU.val = (x.val[here.val]'hx_lt).val := by scalar_tac
    omega
  obtain ⟨aU, haU, haUv⟩ := usize_add_ok here 1#usize (by scalar_tac)
  obtain ⟨bU, hbU, hbUv⟩ := usize_add_ok there 1#usize (by scalar_tac)
  obtain ⟨remX, hremX, hremXv⟩ := usize_sub_ok (Slice.len x) aU (by simp at haUv; scalar_tac)
  obtain ⟨remY, hremY, hremYv⟩ := usize_sub_ok (Slice.len y) bU (by simp at hbUv; scalar_tac)
  have hngtx : ¬ (nU > remX) := by simp at haUv hremXv; scalar_tac
  have hngty : ¬ (nU > remY) := by simp at hbUv hremYv; scalar_tac
  obtain ⟨ea, hea, heav⟩ := usize_add_ok aU nU (by simp at haUv; scalar_tac)
  obtain ⟨eb, heb, hebv⟩ := usize_add_ok bU nU (by simp at hbUv; scalar_tac)
  have hsx : ∃ s, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) x { start := aU, «end» := ea } = ok s ∧
      s.val = (x.val.drop (here.val + 1)).take l1.length := by
    have hle1 : aU ≤ ea := by simp at haUv heav; scalar_tac
    have hle2 : ea.val ≤ x.length := by simp at haUv heav; change ea.val ≤ x.val.length; omega
    refine ⟨Slice.from (List.slice aU.val ea.val x.val)
      (by simp only [List.slice, List.length_take, List.length_drop]; scalar_tac), ?_, ?_⟩
    · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.index, hle1, hle2]
    · simp only [Slice.from, Subtype.val, Slice.val, List.slice]
      simp at haUv heav
      rw [haUv, heav, haUv, hnv, show here.val + 1 + l1.length - (here.val + 1) = l1.length by omega]
      exact Data.ListN.ListN.from_to_inverse
  have hsy : ∃ s, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) y { start := bU, «end» := eb } = ok s ∧
      s.val = (y.val.drop (there.val + 1)).take l2.length := by
    have hle1 : bU ≤ eb := by simp at hbUv hebv; scalar_tac
    have hle2 : eb.val ≤ y.length := by simp at hbUv hebv; change eb.val ≤ y.val.length; omega
    refine ⟨Slice.from (List.slice bU.val eb.val y.val)
      (by simp only [List.slice, List.length_take, List.length_drop]; scalar_tac), ?_, ?_⟩
    · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.index, hle1, hle2]
    · simp only [Slice.from, Subtype.val, Slice.val, List.slice]
      simp at hbUv hebv
      rw [hbUv, hebv, hbUv, hnv, show there.val + 1 + l1.length - (there.val + 1) = l2.length by omega]
      exact Data.ListN.ListN.from_to_inverse
  obtain ⟨sx, hsx_eq, hsx_val⟩ := hsx
  obtain ⟨sy, hsy_eq, hsy_val⟩ := hsy
  have hsx_map : sx.val.map u8ToByte = l1 := by
    rw [hsx_val]
    have htail : (x.val.drop (here.val + 1)).map u8ToByte = l1 ++ r1 := by
      rw [List.drop_eq_getElem_cons hx_lt, List.map_cons] at hx
      simpa using congrArg List.tail hx
    have := congrArg (List.take l1.length) htail
    rw [← List.map_take, List.take_left] at this
    exact this
  have hsy_map : sy.val.map u8ToByte = l2 := by
    rw [hsy_val]
    have htail : (y.val.drop (there.val + 1)).map u8ToByte = l2 ++ r2 := by
      rw [List.drop_eq_getElem_cons hy_lt, List.map_cons] at hy
      simpa using congrArg List.tail hy
    have := congrArg (List.take l2.length) htail
    rw [← List.map_take, List.take_left] at this
    exact this
  have hsx_len : sx.length = l1.length := by
    have := congrArg List.length hsx_map; simpa [Slice.length] using this
  have hsy_len : sy.length = l2.length := by
    have := congrArg List.length hsy_map; simpa [Slice.length] using this
  obtain ⟨r, hr, hiff⟩ := case_equal_loop_spec sx sy (by omega) sx.length 0#usize (by simp)
  have hce : fictionet_proto_domain_names.case_equal sx sy = ok r := by
    unfold fictionet_proto_domain_names.case_equal
    have hlen_eq : Slice.len sx = Slice.len sy := UScalar.eq_of_val_eq (by
      change sx.length = sy.length; omega)
    simp [hlen_eq, hr]
  refine ⟨r, ?_, ?_⟩
  · unfold zones.same_label
    have hngtx' : ¬ (UScalar.cast .Usize (x.val[here.val]'hx_lt) > remX) := hngtx
    have hngty' : ¬ (UScalar.cast .Usize (x.val[here.val]'hx_lt) > remY) := hngty
    have hea' : aU + UScalar.cast .Usize (x.val[here.val]'hx_lt) = ok ea := hea
    have heb' : bU + UScalar.cast .Usize (x.val[here.val]'hx_lt) = ok eb := heb
    simp only [hlt_x, hlt_y, ↓reduceIte, hix, lift, bind_ok, haU, hbU, hremX, hremY,
      hngtx', hngty', hea', heb', hsx_eq, hsy_eq, hce]
  · rw [hiff]
    constructor
    · intro hall
      unfold Dns.Label.canon
      rw [← hsx_map, ← hsy_map, List.map_map, List.map_map]
      apply List.ext_getElem
      · simp only [List.length_map]; change sx.length = sy.length; omega
      · intro j h1 h2
        simp only [List.length_map] at h1
        have hjb : j < sy.length := by change j < sx.length at h1; omega
        simpa [Function.comp_apply] using hall j h1 hjb (Nat.zero_le _)
    · intro hcanon j hja hjb _
      have hget := congrArg (fun l => l[j]?) hcanon
      unfold Dns.Label.canon at hget
      rw [← hsx_map, ← hsy_map, List.map_map, List.map_map] at hget
      simp only [List.getElem?_map, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hjb,
        Option.map_some, Option.some.injEq, Function.comp_apply] at hget
      exact hget

private theorem same_name_loop_spec (x y : Slice Std.U8) :
    ∀ (n1 n2 : Dns.Name) (here there : Std.Usize) (r1 r2 : Dns.Bytes),
      (∀ l ∈ n1, Dns.Label.Valid l) →
      (∀ l ∈ n2, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n1 ++ r1 →
      (y.val.drop there.val).map u8ToByte = Dns.Name.flat n2 ++ r2 →
      ∃ b, zones.same_name_loop x y here there = ok b ∧
        (b = true ↔ Dns.Name.Equiv n1 n2) := by
  intro n1
  induction n1 with
  | nil =>
    intro n2 here there r1 r2 _ hv2 hx hy
    have hlt_x : here < Slice.len x := by
      have := congrArg List.length hx
      simp [Dns.Name.flat, List.length_drop, Slice.length] at this; scalar_tac
    have hx_lt : here.val < x.val.length := by scalar_tac
    have hlt_y : ¬ (there >= Slice.len y) := by
      have := congrArg List.length hy
      have hpos : 1 ≤ Dns.Name.wireLength n2 := by
        cases n2 with | nil => decide | cons _ _ => simp [Dns.Name.wireLength]; omega
      rw [List.length_map, List.length_drop, List.length_append, name_flat_length] at this
      scalar_tac
    have hy_lt : there.val < y.val.length := by scalar_tac
    have hix : Slice.index_usize x here = ok (x.val[here.val]'hx_lt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hx_lt]
    have hiy : Slice.index_usize y there = ok (y.val[there.val]'hy_lt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hy_lt]
    have hx0 : x.val[here.val]'hx_lt = 0#u8 := by
      rw [List.drop_eq_getElem_cons hx_lt, List.map_cons, Dns.Name.flat] at hx
      have := congrArg List.head? hx; simp at this
      exact UScalar.eq_of_val_eq (congrArg UInt8.toNat this)
    cases n2 with
    | nil =>
      have hy0 : y.val[there.val]'hy_lt = 0#u8 := by
        rw [List.drop_eq_getElem_cons hy_lt, List.map_cons, Dns.Name.flat] at hy
        have := congrArg List.head? hy; simp at this
        exact UScalar.eq_of_val_eq (congrArg UInt8.toNat this)
      refine ⟨true, ?_, by simp [Dns.Name.Equiv, Dns.Name.canon]⟩
      unfold zones.same_name_loop; simp [hlt_x, hix, hlt_y, hiy, hx0, hy0]
    | cons l2 ls2 =>
      have hne0 : (y.val[there.val]'hy_lt).val ≠ 0 := by
        rw [List.drop_eq_getElem_cons hy_lt, List.map_cons, name_flat_cons] at hy
        have := congrArg List.head? hy; simp at this
        have hl := hv2 l2 (List.mem_cons_self ..)
        simp only [Dns.Label.Valid] at hl
        have hmod : l2.length.toUInt8.toNat = l2.length := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l2.length < 256)]
        have hval := congrArg UInt8.toNat this
        rw [u8ToByte_toNat, hmod] at hval; omega
      have hne0' : y.val[there.val]'hy_lt ≠ 0#u8 := fun h => hne0 (by rw [h]; rfl)
      refine ⟨false, ?_, ?_⟩
      · unfold zones.same_name_loop; simp [hlt_x, hix, hlt_y, hiy, hx0, hne0, hne0', Ne.symm hne0']
      · simp [Dns.Name.Equiv, Dns.Name.canon]
  | cons l1 ls1 ih =>
    intro n2 here there r1 r2 hv1 hv2 hx hy
    have hl1 := hv1 l1 (List.mem_cons_self ..)
    have hlt_x : here < Slice.len x := by
      have := congrArg List.length hx
      rw [List.length_map, List.length_drop, List.length_append, name_flat_length] at this
      have hpos : 1 ≤ Dns.Name.wireLength (l1 :: ls1) := by
        simp [Dns.Name.wireLength]; omega
      scalar_tac
    have hx_lt : here.val < x.val.length := by scalar_tac
    have hlt_y : ¬ (there >= Slice.len y) := by
      have := congrArg List.length hy
      have hpos : 1 ≤ Dns.Name.wireLength n2 := by
        cases n2 with | nil => decide | cons _ _ => simp [Dns.Name.wireLength]; omega
      rw [List.length_map, List.length_drop, List.length_append, name_flat_length] at this
      scalar_tac
    have hy_lt : there.val < y.val.length := by scalar_tac
    have hix : Slice.index_usize x here = ok (x.val[here.val]'hx_lt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hx_lt]
    have hiy : Slice.index_usize y there = ok (y.val[there.val]'hy_lt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hy_lt]
    have hxtag : (x.val[here.val]'hx_lt).val = l1.length := by
      rw [List.drop_eq_getElem_cons hx_lt, List.map_cons, name_flat_cons] at hx
      have := congrArg List.head? hx; simp at this
      have hl1' := hl1; simp only [Dns.Label.Valid] at hl1'
      have hmod : l1.length.toUInt8.toNat = l1.length := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l1.length < 256)]
      have hval := congrArg UInt8.toNat this
      rwa [u8ToByte_toNat, hmod] at hval
    have hxne0v : (x.val[here.val]'hx_lt).val ≠ 0 := by
      have := hl1.1; omega
    have hxne0 : x.val[here.val]'hx_lt ≠ 0#u8 := fun h => hxne0v (by rw [h]; rfl)
    cases n2 with
    | nil =>
      have hy0 : y.val[there.val]'hy_lt = 0#u8 := by
        rw [List.drop_eq_getElem_cons hy_lt, List.map_cons, Dns.Name.flat] at hy
        have := congrArg List.head? hy; simp at this
        exact UScalar.eq_of_val_eq (congrArg UInt8.toNat this)
      refine ⟨false, ?_, by simp [Dns.Name.Equiv, Dns.Name.canon]⟩
      unfold zones.same_name_loop; simp [hlt_x, hix, hlt_y, hiy, hy0, hxne0v, hxne0, Ne.symm hxne0]
    | cons l2 ls2 =>
      have hl2 := hv2 l2 (List.mem_cons_self ..)
      have hytag : (y.val[there.val]'hy_lt).val = l2.length := by
        rw [List.drop_eq_getElem_cons hy_lt, List.map_cons, name_flat_cons] at hy
        have := congrArg List.head? hy; simp at this
        have hl2' := hl2; simp only [Dns.Label.Valid] at hl2'
        have hmod : l2.length.toUInt8.toNat = l2.length := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l2.length < 256)]
        have hval := congrArg UInt8.toNat this
        rwa [u8ToByte_toNat, hmod] at hval
      by_cases hlen : l1.length = l2.length
      · have htageq : y.val[there.val]'hy_lt = x.val[here.val]'hx_lt :=
          UScalar.eq_of_val_eq (by omega)
        have hx' : (x.val.drop here.val).map u8ToByte =
            l1.length.toUInt8 :: (l1 ++ (Dns.Name.flat ls1 ++ r1)) := by
          rw [hx, name_flat_cons, List.cons_append, List.append_assoc]
        have hy'2 : (y.val.drop there.val).map u8ToByte =
            l2.length.toUInt8 :: (l2 ++ (Dns.Name.flat ls2 ++ r2)) := by
          rw [hy, name_flat_cons, List.cons_append, List.append_assoc]
        obtain ⟨bl, hbl, hbl_iff⟩ := same_label_spec x y here there l1 l2
          (Dns.Name.flat ls1 ++ r1) (Dns.Name.flat ls2 ++ r2) hl1 hl2 hlen hx' hy'2
        cases bl with
        | false =>
          refine ⟨false, ?_, ?_⟩
          · unfold zones.same_name_loop
            simp [hlt_x, hix, hlt_y, hiy, htageq, hxne0, hbl]
          · constructor
            · intro hf; cases hf
            · intro heq
              simp [Dns.Name.Equiv, Dns.Name.canon] at heq
              exact absurd (hbl_iff.mpr heq.1) (by decide)
        | true =>
          have htag_cast : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = l1.length := by
            have : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = (x.val[here.val]'hx_lt).val := by scalar_tac
            omega
          have hstep_x : here.val + (l1.length + 1) ≤ x.val.length := by
            have := congrArg List.length hx'
            simp [List.length_map, List.length_drop] at this; omega
          have hstep_y : there.val + (l1.length + 1) ≤ y.val.length := by
            have := congrArg List.length hy'2
            simp [List.length_map, List.length_drop] at this; omega
          obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (UScalar.cast .Usize (x.val[here.val]'hx_lt)) 1#usize (by
            have := hl1.2; scalar_tac)
          obtain ⟨here1, hhere1, hhere1v⟩ := usize_add_ok here i4 (by simp at hi4v; scalar_tac)
          obtain ⟨there1, hthere1, hthere1v⟩ := usize_add_ok there i4 (by simp at hi4v; scalar_tac)
          have hx_next : (x.val.drop here1.val).map u8ToByte = Dns.Name.flat ls1 ++ r1 := by
            have hd := congrArg (List.drop (l1.length + 1)) hx'
            rw [← List.map_drop, List.drop_drop] at hd
            simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
              List.drop_length, List.nil_append] at hd
            have hsum : here1.val = here.val + (l1.length + 1) := by simp at hi4v hhere1v; omega
            rw [hsum, hd]
          have hy_next : (y.val.drop there1.val).map u8ToByte = Dns.Name.flat ls2 ++ r2 := by
            have hd := congrArg (List.drop (l2.length + 1)) hy'2
            rw [← List.map_drop, List.drop_drop] at hd
            simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
              List.drop_length, List.nil_append] at hd
            have hsum : there1.val = there.val + (l2.length + 1) := by simp at hi4v hthere1v; omega
            rw [hsum, hd]
          obtain ⟨r, hr, hiff⟩ := ih ls2 here1 there1 r1 r2
            (fun l hl => hv1 l (List.mem_cons_of_mem _ hl))
            (fun l hl => hv2 l (List.mem_cons_of_mem _ hl)) hx_next hy_next
          refine ⟨r, ?_, ?_⟩
          · unfold zones.same_name_loop
            simp [hlt_x, hix, hlt_y, hiy, htageq, hxne0v, hxne0, hbl, lift, bind_ok, hi4, hhere1, hthere1, hr]
          · rw [hiff]
            have hlc : Dns.Label.canon l1 = Dns.Label.canon l2 := hbl_iff.mp rfl
            simp [Dns.Name.Equiv, Dns.Name.canon, hlc]
      · have htagneqv : (y.val[there.val]'hy_lt).val ≠ (x.val[here.val]'hx_lt).val := by omega
        have htagneq : y.val[there.val]'hy_lt ≠ x.val[here.val]'hx_lt := fun h =>
          htagneqv (by rw [h])
        refine ⟨false, ?_, ?_⟩
        · unfold zones.same_name_loop
          simp [hlt_x, hix, hlt_y, hiy, htagneqv, Ne.symm htagneqv, htagneq, Ne.symm htagneq]
        · constructor
          · intro hf; cases hf
          · intro heq
            simp [Dns.Name.Equiv, Dns.Name.canon] at heq
            have := congrArg List.length heq.1
            simp [Dns.Label.canon] at this
            exact absurd this hlen

/-- RFC 1035 2.3.3, RFC 4343 3: on two valid uncompressed wire names in slices
`x` and `y`, `zones::same_name` returns `true` iff `Dns.Name.Equiv` holds
(case-insensitive ASCII comparison). -/
theorem zones_same_name_rfc (x y : Slice Std.U8) (a b : Std.Usize)
    (n1 n2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hv1 : Dns.Name.Valid n1) (hv2 : Dns.Name.Valid n2)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n1 ++ r1)
    (hy : (y.val.drop b.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n2 ++ r2) :
    ∃ res, zones.same_name x a y b = ok res ∧ (res = true ↔ Dns.Name.Equiv n1 n2) :=
  same_name_loop_spec x y n1 n2 a b r1 r2 hv1.1 hv2.1 hx hy

private theorem labels_loop_spec (x : Slice Std.U8) :
    ∀ (n : Dns.Name) (here count : Std.Usize) (rest : Dns.Bytes),
      (∀ l ∈ n, Dns.Label.Valid l) →
      count.val + n.length ≤ Usize.max →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n ++ rest →
      ∃ res, zones.labels_loop x here count = ok res ∧ res.val = count.val + n.length := by
  intro n
  induction n with
  | nil =>
    intro here count rest _ _ hx
    have hlt : here < Slice.len x := by
      have := congrArg List.length hx
      simp [Dns.Name.flat, List.length_drop, Slice.length] at this; scalar_tac
    have hx_lt : here.val < x.val.length := by scalar_tac
    have hix : Slice.index_usize x here = ok (x.val[here.val]'hx_lt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hx_lt]
    have hx0 : x.val[here.val]'hx_lt = 0#u8 := by
      rw [List.drop_eq_getElem_cons hx_lt, List.map_cons, Dns.Name.flat] at hx
      have := congrArg List.head? hx; simp at this
      exact UScalar.eq_of_val_eq (congrArg UInt8.toNat this)
    refine ⟨count, ?_, by simp⟩
    unfold zones.labels_loop; simp [hlt, hix, hx0]
  | cons l ls ih =>
    intro here count rest hv hmax hx
    have hl := hv l (List.mem_cons_self ..)
    have hlt : here < Slice.len x := by
      have := congrArg List.length hx
      rw [List.length_map, List.length_drop, List.length_append, name_flat_length] at this
      have hpos : 1 ≤ Dns.Name.wireLength (l :: ls) := by
        simp [Dns.Name.wireLength]; omega
      scalar_tac
    have hx_lt : here.val < x.val.length := by scalar_tac
    have hix : Slice.index_usize x here = ok (x.val[here.val]'hx_lt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hx_lt]
    have hxtag : (x.val[here.val]'hx_lt).val = l.length := by
      rw [List.drop_eq_getElem_cons hx_lt, List.map_cons, name_flat_cons] at hx
      have := congrArg List.head? hx; simp at this
      have hl' := hl; simp only [Dns.Label.Valid] at hl'
      have hmod : l.length.toUInt8.toNat = l.length := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.length < 256)]
      have hval := congrArg UInt8.toNat this
      rwa [u8ToByte_toNat, hmod] at hval
    have hxne0v : (x.val[here.val]'hx_lt).val ≠ 0 := by
      have := hl.1; omega
    have hxne0 : x.val[here.val]'hx_lt ≠ 0#u8 := fun h => hxne0v (by rw [h]; rfl)
    have htag_cast : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = l.length := by
      have : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = (x.val[here.val]'hx_lt).val := by scalar_tac
      omega
    have hx' : (x.val.drop here.val).map u8ToByte =
        l.length.toUInt8 :: (l ++ (Dns.Name.flat ls ++ rest)) := by
      rw [hx, name_flat_cons, List.cons_append, List.append_assoc]
    have hstep : here.val + (l.length + 1) ≤ x.val.length := by
      have := congrArg List.length hx'
      simp [List.length_map, List.length_drop] at this; omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (UScalar.cast .Usize (x.val[here.val]'hx_lt)) 1#usize (by
      have := hl.2; scalar_tac)
    obtain ⟨here1, hhere1, hhere1v⟩ := usize_add_ok here i2 (by simp at hi2v; scalar_tac)
    obtain ⟨count1, hcount1, hcount1v⟩ := usize_add_ok count 1#usize (by simp at hmax; scalar_tac)
    have hx_next : (x.val.drop here1.val).map u8ToByte = Dns.Name.flat ls ++ rest := by
      have hd := congrArg (List.drop (l.length + 1)) hx'
      rw [← List.map_drop, List.drop_drop] at hd
      simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
        List.drop_length, List.nil_append] at hd
      have hsum : here1.val = here.val + (l.length + 1) := by simp at hi2v hhere1v; omega
      rw [hsum, hd]
    obtain ⟨res, hres, hresv⟩ := ih here1 count1 rest
      (fun a ha => hv a (List.mem_cons_of_mem _ ha))
      (by simp at hcount1v hmax; omega) hx_next
    refine ⟨res, ?_, ?_⟩
    · unfold zones.labels_loop
      simp [hlt, hix, hxne0v, hxne0, lift, bind_ok, hi2, hhere1, hcount1, hres]
    · simp at hcount1v hresv ⊢; omega

private theorem skip_loop_spec (x : Slice Std.U8) :
    ∀ (m : Nat) (n : Dns.Name) (here k nlim : Std.Usize) (rest : Dns.Bytes),
      k.val + m = nlim.val →
      m ≤ n.length →
      (∀ l ∈ n, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8ToByte = Dns.Name.flat n ++ rest →
      ∃ pos, zones.skip_loop x nlim here k = ok pos ∧
        (x.val.drop pos.val).map u8ToByte = Dns.Name.flat (n.drop m) ++ rest := by
  intro m
  induction m with
  | zero =>
    intro n here k nlim rest hkm _ _ hx
    have hge : ¬ (k < nlim) := by scalar_tac
    refine ⟨here, ?_, by simpa using hx⟩
    unfold zones.skip_loop; simp [hge]
  | succ m ih =>
    intro n here k nlim rest hkm hle hv hx
    cases n with
    | nil => simp at hle
    | cons l ls =>
      have hl := hv l (List.mem_cons_self ..)
      have hlt_k : k < nlim := by scalar_tac
      have hx' : (x.val.drop here.val).map u8ToByte =
          l.length.toUInt8 :: (l ++ (Dns.Name.flat ls ++ rest)) := by
        rw [hx, name_flat_cons, List.cons_append, List.append_assoc]
      have hstep : here.val + (l.length + 1) ≤ x.val.length := by
        have := congrArg List.length hx'
        simp [List.length_map, List.length_drop] at this; omega
      have hlt_x : here < Slice.len x := by scalar_tac
      have hx_lt : here.val < x.val.length := by scalar_tac
      have hoct : message.octet x here = ok (x.val[here.val]'hx_lt) := by
        unfold message.octet
        simp [hlt_x, Slice.index_usize, List.getElem?_eq_getElem hx_lt]
      have hxtag : (x.val[here.val]'hx_lt).val = l.length := by
        rw [List.drop_eq_getElem_cons hx_lt, List.map_cons] at hx'
        have := congrArg List.head? hx'; simp at this
        have hl' := hl; simp only [Dns.Label.Valid] at hl'
        have hmod : l.length.toUInt8.toNat = l.length := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.length < 256)]
        have hval := congrArg UInt8.toNat this
        rwa [u8ToByte_toNat, hmod] at hval
      have htag_cast : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = l.length := by
        have : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = (x.val[here.val]'hx_lt).val := by scalar_tac
        omega
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (UScalar.cast .Usize (x.val[here.val]'hx_lt)) 1#usize (by
        have := hl.2; scalar_tac)
      obtain ⟨here1, hhere1, hhere1v⟩ := usize_add_ok here i2 (by simp at hi2v; scalar_tac)
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok k 1#usize (by scalar_tac)
      have hx_next : (x.val.drop here1.val).map u8ToByte = Dns.Name.flat ls ++ rest := by
        have hd := congrArg (List.drop (l.length + 1)) hx'
        rw [← List.map_drop, List.drop_drop] at hd
        simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
          List.drop_length, List.nil_append] at hd
        have hsum : here1.val = here.val + (l.length + 1) := by simp at hi2v hhere1v; omega
        rw [hsum, hd]
      obtain ⟨pos, hpos, hpos_drop⟩ := ih ls here1 k1 nlim rest
        (by simp at hk1v; omega) (by simp at hle; omega)
        (fun a ha => hv a (List.mem_cons_of_mem _ ha)) hx_next
      refine ⟨pos, ?_, by simpa using hpos_drop⟩
      unfold zones.skip_loop
      simp [hlt_k, hoct, lift, bind_ok, hi2, hhere1, hk1, hpos]

private theorem isSuffix_iff_drop {α : Type _} (o n : List α) :
    o.IsSuffix n ↔ o.length ≤ n.length ∧ n.drop (n.length - o.length) = o := by
  constructor
  · rintro ⟨pre, rfl⟩
    refine ⟨by simp, ?_⟩
    simp
  · rintro ⟨hle, heq⟩
    refine ⟨n.take (n.length - o.length), ?_⟩
    have htd := List.take_append_drop (n.length - o.length) n
    rwa [heq] at htd

private theorem name_len_le_255 {n : Dns.Name} (hv : Dns.Name.Valid n) : n.length ≤ 255 := by
  have h1 : ∀ ls : Dns.Name, (∀ l ∈ ls, Dns.Label.Valid l) → ls.length ≤ Dns.Name.wireLength ls := by
    intro ls
    induction ls with
    | nil => intro _; decide
    | cons l rest ih =>
      intro h
      simp only [Dns.Name.wireLength, List.foldr_cons, List.length_cons] at ih ⊢
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
  have := h1 n hv.1
  have := hv.2
  omega

/-- RFC 1034 3.1: on two valid uncompressed wire names, `zones::below` returns
`true` iff the first name is at or below the second in the domain tree
(`Dns.Name.AtOrBelow`). -/
theorem zones_below_rfc (x y : Slice Std.U8) (a b : Std.Usize)
    (n1 n2 : Dns.Name) (r1 r2 : Dns.Bytes)
    (hv1 : Dns.Name.Valid n1) (hv2 : Dns.Name.Valid n2)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n1 ++ r1)
    (hy : (y.val.drop b.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n2 ++ r2) :
    ∃ res, zones.below x a y b = ok res ∧ (res = true ↔ Dns.Name.AtOrBelow n1 n2) := by
  have hn1 : n1.length ≤ Usize.max := by
    have := name_len_le_255 hv1; scalar_tac
  have hn2 : n2.length ≤ Usize.max := by
    have := name_len_le_255 hv2; scalar_tac
  obtain ⟨mine, hmine, hminev⟩ := labels_loop_spec x n1 a 0#usize r1 hv1.1 (by simp; omega) hx
  obtain ⟨theirs, htheirs, htheirsv⟩ := labels_loop_spec y n2 b 0#usize r2 hv2.1 (by simp; omega) hy
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_add] at hminev htheirsv
  by_cases hgt : theirs > mine
  · have hlt_mv : mine.val < theirs.val := by scalar_tac
    refine ⟨false, ?_, ?_⟩
    · unfold zones.below zones.labels
      simp [hmine, htheirs, show ¬ (theirs.val ≤ mine.val) by omega, hlt_mv, bind_ok]
    · constructor
      · intro hf; cases hf
      · intro hab
        rw [Dns.Name.AtOrBelow, isSuffix_iff_drop] at hab
        simp [Dns.Name.canon] at hab
        omega
  · have hle : n2.length ≤ n1.length := by scalar_tac
    have hnlt_mv : ¬ (mine.val < theirs.val) := by scalar_tac
    obtain ⟨diff, hdiff, hdiffv⟩ := usize_sub_ok mine theirs (by omega)
    obtain ⟨pos, hpos, hpos_drop⟩ := skip_loop_spec x (n1.length - n2.length) n1 a 0#usize diff r1
      (by scalar_tac) (by omega) hv1.1 hx
    obtain ⟨res, hres, hiff⟩ := same_name_loop_spec x y (n1.drop (n1.length - n2.length)) n2
      pos b r1 r2 (fun l hl => hv1.1 l (List.mem_of_mem_drop hl)) hv2.1 hpos_drop hy
    refine ⟨res, ?_, ?_⟩
    · unfold zones.below zones.labels zones.skip zones.same_name
      simp [hmine, htheirs, hnlt_mv, hdiff, hpos, hres, bind_ok]
    · rw [hiff, Dns.Name.AtOrBelow, isSuffix_iff_drop]
      simp only [Dns.Name.Equiv, Dns.Name.canon, List.length_map, List.map_drop, hle, true_and]

/-- `zones::labels` reads the labels of a valid name in place: its label
count (RFC 1035 3.1). -/
theorem zones_labels_rfc (x : Slice Std.U8) (a : Std.Usize) (n : Dns.Name) (r : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = Dns.Name.flat n ++ r) :
    ∃ res, zones.labels x a = ok res ∧ res.val = n.length := by
  have hn : n.length ≤ Usize.max := by
    have := name_len_le_255 hv; scalar_tac
  obtain ⟨res, h, hres⟩ := labels_loop_spec x n a 0#usize r hv.1 (by simp; omega) hx
  exact ⟨res, by unfold zones.labels; exact h, by simpa using hres⟩

end DnsEngineNames
