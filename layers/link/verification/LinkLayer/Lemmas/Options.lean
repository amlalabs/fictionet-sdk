import FictionetLayerLink
import LinkLayer.Lemmas.StationSend
import Link.Facts.Core

/-! # `ndwire::options_skip` against `Link.Nd.optionsSkip`

The walk over the Options area of a Hop-by-Hop or Destination Options header
(RFC 8200 section 4.2) answers what `rfc/link`'s `Link.Nd.optionsSkip` says
of the same octets: every option fits, and each one a node that recognizes
only Pad1 and PadN does not recognize has the action "skip over this
option". -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerOptions

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

/-- Octets `a` to `b` of `p`, as `rfc/link` reads them. -/
def octets (p : Slice U8) (a b : Nat) : _root_.Link.Bytes :=
  ((wire p).drop a).take (b - a)

theorem ofWire_toNat (x : U8) : (_root_.Link.ofWire x).toNat = x.val := rfl

theorem octets_nil (p : Slice U8) (a b : Nat) (h : b ≤ a) : octets p a b = [] := by
  simp [octets, show b - a = 0 by omega]

theorem octets_cons (p : Slice U8) (a b : Nat) (hab : a < b) (hb : b ≤ p.val.length) :
    octets p a b = _root_.Link.ofWire (p.val.getD a 0#u8) :: octets p (a + 1) b := by
  unfold octets
  have hlt : a < (wire p).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt, show b - a = (b - (a + 1)) + 1 by omega, List.take_succ_cons,
    List.getElem_map, LinkStationSend.getD_eq _ _ _ (by omega)]

theorem octets_length (p : Slice U8) (a b : Nat) (hb : b ≤ p.val.length) :
    (octets p a b).length = b - a := by
  simp [octets]; omega

theorem octets_drop (p : Slice U8) (a b k : Nat) :
    (octets p a b).drop k = octets p (a + k) b := by
  unfold octets
  rw [List.drop_take, List.drop_drop, Nat.sub_sub]

theorem index_spec (p : Slice U8) (i : Usize) (h : i.val < p.val.length) :
    Slice.index_usize p i = ok (p.val.getD i.val 0#u8) := by
  rw [LinkStationSend.getD_eq _ _ _ h]
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

/-- An option type other than Pad1 with no length octet after it does not fit. -/
theorem optionsSkip_single (t : UInt8) (ht : t.toNat ≠ 0) : _root_.Link.Nd.optionsSkip [t] = false := by
  rw [_root_.Link.Nd.optionsSkip]
  simp [ht]

/-- The loop of `ndwire::options_skip` from `at'` to `end'` answers
`optionsSkip` of the octets between them. -/
theorem options_skip_loop_spec (p : Slice U8) (end' : Usize) (hend : end'.val ≤ p.val.length) :
    ∀ (m : Nat) (at' : Usize), end'.val - at'.val = m → at'.val ≤ end'.val →
      ndwire.options_skip_loop p end' at' =
        ok (_root_.Link.Nd.optionsSkip (octets p at'.val end'.val)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro at' hm hle
  rw [ndwire.options_skip_loop]
  by_cases hlt : at' < end'
  · have hltv : at'.val < end'.val := hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), index_spec p at' (by omega), Std.bind_ok,
      octets_cons p at'.val end'.val hltv hend]
    generalize hkind : p.val.getD at'.val 0#u8 = kind
    by_cases hk0 : kind = 0#u8
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk0), hk0]
      obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have ha1v' : a1.val = at'.val + 1 := by simpa using ha1v
      rw [ha1, Std.bind_ok, ih (end'.val - a1.val) (by omega) a1 rfl (by omega), ha1v',
        show _root_.Link.ofWire 0#u8 = 0 from rfl, _root_.Link.Nd.optionsSkip_pad1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk0)]
      have hk0n : (_root_.Link.ofWire kind).toNat ≠ 0 := by
        rw [ofWire_toNat]; intro h; exact hk0 (UScalar.eq_of_val_eq h)
      obtain ⟨i, hi, hiv, _⟩ := LinkStationSend.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec (x := kind) (y := 6#i32) (by decide) (by decide))
      have hiv' : i.val = kind.val / 64 := by
        rw [hiv]; have : (6#i32).toNat = 6 := by decide
        rw [this, Nat.shiftRight_eq_div_pow]
      rw [hi, Std.bind_ok]
      by_cases hact : i ≠ 0#u8
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hact))]
        have hne : kind.val / 64 ≠ 0 := by
          rw [← hiv']; intro h; exact hact (UScalar.eq_of_val_eq h)
        by_cases hone : at'.val + 1 < end'.val
        · rw [octets_cons p (at'.val + 1) end'.val hone hend,
            _root_.Link.Nd.optionsSkip_option _ _ _ hk0n]
          simp only [ofWire_toNat, hne, decide_false, Bool.false_and]
        · rw [octets_nil p (at'.val + 1) end'.val (by omega), optionsSkip_single _ hk0n]
      · have hz : i = 0#u8 := not_not.mp hact
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hz]))]
        have hzero : kind.val / 64 = 0 := by
          rw [← hiv', hz]; rfl
        obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
          (Usize.sub_spec (x := end') (y := at') (by scalar_tac))
        rw [hi1, Std.bind_ok]
        by_cases hshort : i1 < 2#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hshort)]
          have hone : ¬ at'.val + 1 < end'.val := by scalar_tac
          rw [octets_nil p (at'.val + 1) end'.val (by omega), optionsSkip_single _ hk0n]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hshort)]
          have hone : at'.val + 1 < end'.val := by scalar_tac
          obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
          have hi2v' : i2.val = at'.val + 1 := by simpa using hi2v
          rw [hi2, Std.bind_ok, index_spec p i2 (by omega), Std.bind_ok, hi2v',
            octets_cons p (at'.val + 1) end'.val hone hend,
            _root_.Link.Nd.optionsSkip_option _ _ _ hk0n, ofWire_toNat, ofWire_toNat]
          generalize hlen : p.val.getD (at'.val + 1) 0#u8 = len
          have hlen_lt : len.val < 256 := len.hBounds
          have hcast : (UScalar.cast .Usize len).val = len.val := by
            rw [UScalar.cast_val_eq]
            have := System.Platform.numBits_eq
            cases this <;> simp [UScalarTy.numBits, *] <;> omega
          dsimp only [lift]
          rw [Std.bind_ok]
          obtain ⟨i4, hi4, hi4v⟩ := LinkStationSend.ok_of_spec
            (Usize.sub_spec (x := i1) (y := 2#usize) (by scalar_tac))
          rw [hi4, Std.bind_ok]
          have hdata : (octets p (at'.val + 1 + 1) end'.val).length = end'.val - at'.val - 2 := by
            rw [octets_length p _ _ hend]; omega
          by_cases hover : i4 < UScalar.cast .Usize len
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hover)]
            have hlong : ¬ len.val ≤ end'.val - at'.val - 2 := by scalar_tac
            simp only [hzero, hdata, hlong, decide_true, decide_false, Bool.true_and,
              Bool.false_and]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hover)]
            have hfits : len.val ≤ end'.val - at'.val - 2 := by scalar_tac
            obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := 2#usize) (y := UScalar.cast .Usize len) (by scalar_tac))
            obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := at') (y := i5) (by scalar_tac))
            have ha1v' : a1.val = at'.val + 1 + 1 + len.val := by scalar_tac
            rw [hi5, Std.bind_ok, ha1, Std.bind_ok,
              ih (end'.val - a1.val) (by omega) a1 rfl (by omega),
              octets_drop p (at'.val + 1 + 1) end'.val len.val, ha1v']
            simp only [hzero, hdata, hfits, decide_true, Bool.true_and]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), octets_nil p at'.val end'.val (by scalar_tac)]
    simp

/-- `ndwire::options_skip p a b` answers `optionsSkip` of octets `a` to `b`. -/
theorem options_skip_spec (p : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ p.val.length) :
    ndwire.options_skip p a b = ok (_root_.Link.Nd.optionsSkip (octets p a.val b.val)) :=
  options_skip_loop_spec p b hb _ a rfl hab

end LinkLayerOptions

#print axioms LinkLayerOptions.options_skip_spec
