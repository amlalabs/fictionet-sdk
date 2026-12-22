import FictionetProtoDhcp.Groups.dhcp_emit_direct_loop
import Library
import DhcpEncodeTotal
import DhcpEngine.Effect.Result
import FictionetProtoDhcp.Groups.dhcp_encode_message_padded

/-! # `dhcp::encode_message_padded`, the one place proofs read it

Form: Run + iff (`EncodePaddedRun`, `encode_message_padded_effect`), eleven
outcomes (nine constructors, two of them padded or not by `PadRun`).

`encode_message_padded` writes the fixed part, checks the options, and
writes them: straight into the options field when they fit its room
(`optionRoom`), otherwise into the 'file' and 'sname' fields the fixed
part's overload names (RFC 2132 §9.3), as `pack_overload` places them. A
message shorter than `min_len` is padded with zeros to it. It refuses with
`NoRoom` when the window (`encodeWindow`) has no options field or is
shorter than `min_len`, and when the options fit nowhere.
`encode_message_padded_effect` is the only proof that unfolds
`dhcp.encode_message_padded`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The octets of an output buffer a message may use: the buffer, at most
`dhcp::MAX_MESSAGE`. -/
def encodeWindow (out : Slice U8) : Nat := min out.val.length dhcp.MAX_MESSAGE.val

/-- The room of the options field in that window, less its end option. -/
def optionRoom (out : Slice U8) : Nat := encodeWindow out - dhcp.MIN_MESSAGE.val - 1

/-- The room an overloaded field gives: `cap` when it carries options. -/
def areaCap (used : Bool) (cap : Nat) : Nat := if used then cap else 0

/-- Padding a message of `len` octets in `out` to `min_len`: zeros from
`len` to `min_len` when it is shorter, nothing otherwise. -/
inductive PadRun (min_len len : Usize) (out : Slice U8) : Usize → Slice U8 → Prop
  | pad {s : Slice U8} {back : Slice U8 → Slice U8} {s1 : Slice U8}
      (short : len.val < min_len.val)
      (index_eq : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start := len, «end» := min_len } = ok (s, back))
      (fill_eq : core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok s1) :
      PadRun min_len len out min_len (back s1)
  | long (long : min_len.val ≤ len.val) : PadRun min_len len out len out

/-- A run of `dhcp::encode_message_padded`, one constructor per outcome. -/
inductive EncodePaddedRun (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) (min_len : Usize) (out : Slice U8) :
    core.result.Result Usize dhcp.EncodeError → Slice U8 → Prop
  /-- The fixed part is refused. -/
  | fixedErr {e : dhcp.EncodeError} {out1 : Slice U8}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Err e, out1)) :
      EncodePaddedRun fixed sname file options values min_len out (.Err e) out1
  /-- The options are refused. -/
  | optionsErr {out1 : Slice U8} {e : dhcp.EncodeError}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Err e)) :
      EncodePaddedRun fixed sname file options values min_len out (.Err e) out1
  /-- The window has no options field, or is shorter than `min_len`. -/
  | noWindow {out1 : Slice U8} {cost : Usize}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (no_window : encodeWindow out1 ≤ dhcp.MIN_MESSAGE.val ∨ encodeWindow out1 < min_len.val) :
      EncodePaddedRun fixed sname file options values min_len out (.Err .NoRoom) out1
  /-- The options fit the options field and are written there. -/
  | direct {out1 : Slice U8} {cost len : Usize} {out2 : Slice U8} {n : Usize} {out' : Slice U8}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (window : dhcp.MIN_MESSAGE.val < encodeWindow out1)
      (holds : min_len.val ≤ encodeWindow out1)
      (fits : cost.val ≤ optionRoom out1)
      (emit_eq : dhcp.emit_direct fixed.overload options values out1 = ok (len, out2))
      (padded : PadRun min_len len out2 n out') :
      EncodePaddedRun fixed sname file options values min_len out (.Ok n) out'
  /-- The options overflow an options field too small to start an overload. -/
  | tight {out1 : Slice U8} {cost : Usize}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (window : dhcp.MIN_MESSAGE.val < encodeWindow out1)
      (holds : min_len.val ≤ encodeWindow out1)
      (over : optionRoom out1 < cost.val)
      (tight : optionRoom out1 < 3) :
      EncodePaddedRun fixed sname file options values min_len out (.Err .NoRoom) out1
  /-- The overflow is more than the overloaded fields hold. -/
  | short {out1 : Slice U8} {cost : Usize} {bf bs : Bool}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (window : dhcp.MIN_MESSAGE.val < encodeWindow out1)
      (holds : min_len.val ≤ encodeWindow out1)
      (over : optionRoom out1 < cost.val)
      (roomy : 3 ≤ optionRoom out1)
      (file_eq : dhcp.Overload.file fixed.overload = ok bf)
      (sname_eq : dhcp.Overload.sname fixed.overload = ok bs)
      (short : areaCap bf 127 + areaCap bs 63 < cost.val - optionRoom out1) :
      EncodePaddedRun fixed sname file options values min_len out (.Err .NoRoom) out1
  /-- `pack_overload` finds no placement of the overflow. -/
  | unpacked {out1 : Slice U8} {cost : Usize} {bf bs : Bool} {fCap sCap need : Usize}
      {areaF areaS : Array U8 256#usize}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (window : dhcp.MIN_MESSAGE.val < encodeWindow out1)
      (holds : min_len.val ≤ encodeWindow out1)
      (over : optionRoom out1 < cost.val)
      (roomy : 3 ≤ optionRoom out1)
      (file_eq : dhcp.Overload.file fixed.overload = ok bf)
      (sname_eq : dhcp.Overload.sname fixed.overload = ok bs)
      (fits_areas : cost.val - optionRoom out1 ≤ areaCap bf 127 + areaCap bs 63)
      (f_cap : fCap.val = areaCap bf 127) (s_cap : sCap.val = areaCap bs 63)
      (need_eq : need.val = cost.val - optionRoom out1)
      (pack_eq : dhcp.pack_overload options fCap sCap need (Array.repeat 256#usize 0#u8)
        (Array.repeat 256#usize 0#u8) = ok (false, areaF, areaS)) :
      EncodePaddedRun fixed sname file options values min_len out (.Err .NoRoom) out1
  /-- The overflow is placed, and `emit_allocated` refuses. -/
  | allocErr {out1 : Slice U8} {cost : Usize} {bf bs : Bool} {fCap sCap need : Usize}
      {areaF areaS : Array U8 256#usize} {e : dhcp.EncodeError} {out2 : Slice U8}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (window : dhcp.MIN_MESSAGE.val < encodeWindow out1)
      (holds : min_len.val ≤ encodeWindow out1)
      (over : optionRoom out1 < cost.val)
      (roomy : 3 ≤ optionRoom out1)
      (file_eq : dhcp.Overload.file fixed.overload = ok bf)
      (sname_eq : dhcp.Overload.sname fixed.overload = ok bs)
      (fits_areas : cost.val - optionRoom out1 ≤ areaCap bf 127 + areaCap bs 63)
      (f_cap : fCap.val = areaCap bf 127) (s_cap : sCap.val = areaCap bs 63)
      (need_eq : need.val = cost.val - optionRoom out1)
      (pack_eq : dhcp.pack_overload options fCap sCap need (Array.repeat 256#usize 0#u8)
        (Array.repeat 256#usize 0#u8) = ok (true, areaF, areaS))
      (alloc_eq : dhcp.emit_allocated fixed options values areaF areaS out1 = ok (.Err e, out2)) :
      EncodePaddedRun fixed sname file options values min_len out (.Err e) out2
  /-- The overflow is placed and written by `emit_allocated`. -/
  | allocated {out1 : Slice U8} {cost : Usize} {bf bs : Bool} {fCap sCap need : Usize}
      {areaF areaS : Array U8 256#usize} {len : Usize} {out2 : Slice U8} {n : Usize} {out' : Slice U8}
      (fixed_eq : dhcp.write_fixed fixed sname file out = ok (.Ok (), out1))
      (options_eq : dhcp.validate_options fixed options values = ok (.Ok cost))
      (window : dhcp.MIN_MESSAGE.val < encodeWindow out1)
      (holds : min_len.val ≤ encodeWindow out1)
      (over : optionRoom out1 < cost.val)
      (roomy : 3 ≤ optionRoom out1)
      (file_eq : dhcp.Overload.file fixed.overload = ok bf)
      (sname_eq : dhcp.Overload.sname fixed.overload = ok bs)
      (fits_areas : cost.val - optionRoom out1 ≤ areaCap bf 127 + areaCap bs 63)
      (f_cap : fCap.val = areaCap bf 127) (s_cap : sCap.val = areaCap bs 63)
      (need_eq : need.val = cost.val - optionRoom out1)
      (pack_eq : dhcp.pack_overload options fCap sCap need (Array.repeat 256#usize 0#u8)
        (Array.repeat 256#usize 0#u8) = ok (true, areaF, areaS))
      (alloc_eq : dhcp.emit_allocated fixed options values areaF areaS out1 = ok (.Ok len, out2))
      (padded : PadRun min_len len out2 n out') :
      EncodePaddedRun fixed sname file options values min_len out (.Ok n) out'

theorem cap_val (b : Bool) (c : Usize) (z : Usize)
    (h : (if b then ok c else ok 0#usize : Result Usize) = ok z) : z.val = areaCap b c.val := by
  unfold areaCap
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> cases ok_inj h <;> simp

theorem cap_eq (b : Bool) (c : Usize) (z : Usize) (h : z.val = areaCap b c.val) :
    (if b then ok c else ok 0#usize : Result Usize) = ok z := by
  unfold areaCap at h
  cases b
  · have hz : z = 0#usize := UScalar.eq_of_val_eq (by simpa using h)
    simp [hz]
  · have hz : z = c := UScalar.eq_of_val_eq (by simpa using h)
    simp [hz]

theorem cap_ok (b : Bool) (c : Usize) : ∃ z : Usize,
    (if b then ok c else ok 0#usize : Result Usize) = ok z := by
  split <;> exact ⟨_, rfl⟩

theorem caps_small (bf bs : Bool) : areaCap bf 127 + areaCap bs 63 ≤ 190 := by
  unfold areaCap; split <;> split <;> omega

theorem window_val (out1 : Slice U8) (L : Usize)
    (h : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE
      else ok (Slice.len out1) : Result Usize) = ok L) : L.val = encodeWindow out1 := by
  unfold encodeWindow
  split at h
  · rename_i hgt
    cases ok_inj h
    have : dhcp.MAX_MESSAGE.val < out1.val.length := hgt
    omega
  · rename_i hgt
    cases ok_inj h
    have : ¬ dhcp.MAX_MESSAGE.val < out1.val.length := hgt
    have e : (Slice.len out1).val = out1.val.length := rfl
    omega

theorem window_eq (out1 : Slice U8) : ∃ L : Usize,
    (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE
      else ok (Slice.len out1) : Result Usize) = ok L := by
  split <;> exact ⟨_, rfl⟩

/-- The run of `encode_message_padded` from its answer. -/
theorem encode_message_padded_to_run {fixed : dhcp.Fixed} {sname file : Slice U8}
    {options : Slice dhcp.OptionEntry} {values : Slice U8} {min_len : Usize} {out : Slice U8}
    {r : core.result.Result Usize dhcp.EncodeError} {out' : Slice U8}
    (h : dhcp.encode_message_padded fixed sname file options values min_len out = ok (r, out')) :
    EncodePaddedRun fixed sname file options values min_len out r out' := by
  unfold dhcp.encode_message_padded at h
  dsimp only at h
  obtain ⟨⟨r0, out1⟩, hwf, -⟩ := bind_eq_ok.mp h
  rw [hwf, DhcpEncodeTotal.bind_ok₂] at h
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .fixedErr hwf
  | Ok u =>
    cases u
    simp only [Library.result_branch_ok, bind_ok] at h
    obtain ⟨r1, hvo, h⟩ := bind_eq_ok.mp h
    cases r1 with
    | Err e =>
      simp only [Library.result_branch_err, Library.result_residual_same, bind_ok] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .optionsErr hwf hvo
    | Ok cost =>
      simp only [Library.result_branch_ok, bind_ok] at h
      obtain ⟨L, hL, h⟩ := bind_eq_ok.mp h
      have hLv : L.val = encodeWindow out1 := window_val out1 L hL
      split at h
      · rename_i hno
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        refine .noWindow hwf hvo ?_
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hno
        rcases hno with hno | hno
        · left; have : L.val ≤ dhcp.MIN_MESSAGE.val := hno; omega
        · right; have : L.val < min_len.val := hno; omega
      · rename_i hno
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hno
        have hwin : dhcp.MIN_MESSAGE.val < encodeWindow out1 := by
          have : ¬ L.val ≤ dhcp.MIN_MESSAGE.val := hno.1; omega
        have hhold : min_len.val ≤ encodeWindow out1 := by
          have : ¬ L.val < min_len.val := hno.2; omega
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
        obtain ⟨cap, hcap, h⟩ := bind_eq_ok.mp h
        have hcapv : cap.val = optionRoom out1 := by
          have h1 := sub_val hi1
          have h2 := sub_val hcap
          unfold optionRoom
          simp at h2
          omega
        split at h
        · rename_i hfit
          obtain ⟨⟨len, out2⟩, hed, -⟩ := bind_eq_ok.mp h
          rw [hed, DhcpEncodeTotal.bind_ok₂] at h
          have hfit' : cost.val ≤ optionRoom out1 := by
            have : cost.val ≤ cap.val := hfit; omega
          split at h
          · rename_i hlt
            obtain ⟨⟨s, back⟩, hix, -⟩ := bind_eq_ok.mp h
            rw [hix, DhcpEncodeTotal.bind_ok₂] at h
            obtain ⟨s1, hfill, h⟩ := bind_eq_ok.mp h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact .direct hwf hvo hwin hhold hfit' hed (.pad hlt hix hfill)
          · rename_i hge
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact .direct hwf hvo hwin hhold hfit' hed (.long (Nat.le_of_not_lt hge))
        · rename_i hover
          have hover' : optionRoom out1 < cost.val := by
            have : ¬ cost.val ≤ cap.val := hover; omega
          split at h
          · rename_i htight
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact .tight hwf hvo hwin hhold hover' (by
              have : cap.val < (3#usize).val := htight; simp at this; omega)
          · rename_i hroomy
            have hroomy' : 3 ≤ optionRoom out1 := by
              have : ¬ cap.val < (3#usize).val := hroomy; simp at this; omega
            obtain ⟨bf, hbf, h⟩ := bind_eq_ok.mp h
            obtain ⟨fCap, hfc, h⟩ := bind_eq_ok.mp h
            obtain ⟨bs, hbs, h⟩ := bind_eq_ok.mp h
            obtain ⟨sCap, hsc, h⟩ := bind_eq_ok.mp h
            obtain ⟨need, hneed, h⟩ := bind_eq_ok.mp h
            obtain ⟨tot, htot, h⟩ := bind_eq_ok.mp h
            have hfcv : fCap.val = areaCap bf 127 := by simpa using cap_val bf 127#usize fCap hfc
            have hscv : sCap.val = areaCap bs 63 := by simpa using cap_val bs 63#usize sCap hsc
            have hneedv : need.val = cost.val - optionRoom out1 := by
              have := sub_val hneed; omega
            have htotv : tot.val = fCap.val + sCap.val := add_val htot
            split at h
            · rename_i hshort
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
              exact .short hwf hvo hwin hhold hover' hroomy' hbf hbs (by
                have : tot.val < need.val := hshort; omega)
            · rename_i hfits
              have hfits' : cost.val - optionRoom out1 ≤ areaCap bf 127 + areaCap bs 63 := by
                have : ¬ tot.val < need.val := hfits; omega
              obtain ⟨⟨b2, areaF, areaS⟩, hpack, -⟩ := bind_eq_ok.mp h
              rw [hpack, DhcpEncodeTotal.bind_ok₃] at h
              split at h
              · rename_i hb2
                subst hb2
                obtain ⟨⟨r2, out2⟩, halloc, -⟩ := bind_eq_ok.mp h
                rw [halloc, DhcpEncodeTotal.bind_ok₂] at h
                cases r2 with
                | Err e =>
                  simp only [Library.result_branch_err, Library.result_residual_same,
                    bind_ok] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
                  exact .allocErr hwf hvo hwin hhold hover' hroomy' hbf hbs hfits' hfcv hscv
                    hneedv hpack halloc
                | Ok len =>
                  simp only [Library.result_branch_ok, bind_ok] at h
                  split at h
                  · rename_i hlt
                    obtain ⟨⟨s, back⟩, hix, -⟩ := bind_eq_ok.mp h
                    rw [hix, DhcpEncodeTotal.bind_ok₂] at h
                    obtain ⟨s1, hfill, h⟩ := bind_eq_ok.mp h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
                    exact .allocated hwf hvo hwin hhold hover' hroomy' hbf hbs hfits' hfcv hscv
                      hneedv hpack halloc (.pad hlt hix hfill)
                  · rename_i hge
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
                    exact .allocated hwf hvo hwin hhold hover' hroomy' hbf hbs hfits' hfcv hscv
                      hneedv hpack halloc (.long (Nat.le_of_not_lt hge))
              · rename_i hb2
                simp only [Bool.not_eq_true] at hb2
                subst hb2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
                exact .unpacked hwf hvo hwin hhold hover' hroomy' hbf hbs hfits' hfcv hscv
                  hneedv hpack

/-- The window step and the room steps of a run that has a window: the
window `limit`, the test that it has room, and the options room `cap`. -/
structure RoomSteps (out1 : Slice U8) (min_len limit i1 cap : Usize) : Prop where
  window : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE
    else ok (Slice.len out1) : Result Usize) = ok limit
  roomy : ((limit <= dhcp.MIN_MESSAGE) || (min_len > limit)) = false
  past_fixed : limit - dhcp.MIN_MESSAGE = ok i1
  less_end : i1 - 1#usize = ok cap
  cap_val : cap.val = optionRoom out1

theorem room_steps (out1 : Slice U8) (min_len : Usize)
    (hwin : dhcp.MIN_MESSAGE.val < encodeWindow out1) (hhold : min_len.val ≤ encodeWindow out1) :
    ∃ limit i1 cap : Usize, RoomSteps out1 min_len limit i1 cap := by
  obtain ⟨L, hL⟩ := window_eq out1
  have hLv := window_val out1 L hL
  obtain ⟨i1, hi1, hi1v, -⟩ :=
    ok_of_spec (Usize.sub_spec (x := L) (y := dhcp.MIN_MESSAGE) (by omega))
  obtain ⟨cap, hcap, hcapv, -⟩ :=
    ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize) (by simp; omega))
  refine ⟨L, i1, cap, ?_⟩
  refine
    { window := hL
      roomy := ?_
      past_fixed := hi1
      less_end := hcap
      cap_val := ?_ }
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => by have : L.val ≤ dhcp.MIN_MESSAGE.val := h; omega,
      fun h => by have : L.val < min_len.val := h; omega⟩
  · unfold optionRoom; simp at hcapv; omega

/-- `encode_message_padded` answers as a run says. -/
theorem encode_message_padded_of_run {fixed : dhcp.Fixed} {sname file : Slice U8}
    {options : Slice dhcp.OptionEntry} {values : Slice U8} {min_len : Usize} {out : Slice U8}
    {r : core.result.Result Usize dhcp.EncodeError} {out' : Slice U8}
    (run : EncodePaddedRun fixed sname file options values min_len out r out') :
    dhcp.encode_message_padded fixed sname file options values min_len out = ok (r, out') := by
  unfold dhcp.encode_message_padded
  dsimp only
  cases run with
  | fixedErr hwf =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
  | optionsErr hwf hvo =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo, Library.result_branch_err,
      Library.result_residual_same]
  | noWindow hwf hvo hno =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, hL⟩ := window_eq _
    have hLv := window_val _ L hL
    rw [hL, bind_ok]
    have hc : ((L <= dhcp.MIN_MESSAGE) || (min_len > L)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hno with hno | hno
      · left; change L.val ≤ dhcp.MIN_MESSAGE.val; omega
      · right; change L.val < min_len.val; omega
    rw [ite_eq_left hc]
  | @direct out1 cost len out2 n out' hwf hvo hwin hhold hfit hed hpad =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, i1, cap, rs⟩ := room_steps _ min_len hwin hhold
    have hcapv := rs.cap_val
    rw [rs.window, bind_ok, ite_eq_right (by rw [rs.roomy]; simp), rs.past_fixed, bind_ok,
      rs.less_end, bind_ok,
      ite_eq_left (show cost <= cap from by change _ ≤ cap.val; omega), hed, DhcpEncodeTotal.bind_ok₂]
    cases hpad with
    | pad hlt hix hfill =>
      rw [ite_eq_left (show min_len > len from hlt), hix, DhcpEncodeTotal.bind_ok₂]
      rw [hfill, bind_ok]
    | long hge =>
      rw [ite_eq_right (show ¬ (min_len > len) from fun h => by
        have : len.val < min_len.val := h; omega)]
  | @tight out1 cost hwf hvo hwin hhold hover htight =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, i1, cap, rs⟩ := room_steps _ min_len hwin hhold
    have hcapv := rs.cap_val
    rw [rs.window, bind_ok, ite_eq_right (by rw [rs.roomy]; simp), rs.past_fixed, bind_ok,
      rs.less_end, bind_ok,
      ite_eq_right (show ¬ (cost <= cap) from by change ¬ _ ≤ cap.val; omega),
      ite_eq_left (show cap < 3#usize from by change cap.val < (3#usize).val; simp; omega)]
  | @short out1 cost bf bs hwf hvo hwin hhold hover hroomy hbf hbs hshort =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, i1, cap, rs⟩ := room_steps _ min_len hwin hhold
    have hcapv := rs.cap_val
    rw [rs.window, bind_ok, ite_eq_right (by rw [rs.roomy]; simp), rs.past_fixed, bind_ok,
      rs.less_end, bind_ok,
      ite_eq_right (show ¬ (cost <= cap) from by change ¬ _ ≤ cap.val; omega),
      ite_eq_right (show ¬ (cap < 3#usize) from by change ¬ cap.val < (3#usize).val; simp; omega),
      hbf, bind_ok]
    obtain ⟨fCap, hfc⟩ := cap_ok bf 127#usize
    obtain ⟨sCap, hsc⟩ := cap_ok bs 63#usize
    have hfcv : fCap.val = areaCap bf 127 := by simpa using cap_val _ _ _ hfc
    have hscv : sCap.val = areaCap bs 63 := by simpa using cap_val _ _ _ hsc
    rw [hfc, bind_ok, hbs, bind_ok, hsc, bind_ok]
    obtain ⟨need, hneed, hneedv, -⟩ := ok_of_spec (Usize.sub_spec (x := cost) (y := cap) (by omega))
    obtain ⟨tot, htot, htotv⟩ := ok_of_spec (Usize.add_spec (x := fCap) (y := sCap) (by
      have := caps_small bf bs; rw [hfcv, hscv]; scalar_tac))
    rw [hneed, bind_ok, htot, bind_ok,
      ite_eq_left (show need > tot from by change tot.val < need.val; omega)]
  | @unpacked out1 cost bf bs fCap sCap need areaF areaS hwf hvo hwin hhold hover hroomy hbf hbs hfits
      hfc hsc hneedv hpack =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, i1, cap, rs⟩ := room_steps _ min_len hwin hhold
    have hcapv := rs.cap_val
    rw [rs.window, bind_ok, ite_eq_right (by rw [rs.roomy]; simp), rs.past_fixed, bind_ok,
      rs.less_end, bind_ok,
      ite_eq_right (show ¬ (cost <= cap) from by change ¬ _ ≤ cap.val; omega),
      ite_eq_right (show ¬ (cap < 3#usize) from by change ¬ cap.val < (3#usize).val; simp; omega),
      hbf, bind_ok, cap_eq _ _ fCap (by simpa using hfc), bind_ok, hbs, bind_ok,
      cap_eq _ _ sCap (by simpa using hsc), bind_ok]
    obtain ⟨need', hneed, hneedv', -⟩ :=
      ok_of_spec (Usize.sub_spec (x := cost) (y := cap) (by omega))
    have hn : need' = need := UScalar.eq_of_val_eq (by rw [hneedv', hneedv, hcapv])
    subst hn
    obtain ⟨tot, htot, htotv⟩ := ok_of_spec (Usize.add_spec (x := fCap) (y := sCap) (by
      have := caps_small bf bs; rw [hfc, hsc]; scalar_tac))
    rw [hneed, bind_ok, htot, bind_ok,
      ite_eq_right (show ¬ (need' > tot) from by change ¬ tot.val < need'.val; omega), hpack, DhcpEncodeTotal.bind_ok₃,
      ite_eq_right (by simp)]
  | @allocErr out1 cost bf bs fCap sCap need areaF areaS e out2 hwf hvo hwin hhold hover hroomy hbf hbs
      hfits hfc hsc hneedv hpack halloc =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, i1, cap, rs⟩ := room_steps _ min_len hwin hhold
    have hcapv := rs.cap_val
    rw [rs.window, bind_ok, ite_eq_right (by rw [rs.roomy]; simp), rs.past_fixed, bind_ok,
      rs.less_end, bind_ok,
      ite_eq_right (show ¬ (cost <= cap) from by change ¬ _ ≤ cap.val; omega),
      ite_eq_right (show ¬ (cap < 3#usize) from by change ¬ cap.val < (3#usize).val; simp; omega),
      hbf, bind_ok, cap_eq _ _ fCap (by simpa using hfc), bind_ok, hbs, bind_ok,
      cap_eq _ _ sCap (by simpa using hsc), bind_ok]
    obtain ⟨need', hneed, hneedv', -⟩ :=
      ok_of_spec (Usize.sub_spec (x := cost) (y := cap) (by omega))
    have hn : need' = need := UScalar.eq_of_val_eq (by rw [hneedv', hneedv, hcapv])
    subst hn
    obtain ⟨tot, htot, htotv⟩ := ok_of_spec (Usize.add_spec (x := fCap) (y := sCap) (by
      have := caps_small bf bs; rw [hfc, hsc]; scalar_tac))
    rw [hneed, bind_ok, htot, bind_ok,
      ite_eq_right (show ¬ (need' > tot) from by change ¬ tot.val < need'.val; omega), hpack, DhcpEncodeTotal.bind_ok₃]
    rw [ite_eq_left rfl, halloc, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
  | @allocated out1 cost bf bs fCap sCap need areaF areaS len out2 n out' hwf hvo hwin hhold hover hroomy
      hbf hbs hfits hfc hsc hneedv hpack halloc hpad =>
    rw [hwf, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok, hvo]
    obtain ⟨L, i1, cap, rs⟩ := room_steps _ min_len hwin hhold
    have hcapv := rs.cap_val
    rw [rs.window, bind_ok, ite_eq_right (by rw [rs.roomy]; simp), rs.past_fixed, bind_ok,
      rs.less_end, bind_ok,
      ite_eq_right (show ¬ (cost <= cap) from by change ¬ _ ≤ cap.val; omega),
      ite_eq_right (show ¬ (cap < 3#usize) from by change ¬ cap.val < (3#usize).val; simp; omega),
      hbf, bind_ok, cap_eq _ _ fCap (by simpa using hfc), bind_ok, hbs, bind_ok,
      cap_eq _ _ sCap (by simpa using hsc), bind_ok]
    obtain ⟨need', hneed, hneedv', -⟩ :=
      ok_of_spec (Usize.sub_spec (x := cost) (y := cap) (by omega))
    have hn : need' = need := UScalar.eq_of_val_eq (by rw [hneedv', hneedv, hcapv])
    subst hn
    obtain ⟨tot, htot, htotv⟩ := ok_of_spec (Usize.add_spec (x := fCap) (y := sCap) (by
      have := caps_small bf bs; rw [hfc, hsc]; scalar_tac))
    rw [hneed, bind_ok, htot, bind_ok,
      ite_eq_right (show ¬ (need' > tot) from by change ¬ tot.val < need'.val; omega), hpack, DhcpEncodeTotal.bind_ok₃]
    rw [ite_eq_left rfl, halloc, DhcpEncodeTotal.bind_ok₂]
    simp only [Library.result_branch_ok, bind_ok]
    cases hpad with
    | pad hlt hix hfill =>
      rw [ite_eq_left (show min_len > len from hlt), hix, DhcpEncodeTotal.bind_ok₂]
      rw [hfill, bind_ok]
    | long hge =>
      rw [ite_eq_right (show ¬ (min_len > len) from fun h => by
        have : len.val < min_len.val := h; omega)]

/-- The effect lemma of `dhcp::encode_message_padded`. -/
theorem encode_message_padded_effect (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) (min_len : Usize) (out : Slice U8)
    (r : core.result.Result Usize dhcp.EncodeError) (out' : Slice U8) :
    dhcp.encode_message_padded fixed sname file options values min_len out = ok (r, out') ↔
      EncodePaddedRun fixed sname file options values min_len out r out' :=
  ⟨encode_message_padded_to_run, encode_message_padded_of_run⟩

end DhcpEffect
