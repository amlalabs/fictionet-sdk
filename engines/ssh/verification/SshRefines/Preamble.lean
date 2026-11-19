import SshRefines.PreambleScan
import SshRefines.Utf8
import SshRefines.Sends

/-! # `preamble_refines`

RFC 4253 section 4.2: before its identification the server may send other
lines. Each is UTF-8, holds no CR or LF, and does not start with "SSH-".
`EngineStep.preamble` states this with Lean core's `String.fromUTF8?`.

* `utf8_lead_spec`, `utf8_tail_spec`: the Rust table functions are
  `PreambleScan.lead` and `Ssh.utf8Tail` on the byte's value.
* `preamble_ok_loop_spec`: the translated loop from position `pos` returns
  `PreambleScan.scan` of the bytes from `pos`, by induction on the bytes
  left.
* `starts_ssh_spec`: `names.starts_ssh` tests whether the first four bytes
  are "SSH-".
* `preamble_ok_spec`: so `preamble_ok` is the spec's premises
  (`PreambleScan.scan_eq` and `Utf8.validUtf8_iff_fromUTF8`).
* `preamble_refines`: the step refines `EngineStep.preamble`, or refuses
  exactly when the spec has no step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View PreambleScan

variable {B N M A W : Type}

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem u8_toNat (x : Std.U8) : (u8 x).toNat = x.val := by
  simp [u8]

/-- The nine rows of RFC 3629's table, by the lead byte's value. -/
theorem lead_cases (b : UInt8) :
    (b.toNat ≤ 127 ∧ lead b = (0, 0, 0)) ∨
    (194 ≤ b.toNat ∧ b.toNat ≤ 223 ∧ lead b = (1, 128, 191)) ∨
    (b.toNat = 224 ∧ lead b = (2, 160, 191)) ∨
    (((225 ≤ b.toNat ∧ b.toNat ≤ 236) ∨ (238 ≤ b.toNat ∧ b.toNat ≤ 239)) ∧
      lead b = (2, 128, 191)) ∨
    (b.toNat = 237 ∧ lead b = (2, 128, 159)) ∨
    (b.toNat = 240 ∧ lead b = (3, 144, 191)) ∨
    (241 ≤ b.toNat ∧ b.toNat ≤ 243 ∧ lead b = (3, 128, 191)) ∨
    (b.toNat = 244 ∧ lead b = (3, 128, 143)) ∨
    (((128 ≤ b.toNat ∧ b.toNat ≤ 193) ∨ 245 ≤ b.toNat) ∧ lead b = (4, 0, 0)) := by
  have bound := b.toNat_lt
  unfold lead
  split_ifs <;> bytes_nat <;> simp_all <;> omega

theorem utf8_tail_spec (x : Std.U8) : step.utf8_tail x = ok (Ssh.utf8Tail (u8 x)) := by
  have h := u8_toNat x
  unfold step.utf8_tail Ssh.utf8Tail
  by_cases a : 128 ≤ x.val <;> by_cases b : x.val ≤ 191 <;>
    simp [a, b, toNat_le, h]


/-- The Rust `utf8_lead` returns the row `PreambleScan.lead` gives the byte.
Each case follows the translated if-tree along the path the byte's value
selects (`ite_eq_left`, `ite_eq_right`); the tree is too large to split whole. -/
theorem utf8_lead_spec (x : Std.U8) :
    ∃ more low high, step.utf8_lead x = ok (more, low, high) ∧
      more.val = (lead (u8 x)).1 ∧ u8 low = (lead (u8 x)).2.1 ∧
      u8 high = (lead (u8 x)).2.2 := by
  have h := u8_toNat x
  have bound : x.val < 256 := x.bv.isLt
  rcases lead_cases (u8 x) with ⟨r, l⟩ | ⟨r1, r2, l⟩ | ⟨r, l⟩ | ⟨r | r, l⟩ | ⟨r, l⟩ | ⟨r, l⟩ |
      ⟨r1, r2, l⟩ | ⟨r, l⟩ | ⟨r | r, l⟩ <;> rw [l] <;> rw [h] at * <;> unfold step.utf8_lead
  · rw [ite_eq_left (show x ≤ 127#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_left (show x ≤ 223#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_left (show x = 224#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_left (show x ≤ 236#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_left (show x ≤ 239#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≥ 238#u8 by scalar_tac), ite_eq_left (show x = 237#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_left (show x = 240#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_right (show ¬ x = 240#u8 by scalar_tac),
      ite_eq_left (show x ≥ 241#u8 by scalar_tac), ite_eq_left (show x ≤ 243#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_right (show ¬ x = 240#u8 by scalar_tac),
      ite_eq_left (show x ≥ 241#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 243#u8 by scalar_tac),
      ite_eq_left (show x = 244#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · -- 0x80 to 0xC1
    rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_right (show ¬ x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 224#u8 by scalar_tac), ite_eq_right (show ¬ x ≥ 225#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x = 237#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 240#u8 by scalar_tac), ite_eq_right (show ¬ x ≥ 241#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 244#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · -- 0xF5 to 0xFF
    rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_right (show ¬ x = 240#u8 by scalar_tac),
      ite_eq_left (show x ≥ 241#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 243#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 244#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩

#print axioms utf8_lead_spec

/-- The spec's byte at position `j` of the bytes from `k`. -/
theorem at_drop (l : List Std.U8) (k j : Nat) (h : k + j < l.length) :
    (List.drop k (List.map u8 l))[j]! = u8 l[k + j] := by
  have hj : j < (List.drop k (List.map u8 l)).length := by simp; omega
  rw [getElem!_pos (List.drop k (List.map u8 l)) j hj]
  simp [List.getElem_map, List.getElem_drop]

theorem u8_le (x y : Std.U8) : u8 x ≤ u8 y ↔ x.val ≤ y.val := by
  rw [toNat_le, u8_toNat, u8_toNat]

theorem u8_ne_of (x : Std.U8) (k : Std.U8) (h : x ≠ k) : (u8 x == u8 k) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  exact h (u8_injective e)

/-- RFC 4253 section 4.2, RFC 3629 section 4: from position `pos`, the
translated loop returns the scan of the remaining bytes. -/
theorem preamble_ok_loop_spec (text : Slice Std.U8) (n : Nat) :
    ∀ pos : Std.Usize, text.length - pos.val = n → pos.val ≤ text.length →
      step.preamble_ok_loop text (Slice.len text) pos =
        ok (scan ((text.val.drop pos.val).map u8)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro pos hn hle
  have hlen : (Slice.len text).val = text.length := Slice.len_val text
  have hmax := Slice.length_ineq text
  have hL : text.length = text.val.length := rfl
  rw [step.preamble_ok_loop]
  by_cases hp : pos.val < text.length
  case neg =>
    have stop : ¬ pos < Slice.len text := by scalar_tac
    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, scan]
    simp only [stop, ↓reduceIte]
  have go : pos < Slice.len text := by scalar_tac
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec text pos hp)
  have split : (text.val.drop pos.val).map u8 =
      u8 b :: (text.val.drop (pos.val + 1)).map u8 := by
    rw [List.drop_eq_getElem_cons hp, hbv]; rfl
  rw [split, scan_cons]
  simp only [go, ↓reduceIte, hb, bind_ok]
  -- the recursive call, at any position past `pos`
  have next : ∀ (k : Nat) (pos1 : Std.Usize), pos1.val = pos.val + 1 + k →
      pos1.val ≤ text.length →
      step.preamble_ok_loop text (Slice.len text) pos1 =
        ok (scan (List.drop (pos.val + 1 + k) (List.map u8 text.val))) := by
    intro k pos1 h1 h2
    rw [ih (text.length - pos1.val) (by omega) pos1 rfl h2, h1, List.map_drop]
  by_cases b10 : b = 10#u8
  · rw [ite_eq_left b10, b10]
    rfl
  have n10 : (u8 b == 10) = false := by
    have := u8_ne_of b 10#u8 b10
    rwa [show u8 10#u8 = 10 by decide] at this
  rw [ite_eq_right b10, n10]
  by_cases b13 : b = 13#u8
  · rw [ite_eq_left b13, b13]
    rfl
  have n13 : (u8 b == 13) = false := by
    have := u8_ne_of b 13#u8 b13
    rwa [show u8 13#u8 = 13 by decide] at this
  rw [ite_eq_right b13, n13]
  obtain ⟨more, low, high, hl, hm, hlo, hhi⟩ := utf8_lead_spec b
  rw [hl, bind_ok]
  simp
  simp only [leadOk, ← hm, ← hlo, ← hhi]
  have hRlen : (List.drop (pos.val + 1) (List.map u8 text.val)).length =
      text.length - (pos.val + 1) := by simp [hL]
  by_cases big : 3 < more.val
  · rw [ite_eq_left big]
    simp [show ¬ more.val ≤ 3 by omega]
  rw [ite_eq_right big]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len text) (y := pos)
    (by scalar_tac))
  rw [hi, bind_ok]
  by_cases short : i.val ≤ more.val
  · rw [ite_eq_left short]
    simp [hRlen]
    omega
  rw [ite_eq_right short]
  have fits : more.val ≤ text.length - (pos.val + 1) := by omega
  -- every path ends in the recursive call at `pos + 1 + more`
  have tail : ∀ i6 : Std.Usize, (1#usize + more) = ok i6 →
      (do let pos1 ← pos + i6; step.preamble_ok_loop text (Slice.len text) pos1) =
        ok (scan (List.drop (pos.val + 1 + more.val) (List.map u8 text.val))) := by
    intro i6 h6
    have h6v : i6.val = 1 + more.val := by
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := 1#usize) (y := more)
        (by scalar_tac))
      rw [h6] at hj
      rw [Result.ok_injective hj]
      simpa using hjv
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := i6) (by scalar_tac))
    rw [hp1, bind_ok, next more.val p1 (by omega) (by omega)]
  obtain ⟨i6, h6, -⟩ := ok_of_spec (Usize.add_spec (x := 1#usize) (y := more) (by scalar_tac))
  by_cases m0 : more.val = 0
  · rw [ite_eq_right (show ¬ 0 < more.val by omega), h6, bind_ok, tail i6 h6]
    simp [m0, fits]
  rw [ite_eq_left (show 0 < more.val by omega)]
  obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (Slice.index_usize_spec text j1 (by scalar_tac))
  rw [hj1, bind_ok, hc, bind_ok]
  have r0 : (List.drop (pos.val + 1) (List.map u8 text.val))[0]! = u8 c := by
    rw [at_drop text.val (pos.val + 1) 0 (by omega), hcv]
    simp [hj1v]
  rw [r0]
  by_cases lo : c.val < low.val
  · rw [ite_eq_left lo]
    simp [u8_le, m0, show ¬ low.val ≤ c.val by omega]
  rw [ite_eq_right lo]
  by_cases hi' : high.val < c.val
  · rw [ite_eq_left hi']
    simp [u8_le, m0, show ¬ c.val ≤ high.val by omega]
  rw [ite_eq_right hi']
  have inLow : u8 low ≤ u8 c := (u8_le _ _).2 (by omega)
  have inHigh : u8 c ≤ u8 high := (u8_le _ _).2 (by omega)
  by_cases m1 : more.val = 1
  · rw [ite_eq_right (show ¬ 1 < more.val by omega), ite_eq_right (show ¬ 2 < more.val by omega),
      h6, bind_ok, tail i6 h6]
    simp [m1, inLow, inHigh]
    omega
  rw [ite_eq_left (show 1 < more.val by omega)]
  obtain ⟨j2, hj2, hj2v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Slice.index_usize_spec text j2 (by scalar_tac))
  rw [hj2, bind_ok, hd, bind_ok, utf8_tail_spec d, bind_ok]
  have r1 : (List.drop (pos.val + 1) (List.map u8 text.val))[1]! = u8 d := by
    rw [at_drop text.val (pos.val + 1) 1 (by omega), hdv]
    simp [hj2v]
  rw [r1]
  by_cases t1 : Ssh.utf8Tail (u8 d) = true
  case neg =>
    rw [ite_eq_right t1]
    simp [show ¬ more.val ≤ 1 by omega, Bool.eq_false_iff.mpr t1]
  rw [ite_eq_left t1]
  by_cases m2 : more.val = 2
  · rw [ite_eq_right (show ¬ 2 < more.val by omega), h6, bind_ok, tail i6 h6]
    simp [m2, inLow, inHigh, t1]
    omega
  rw [ite_eq_left (show 2 < more.val by omega)]
  have m3 : more.val = 3 := by omega
  obtain ⟨j3, hj3, hj3v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 3#usize) (by scalar_tac))
  obtain ⟨e, he, hev⟩ := ok_of_spec (Slice.index_usize_spec text j3 (by scalar_tac))
  rw [hj3, bind_ok, he, bind_ok, utf8_tail_spec e, bind_ok]
  have r2 : (List.drop (pos.val + 1) (List.map u8 text.val))[2]! = u8 e := by
    rw [at_drop text.val (pos.val + 1) 2 (by omega), hev]
    simp [hj3v]
  rw [r2]
  by_cases t2 : Ssh.utf8Tail (u8 e) = true
  case neg =>
    rw [ite_eq_right t2]
    simp [show ¬ more.val ≤ 2 by omega, Bool.eq_false_iff.mpr t2]
  rw [ite_eq_left t2, h6, bind_ok, tail i6 h6]
  simp [show more.val = 3 by omega, inLow, inHigh, t1, t2]
  omega

theorem prefix_bytes : sliceBytes names.SSH_PREFIX.to_slice = SshSpec.«name» "SSH-" := by
  unfold names.SSH_PREFIX
  decide

/-- RFC 4253 section 4.2: `starts_ssh` tests whether the line starts with "SSH-". -/
theorem starts_ssh_spec (sl : Slice Std.U8) :
    names.starts_ssh sl = ok (decide ((sliceBytes sl).take 4 = SshSpec.«name» "SSH-")) := by
  unfold names.starts_ssh
  by_cases short : sl.length < 4
  · rw [ite_eq_left (show Slice.len sl < 4#usize by scalar_tac)]
    congr 1
    symm
    apply decide_eq_false
    intro h
    have h4 : (SshSpec.«name» "SSH-").length = 4 := by decide
    have := congrArg List.length h
    rw [h4, List.length_take] at this
    have hs : (sliceBytes sl).length < 4 := by simp [sliceBytes]; exact short
    omega
  · rw [ite_eq_right (show ¬ Slice.len sl < 4#usize by scalar_tac)]
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.get, show 4 ≤ sl.length by omega,
      index_full, slice_eq_spec, prefix_bytes]
    simp [sliceBytes, Slice.from_val, List.map_take]


/-- RFC 4253 section 4.2: `preamble_ok` holds exactly when the line does not
start with "SSH-", is RFC 3629 UTF-8, and has no LF and no CR. -/
theorem preamble_ok_spec (text : Slice Std.U8) :
    step.preamble_ok text = ok (decide ((sliceBytes text).take 4 ≠ SshSpec.«name» "SSH-") &&
      (Ssh.validUtf8 (sliceBytes text) && !(sliceBytes text).contains 10 &&
        !(sliceBytes text).contains 13)) := by
  unfold step.preamble_ok
  rw [starts_ssh_spec, bind_ok]
  by_cases h : (sliceBytes text).take 4 = SshSpec.«name» "SSH-"
  · simp [h]
  · have loop := preamble_ok_loop_spec text text.length 0#usize (by simp) (by simp)
    rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [loop]
    have z : (0#usize : Std.Usize).val = 0 := rfl
    rw [z, List.drop_zero, scan_eq, decide_eq_true h, Bool.true_and]
    rfl

/-- The spec's premises on a preamble line, as one Boolean. -/
theorem not_contains_iff (t : Ssh.Bytes) (x : UInt8) : (!t.contains x) = true ↔ x ∉ t := by
  constructor
  · intro h member
    rw [List.contains_iff_mem.mpr member] at h
    cases h
  · intro h
    cases hc : t.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) h

/-- The spec's premises on a preamble line, as one Boolean. -/
theorem preamble_premises (t : Ssh.Bytes) :
    (decide (t.take 4 ≠ SshSpec.«name» "SSH-") &&
      (Ssh.validUtf8 t && !t.contains 10 && !t.contains 13)) = true ↔
    (t.take 4 ≠ SshSpec.«name» "SSH-" ∧
      (String.fromUTF8? (ByteArray.mk t.toArray)).isSome = true ∧ (10 ∉ t ∧ 13 ∉ t)) := by
  rw [← Utf8.validUtf8_iff_fromUTF8]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_contains_iff]
  exact ⟨fun ⟨n, ⟨v, a⟩, b⟩ => ⟨n, v, a, b⟩, fun ⟨n, v, a, b⟩ => ⟨n, ⟨v, a⟩, b⟩⟩

/-- RFC 4253 section 4.2: a preamble line is queued before the identification
when the output has room and the line meets the spec's premises; otherwise
the command is refused and the spec has no step. -/
theorem preamble_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (text : B) :
    StepRefines bi wi ai m c (.Preamble text) (.preamble (m.bytes text)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  obtain ⟨sl, hsl, hbytes⟩ := laws.asRef text
  have hb : sliceBytes sl = m.bytes text := hbytes
  have okEq := preamble_ok_spec sl
  rw [hb] at okEq
  have premises := preamble_premises (m.bytes text)
  generalize (decide ((m.bytes text).take 4 ≠ SshSpec.«name» "SSH-") &&
      (Ssh.validUtf8 (m.bytes text) && !(m.bytes text).contains 10 &&
        !(m.bytes text).contains 13)) = good at okEq premises
  have no : (s.closed = true ∨ s.identification_sent = true ∨
      ¬ (ringList s.output).length < c.outputLimit ∨ good = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.preamble (m.bytes text)) t := by
    rintro h ⟨t, st⟩
    cases st with
    | preamble _ live before notSsh utf8 line room =>
      simp only [view] at live before
      simp only [SshSpec.outputRoom, view, List.length_map] at room
      have g : good = true := premises.2 ⟨notSsh, utf8, line⟩
      rcases h with h | h | h | h <;> simp_all
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_preamble, hc]) rfl (no (Or.inl hc))
  by_cases hi : s.identification_sent
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_preamble, hc, hi]) rfl
      (no (Or.inr (Or.inl hi)))
  have room_eq := output_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.output).length < c.outputLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_preamble, hc, hi, room_eq, room])
      rfl (no (Or.inr (Or.inr (Or.inl room))))
  cases hg : good
  · exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_preamble, hc, hi, room_eq, room, hsl, okEq, hg]) rfl
      (no (Or.inr (Or.inr (Or.inr hg))))
  have fits : (ringList s.output).length < s.output.slots.val.length := by
    have := wf.caps.output; rw [← ag.outputLimit] at this; omega
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.output (ringList s.output) wf.output
    (types.TransportOutput.Preamble text) fits
  refine taken (s' := { s with output := r' }) (obs := .None) r
    (by simp [step.Ssh.step, step.Ssh.on_preamble, hc, hi, room_eq, room, hsl, okEq, hg, hpush])
    { wf with output := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl hlen rfl rfl rfl rfl rfl rfl } rfl rfl ?_
  obtain ⟨notSsh, utf8, line⟩ := premises.1 hg
  have st := SshSpec.Transition.step _ (.preamble (m.bytes text)) _ valid
    (SshSpec.EngineStep.preamble (view m c s) (m.bytes text) (by simpa [view] using hc)
      (by simpa [view] using hi) notSsh utf8 line (by simpa [SshSpec.outputRoom, view] using room))
  have after : view m c { s with output := r' } =
      { view m c s with output := (view m c s).output ++ [.preamble (m.bytes text)] } := by
    simp [view, ringList_of_holds hheld, output]
  rw [after]
  simpa [observation, SshSpec.observe] using st

#print axioms preamble_ok_loop_spec
#print axioms preamble_ok_spec
#print axioms preamble_refines

end SshRefines
