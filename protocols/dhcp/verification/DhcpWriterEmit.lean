import DhcpWriter

/-! # A message written with `Writer`, start to finish

`Emitted fixed sname file w out E`: the writer `w` has written the header
of `fixed` (with 'sname' and 'file' as text) into `out`, and the options
after offset 240 are the octets `E`, which end at its cursor.

* `start_spec`: `Writer::start` leaves `Emitted` with no options.
* `emitted_option`: `Writer::option` adds the value's `chunksBytes` to the
  options.
* `finish_spec`: `Writer::finish` writes 'end' after the options, pads to
  the minimum length, and returns the message length. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpWriter

/-- The writer `w` has written the header and the options `E` into `out`. -/
structure Emitted (fixed : dhcp.Fixed) (sname file : Slice U8) (w : dhcp.Writer)
    (out : Slice U8) (E : Dhcp.Bytes) : Prop where
  overload : w.overload = .None
  limit_le : w.limit.val ≤ out.val.length
  pos : w.opt_pos.val = 240 + E.length
  header : HeaderWritten fixed sname file out.val
  area : (out.val.slice 240 w.opt_pos.val).map ofW = E

/-- `Writer::start` without overload, on valid fixed fields and an output
of more than 240 octets. -/
theorem start_spec (fixed : dhcp.Fixed) (sname file out : Slice U8)
    (hf : FixedInputsOk fixed sname file out) (hov : fixed.overload = .None)
    (hlen : 240 < out.val.length) :
    ∃ w out', dhcp.Writer.start fixed sname file out = ok (.Ok w, out') ∧
      w.limit.val = min out.val.length 65507 ∧ out'.val.length = out.val.length ∧
      Emitted fixed sname file w out' [] := by
  unfold dhcp.Writer.start
  obtain ⟨r0, out1, hwf, hl1, hpost⟩ := write_fixed_spec fixed sname file out
  cases r0 with
  | Err e => exact absurd hf hpost
  | Ok u =>
    cases u
    obtain ⟨-, hhdr, -⟩ := hpost
    have hmax : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
    have hmin : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
    set lim : Usize := if Slice.len out1 > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE
      else Slice.len out1 with hlim_def
    have hlim_eval : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE
        else ok (Slice.len out1)) = (ok lim : Result Usize) := by
      by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE <;> simp [lim, h]
    have hlim_val : lim.val = min out.val.length 65507 := by
      by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE
      · have h1 : 65507 < out1.val.length := by
          have := (UScalar.lt_equiv _ _).1 h; simp [hmax] at this; omega
        simp [lim, h, hmax]; omega
      · have h1 : ¬ 65507 < out1.val.length := by
          intro hh; exact h ((UScalar.lt_equiv _ _).2 (by simp [hmax]; omega))
        simp [lim, h]; omega
    have hnle : ¬ (lim ≤ dhcp.MIN_MESSAGE) := by
      change ¬ (lim.val ≤ dhcp.MIN_MESSAGE.val); rw [hmin, hlim_val]; omega
    have hf' : dhcp.Overload.file fixed.overload = ok false := by rw [DhcpRead.overload_file_eq, hov]
    have hs' : dhcp.Overload.sname fixed.overload = ok false := by rw [DhcpRead.overload_sname_eq, hov]
    let w0 : dhcp.Writer :=
      { limit := lim
        opt_pos := dhcp.MIN_MESSAGE
        file_pos := dhcp.FILE_AT
        sname_pos := dhcp.SNAME_AT
        overload := fixed.overload }
    refine ⟨w0, out1, ?_, hlim_val, hl1,
      ⟨hov, ?_, ?_, hhdr, ?_⟩⟩
    · rw [hwf, bind_ok₂, Library.result_branch_ok, bind_ok]
      by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE
      · have hl : lim = dhcp.MAX_MESSAGE := by simp [lim, h]
        simp [h, hf', hs', w0, hl]
        rw [hmin, hmax]; omega
      · have hl : lim = Slice.len out1 := by simp [lim, h]
        simp [h, hf', hs', w0, hl]
        rw [hmin]; omega
    · show lim.val ≤ out1.val.length
      rw [hlim_val, hl1]; omega
    · show dhcp.MIN_MESSAGE.val = 240 + ([] : Dhcp.Bytes).length
      rw [hmin]; rfl
    · show (out1.val.slice 240 dhcp.MIN_MESSAGE.val).map ofW = []
      rw [hmin]; simp [List.slice]

/-- `Writer::option` keeps `Emitted`, adding the value's instances. -/
theorem emitted_option (fixed : dhcp.Fixed) (sname file : Slice U8) (w : dhcp.Writer)
    (out : Slice U8) (E : Dhcp.Bytes) (he : Emitted fixed sname file w out E)
    (code : U8) (value : Slice U8)
    (h0 : code ≠ 0#u8) (h52 : code ≠ 52#u8) (h255 : code ≠ 255#u8)
    (hroom : w.opt_pos.val + minTlvCost value.val.length < w.limit.val) :
    ∃ w' out', dhcp.Writer.option w code value out = ok (.Ok (), w', out') ∧
      w'.limit = w.limit ∧ out'.val.length = out.val.length ∧
      Emitted fixed sname file w' out' (E ++ chunksBytes (ofW code) (wire value)) := by
  obtain ⟨w', out', hopt, hlim', hov', hpos', hl', hbytes, hpres⟩ :=
    option_spec w code value out h0 h52 h255 he.overload he.limit_le hroom
  refine ⟨w', out', hopt, hlim', hl', ⟨by rw [hov']; exact he.overload,
    by rw [hlim', hl']; exact he.limit_le, ?_, ?_, ?_⟩⟩
  · rw [hpos', he.pos, List.length_append, chunksBytes_length, wire_length]; omega
  · apply headerWritten_of_preserved fixed sname file out.val out'.val he.header hl'
    intro j hj hreg
    have hj240 : j < 240 := by
      rcases hreg with h | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩ <;> omega
    rw [← getElem!_pos out'.val j (by omega), ← getElem!_pos out.val j hj]
    exact hpres j hj (Or.inl (by rw [he.pos]; omega))
  · have hopt240 : 240 ≤ w.opt_pos.val := by rw [he.pos]; omega
    have hlo := he.limit_le
    have hpre : out'.val.slice 240 w.opt_pos.val = out.val.slice 240 w.opt_pos.val := by
      apply slice_eq_of_getElem _ _ 240 w.opt_pos.val (by omega) (by omega)
      intro j hj1 hj2
      rw [← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega)]
      exact hpres j (by omega) (Or.inl hj2)
    rw [slice_split out'.val 240 w.opt_pos.val w'.opt_pos.val hopt240 (by omega),
      List.map_append, hbytes, hpre, he.area]

/-- Setting one octet at or past offset 240 keeps the header. -/
theorem header_set (fixed : dhcp.Fixed) (sname file : Slice U8) (l : List U8) (p : Nat) (v : U8)
    (hh : HeaderWritten fixed sname file l) (hp : 240 ≤ p) :
    HeaderWritten fixed sname file (l.set p v) := by
  apply headerWritten_of_preserved fixed sname file l (l.set p v) hh (by simp)
  intro j hj hreg
  have hj240 : j < 240 := by
    rcases hreg with h | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩ <;> omega
  exact List.getElem_set_ne (by omega) _

/-- Replacing the octets from `a` on, `a` at or past 240, keeps the header. -/
theorem header_append (fixed : dhcp.Fixed) (sname file : Slice U8) (l mid : List U8) (a : Nat)
    (hh : HeaderWritten fixed sname file l) (ha : 240 ≤ a) (hfit : a + mid.length ≤ l.length) :
    HeaderWritten fixed sname file (l.take a ++ mid ++ l.drop (a + mid.length)) := by
  apply headerWritten_of_preserved fixed sname file l _ hh (by simp; omega)
  intro j hj hreg
  have hj240 : j < 240 := by
    rcases hreg with h | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩ <;> omega
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_take]

/-- `Writer::finish` without overload: 'end' after the options, pad octets
up to `min_len`, and the length of the message. -/
theorem finish_spec (fixed : dhcp.Fixed) (sname file : Slice U8) (w : dhcp.Writer)
    (out : Slice U8) (E : Dhcp.Bytes) (he : Emitted fixed sname file w out E)
    (min_len : Usize) (hroom : w.opt_pos.val < w.limit.val) (hmin : min_len.val ≤ w.limit.val) :
    ∃ n out', dhcp.Writer.finish w min_len out = ok (.Ok n, out') ∧
      n.val = max (w.opt_pos.val + 1) min_len.val ∧ n.val ≤ w.limit.val ∧
      out'.val.length = out.val.length ∧
      HeaderWritten fixed sname file out'.val ∧
      (out'.val.slice 240 n.val).map ofW =
        E ++ (255 :: List.replicate (n.val - w.opt_pos.val - 1) 0) := by
  have hlo := he.limit_le
  have hp240 : 240 ≤ w.opt_pos.val := by rw [he.pos]; omega
  unfold dhcp.Writer.finish
  have hnl : ¬ (Slice.len out < w.limit) := by change ¬ (out.val.length < w.limit.val); omega
  have hnge : ¬ (w.opt_pos ≥ w.limit) := by change ¬ (w.limit.val ≤ w.opt_pos.val); omega
  simp only [hnl, hnge, ↓reduceIte]
  obtain ⟨x, back, hmut, -, hback⟩ := slice_index_mut_ok out w.opt_pos (by omega)
  rw [hmut, bind_ok₂]
  obtain ⟨total, htot, htotv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := w.opt_pos) (y := 1#usize) (by scalar_tac))
  have htotv' : total.val = w.opt_pos.val + 1 := by simpa using htotv
  rw [htot, bind_ok]
  have hf : dhcp.Overload.file w.overload = ok false := by rw [DhcpRead.overload_file_eq, he.overload]
  have hs : dhcp.Overload.sname w.overload = ok false := by rw [DhcpRead.overload_sname_eq, he.overload]
  have hout1 : (back 255#u8).val = out.val.set w.opt_pos.val 255#u8 := hback 255#u8
  have hl1 : (back 255#u8).val.length = out.val.length := by rw [hout1, List.length_set]
  have hh1 : HeaderWritten fixed sname file (back 255#u8).val := by
    rw [hout1]; exact header_set fixed sname file _ _ _ he.header hp240
  have hpre1 : (back 255#u8).val.slice 240 w.opt_pos.val = out.val.slice 240 w.opt_pos.val := by
    rw [hout1]; exact set_preserves_slice_left _ _ _ _ _ (le_refl _)
  have hat1 : (back 255#u8).val.slice w.opt_pos.val total.val = [255#u8] := by
    rw [hout1]
    apply List.ext_getElem
    · simp [List.slice]; omega
    · intro j h1 h2
      have hj : j = 0 := by simp [List.slice] at h1; omega
      subst hj
      simp only [List.slice, List.getElem_take, List.getElem_drop, Nat.add_zero]
      simp
  have hfirst : ((back 255#u8).val.slice 240 total.val).map ofW = E ++ [255] := by
    rw [slice_split _ 240 w.opt_pos.val total.val hp240 (by omega), hpre1, hat1,
      List.map_append, he.area]
    rfl
  by_cases hgt : min_len > total
  · have hgt' : w.opt_pos.val + 1 < min_len.val := by
      have : total.val < min_len.val := hgt; omega
    have hngt : ¬ (min_len > w.limit) := by change ¬ (w.limit.val < min_len.val); omega
    simp only [hgt, hngt, ↓reduceIte]
    obtain ⟨s, back1, hmut1, hsv, hback1⟩ :=
      DhcpValues.range_index_mut (back 255#u8) total min_len (by omega) (by omega)
    rw [hmut1, bind_ok₂]
    obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
    rw [hs1, bind_ok]
    have hslen : s.val.length = min_len.val - total.val := by
      rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]
    set L1 := (back 255#u8).val with hL1
    set rep := List.replicate (min_len.val - total.val) 0#u8 with hrep
    have hreplen : rep.length = min_len.val - total.val := by simp [rep]
    have hout2 : (back1 s1).val = L1.take total.val ++ rep ++ L1.drop (total.val + rep.length) := by
      rw [hback1 s1, hs1v, hslen]
      exact setSlice_eq_append _ _ _ (by rw [hreplen]; omega)
    have hmid : (L1.take total.val ++ rep ++ L1.drop (total.val + rep.length)).slice total.val
        min_len.val = rep := by
      have h := slice_append_mid (L1.take total.val) rep (L1.drop (total.val + rep.length))
      have hpl : (L1.take total.val).length = total.val := by simp; omega
      rw [hpl] at h
      have hsum : total.val + rep.length = min_len.val := by omega
      rw [← hsum]
      exact h
    refine ⟨min_len, back1 s1, by simp [hf, hs], by omega, hmin, ?_, ?_, ?_⟩
    · rw [hout2]; simp [hreplen]; omega
    · rw [hout2]
      exact header_append fixed sname file _ _ _ hh1 (by omega) (by rw [hreplen]; omega)
    · rw [slice_split _ 240 total.val min_len.val (by omega) (by omega), hout2,
        slice_append_left L1 rep total.val 240 total.val (by rw [hreplen]; omega) (le_refl _),
        hmid, List.map_append, hfirst, hrep, List.map_replicate]
      have hk : min_len.val - w.opt_pos.val - 1 = min_len.val - total.val := by omega
      rw [hk]
      simp [show ofW 0#u8 = 0 from rfl]
  · have hle : min_len.val ≤ w.opt_pos.val + 1 := by
      have : ¬ total.val < min_len.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    refine ⟨total, back 255#u8, by simp [hf, hs], by omega, by omega, hl1, hh1, ?_⟩
    rw [hfirst, htotv']
    simp

end DhcpWriter
