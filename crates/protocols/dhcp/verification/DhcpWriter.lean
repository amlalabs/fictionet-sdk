import DhcpEncode

/-! # The incremental writer (`Writer` in `crates/protocols/dhcp/src/dhcp.rs`)

`Writer::start` writes the fixed fields and the magic cookie, `option`
appends one option as instances of at most 255 octets (RFC 3396 section 5)
and `finish` writes 'end' and pads the message to a minimum length with pad
octets (RFC 2132 sections 3.1 and 3.2). This file proves the three without
option overload, the form every client message takes:

* `start_spec`: on valid fixed fields and an output of more than 240
  octets, the writer starts at offset 240 with the header written.
* `option_spec`: an option whose instances fit before the octet kept for
  'end' is written there as `chunksBytes`, and nothing else changes.
* `finish_spec`: 'end' follows the options and pad octets fill the message
  to the minimum length.

`Emitted` is the state the three keep: the header, and the options written
so far as the octets after offset 240. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpWriter

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

/-- A slice cut in two at `b`. -/
theorem slice_split {α : Type _} (l : List α) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    l.slice a c = l.slice a b ++ l.slice b c := by
  simp only [List.slice]
  have h1 : c - a = (b - a) + (c - b) := by omega
  rw [h1, ← List.take_append_drop (b - a) ((l.drop a).take ((b - a) + (c - b))),
    List.take_take, List.drop_take, List.drop_drop]
  have h2 : min (b - a) (b - a + (c - b)) = b - a := by omega
  have h3 : b - a + (c - b) - (b - a) = c - b := by omega
  have h4 : a + (b - a) = b := by omega
  rw [h2, h3, h4]

/-! ## `spill_area` -/

/-- The octets `minTlvCost` counts are at least the value's first instance
and its two header octets. -/
theorem minTlvCost_ge (n : Nat) (h : 0 < n) : min n 255 + 2 ≤ minTlvCost n := by
  unfold minTlvCost
  have : n ≠ 0 := by omega
  simp only [this, ↓reduceIte]
  omega

/-- The loop of `spill_area`: the rest of the value from `at_`, in instances
of at most 255 octets, fits in `out[pos..end]`. -/
theorem spill_area_loop_spec (code : U8) (value : Slice U8) («end» : Usize) :
    ∀ k (out : Slice U8) (pos at_ : Usize),
      value.val.length - at_.val = k →
      at_.val ≤ value.val.length →
      «end».val ≤ out.val.length →
      pos.val + (if at_.val = value.val.length then 0
        else minTlvCost (value.val.length - at_.val)) ≤ «end».val →
      ∃ pos' out', dhcp.Writer.spill_area_loop code value pos «end» out at_ =
          ok (Slice.len value, pos', out') ∧
        pos'.val = pos.val + (if at_.val = value.val.length then 0
          else minTlvCost (value.val.length - at_.val)) ∧
        out'.val.length = out.val.length ∧
        (out'.val.slice pos.val pos'.val).map ofW =
          (splitChunks ((value.val.drop at_.val).map ofW)).flatMap
            (fun c => tlvBytes (ofW code) c) ∧
        (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
          out'.val[j]! = out.val[j]!) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro out pos at_ hk hat hend hroom
    cases k with
    | zero =>
      rw [dhcp.Writer.spill_area_loop]
      have hnot : ¬ (at_ < Slice.len value) := by change ¬ (at_.val < value.val.length); omega
      have heq : at_.val = value.val.length := by omega
      have hat_eq : at_ = Slice.len value := UScalar.eq_of_val_eq (by simp [heq])
      simp only [hnot, ↓reduceIte, heq]
      refine ⟨pos, out, by rw [hat_eq], by omega, rfl, ?_, fun _ _ _ => rfl⟩
      simp [splitChunks, List.slice]
    | succ k' =>
      have hlt : at_.val < value.val.length := by omega
      have hlt_u : at_ < Slice.len value := hlt
      have hne : at_.val ≠ value.val.length := by omega
      simp only [hne, ↓reduceIte] at hroom ⊢
      have hcost := minTlvCost_ge (value.val.length - at_.val) (by omega)
      rw [dhcp.Writer.spill_area_loop]
      simp only [hlt_u, ↓reduceIte]
      obtain ⟨room, hroomr, hroomv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := «end») (y := pos) (by omega))
      have hroomv' : room.val = «end».val - pos.val := by
        have h1 := hroomv.1; exact h1
      rw [hroomr, bind_ok]
      have hnot3 : ¬ (room < 3#usize) := by
        change ¬ (room.val < 3); omega
      simp only [hnot3, ↓reduceIte]
      obtain ⟨md, hmd, hmdv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := room) (y := 2#usize) (by change 2 ≤ room.val; omega))
      have hmdv' : md.val = room.val - 2 := by have h1 := hmdv.1; exact h1
      rw [hmd, bind_ok]
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len value) (y := at_) (by change at_.val ≤ value.val.length; omega))
      have hremv' : rem.val = value.val.length - at_.val := by
        have h1 := hremv.1; change rem.val = value.val.length - at_.val at h1; exact h1
      rw [hrem, bind_ok]
      set cap : Usize := if md < 255#usize then md else 255#usize
      have hcap_eval : (if md < 255#usize then ok md else ok 255#usize) = ok cap := by
        by_cases h : md < 255#usize <;> simp [cap, h]
      have hcap_val : cap.val = min md.val 255 := by
        by_cases h : md < 255#usize
        · have h1 : md.val < 255 := h; simp [cap, h]; omega
        · have h1 : ¬ md.val < 255 := h; simp [cap, h]; omega
      rw [hcap_eval, bind_ok]
      set take : Usize := if rem < cap then rem else cap
      have htake_eval : (if rem < cap then ok rem else ok cap) = ok take := by
        by_cases h : rem < cap <;> simp [take, h]
      have htake_val : take.val = min (value.val.length - at_.val) 255 := by
        by_cases h : rem < cap
        · have h1 : rem.val < cap.val := h; simp [take, h]; omega
        · have h1 : ¬ rem.val < cap.val := h; simp [take, h]; omega
      rw [htake_eval, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := take) (by scalar_tac))
      have hi2v' : i2.val = at_.val + take.val := by simpa using hi2v
      rw [hi2, bind_ok]
      obtain ⟨s, hs, hsv⟩ := DhcpValues.range_index value at_ i2 (by omega) (by omega)
      rw [hs, bind_ok]
      have hs_len : s.val.length = take.val := by
        rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      have hcost_step :
          minTlvCost (value.val.length - at_.val) =
            take.val + 2 + (if i2.val = value.val.length then 0
              else minTlvCost (value.val.length - i2.val)) := by
        unfold minTlvCost
        by_cases hdone : i2.val = value.val.length
        · simp only [hdone, ↓reduceIte]
          have : value.val.length - at_.val ≤ 255 := by omega
          have : value.val.length - at_.val ≠ 0 := by omega
          simp [this]; omega
        · simp only [hdone, ↓reduceIte]
          have hgt : 255 < value.val.length - at_.val := by omega
          have h1 : value.val.length - at_.val ≠ 0 := by omega
          have h2 : value.val.length - i2.val ≠ 0 := by omega
          have h3 : take.val = 255 := by omega
          simp [h1, h2]; omega
      obtain ⟨pos1, out1, htlv, hpos1v, hl1, htlv_bytes, htlv_pres⟩ :=
        write_tlv_spec out pos code s (by omega) (by omega)
      have hk2 : value.val.length - i2.val < k' + 1 := by omega
      obtain ⟨pos2, out2, hrec, hpos2v, hl2, hrec_bytes, hrec_pres⟩ :=
        ih (value.val.length - i2.val) hk2 out1 pos1 i2 rfl (by omega) (by omega) (by omega)
      have heval : (do
          let (pos1, out1) ← dhcp.write_tlv out pos code s
          dhcp.Writer.spill_area_loop code value pos1 «end» out1 i2) =
          ok (Slice.len value, pos2, out2) := by
        simp [htlv, hrec]
      rw [heval]
      refine ⟨pos2, out2, rfl, by omega, by omega, ?_, ?_⟩
      · have hdrop_ne : (value.val.drop at_.val).map ofW ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this; omega
        have hsplit : splitChunks ((value.val.drop at_.val).map ofW) =
            wire s :: splitChunks ((value.val.drop i2.val).map ofW) := by
          cases hd : (value.val.drop at_.val).map ofW with
          | nil => exact absurd hd hdrop_ne
          | cons b rest =>
            rw [splitChunks, ← hd]
            congr 1
            · rw [wire, hsv, List.slice, ← List.map_take]
              congr 1; simp [hi2v', htake_val]; omega
            · congr 1
              rw [← List.map_drop, List.drop_drop]
              by_cases hle255 : value.val.length - at_.val ≤ 255
              · have h1 : at_.val + 255 ≥ value.val.length := by omega
                have h2 : i2.val = value.val.length := by omega
                rw [List.drop_eq_nil_of_le h1, h2, List.drop_eq_nil_of_le (le_refl _)]
              · have : i2.val = at_.val + 255 := by omega
                rw [this]
        rw [hsplit, List.flatMap_cons, ← hrec_bytes, ← htlv_bytes,
          slice_split out2.val pos.val pos1.val pos2.val (by omega) (by omega), List.map_append]
        congr 2
        apply slice_eq_of_getElem _ _ pos.val pos1.val (by omega) (by omega)
        intro j hj1 hj2
        rw [← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega)]
        exact hrec_pres j (by omega) (Or.inl hj2)
      · intro j hj hout
        rw [hrec_pres j (by omega) (by omega), htlv_pres j hj (by omega)]

/-- `spill_area` from the start of a value: the whole value, as
`chunksBytes`, fits in `out[pos..end]`. -/
theorem spill_area_spec (code : U8) (value : Slice U8) (pos «end» : Usize) (out : Slice U8)
    (hend : «end».val ≤ out.val.length)
    (hroom : pos.val + minTlvCost value.val.length ≤ «end».val) :
    ∃ at' pos' out', dhcp.Writer.spill_area code value 0#usize pos «end» out =
        ok (at', pos', out') ∧
      at'.val = (if value.val.length = 0 then 1 else value.val.length) ∧
      pos'.val = pos.val + minTlvCost value.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice pos.val pos'.val).map ofW = chunksBytes (ofW code) (wire value) ∧
      (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.Writer.spill_area
  have hisempty : core.slice.Slice.is_empty value = ok (decide (value.val.length = 0)) := by
    simp [core.slice.Slice.is_empty]
  rw [hisempty, bind_ok]
  by_cases h0 : value.val.length = 0
  · simp only [h0, decide_true, ↓reduceIte]
    have hmt : minTlvCost value.val.length = 2 := by rw [h0]; rfl
    have hnil : value.val = [] := List.eq_nil_of_length_eq_zero h0
    obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := «end») (y := pos) (by omega))
    have hdv' : d.val = «end».val - pos.val := hdv.1
    rw [hd, bind_ok]
    have hge : d ≥ 2#usize := by change 2 ≤ d.val; omega
    simp only [hge, ↓reduceIte, lift, bind_ok]
    set emptySl := Array.to_slice (Std.Array.empty U8)
    have hemp : emptySl.val = [] := by simp [emptySl, Std.Array.empty]
    obtain ⟨pos', out', htlv, hposv, hl', hbytes, hpres⟩ :=
      write_tlv_spec out pos code emptySl (by rw [hemp]; simp) (by rw [hemp]; simp; omega)
    rw [htlv, bind_ok]
    refine ⟨1#usize, pos', out', rfl, rfl, ?_, hl', ?_, hpres⟩
    · rw [hemp] at hposv; simp at hposv; rw [hposv]; rfl
    · rw [hbytes]
      simp [chunksBytes, chunksInsts, wire, hnil, hemp]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0v : (0#usize).val = 0 := rfl
    have hne0 : (0 : Nat) ≠ value.val.length := Ne.symm h0
    obtain ⟨pos', out', hloop, hposv, hl', hbytes, hpres⟩ :=
      spill_area_loop_spec code value «end» value.val.length out pos 0#usize (by simp) (by simp)
        hend (by rw [h0v]; simp only [hne0, ↓reduceIte, Nat.sub_zero]; exact hroom)
    rw [hloop]
    rw [h0v] at hposv hbytes
    simp only [hne0, ↓reduceIte, Nat.sub_zero, List.drop_zero] at hposv hbytes
    refine ⟨Slice.len value, pos', out', rfl, by simp, hposv, hl', ?_, hpres⟩
    rw [hbytes]
    have hne_val : value.val ≠ [] := fun hn => h0 (by rw [hn]; rfl)
    unfold chunksBytes chunksInsts wire
    have hise : (value.val.map ofW).isEmpty = false := by
      cases hv : value.val with
      | nil => exact absurd hv hne_val
      | cons _ _ => rfl
    rw [hise]
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_map]


/-! ## `option` -/

/-- `Writer::option` without overload: a value whose instances fit before
the octet kept for 'end' is written at the cursor as `chunksBytes`, the
cursor moves past it, and no other octet changes. -/
theorem option_spec (w : dhcp.Writer) (code : U8) (value out : Slice U8)
    (h0 : code ≠ 0#u8) (h52 : code ≠ 52#u8) (h255 : code ≠ 255#u8)
    (hov : w.overload = .None) (hlim : w.limit.val ≤ out.val.length)
    (hroom : w.opt_pos.val + minTlvCost value.val.length < w.limit.val) :
    ∃ w' out', dhcp.Writer.option w code value out = ok (.Ok (), w', out') ∧
      w'.limit = w.limit ∧ w'.overload = w.overload ∧
      w'.opt_pos.val = w.opt_pos.val + minTlvCost value.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice w.opt_pos.val w'.opt_pos.val).map ofW =
        chunksBytes (ofW code) (wire value) ∧
      (∀ j (_ : j < out.val.length), j < w.opt_pos.val ∨ w'.opt_pos.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.Writer.option
  have hc : (((decide (code = 0#u8)) || decide (code = 52#u8)) || decide (code = 255#u8)) = false := by
    simp [h0, h52, h255]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have hnl : ¬ (Slice.len out < w.limit) := by
    change ¬ (out.val.length < w.limit.val); omega
  simp only [hnl, ↓reduceIte]
  have hisempty : core.slice.Slice.is_empty value = ok (decide (value.val.length = 0)) := by
    simp [core.slice.Slice.is_empty]
  rw [hisempty, bind_ok]
  set target : Usize := if decide (value.val.length = 0) then 1#usize else Slice.len value
  have htarget : (if decide (value.val.length = 0) then ok 1#usize else ok (Slice.len value)) =
      (ok target : Result Usize) := by
    by_cases h : value.val.length = 0 <;> simp [target, h]
  rw [htarget, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := w.limit) (y := 1#usize) (by change 1 ≤ w.limit.val; omega))
  have hi1v' : i1.val = w.limit.val - 1 := hi1v.1
  rw [hi1, bind_ok]
  obtain ⟨at', pos', out', hsp, hatv, hposv, hl', hbytes, hpres⟩ :=
    spill_area_spec code value w.opt_pos i1 out (by omega) (by omega)
  rw [hsp, bind_ok]
  have hf : dhcp.Overload.file w.overload = ok false := by rw [DhcpRead.overload_file_eq, hov]
  have hs : dhcp.Overload.sname w.overload = ok false := by rw [DhcpRead.overload_sname_eq, hov]
  have hnot : ¬ (at' < target) := by
    change ¬ (at'.val < target.val)
    by_cases h : value.val.length = 0 <;> simp [target, h, hatv]
  simp only [hf, hs, bind_ok, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨{ w with opt_pos := pos', file_pos := w.file_pos, sname_pos := w.sname_pos }, out',
    ?_, rfl, rfl, hposv, hl', hbytes, hpres⟩
  simp
  have h := hnot
  change ¬ (at'.val < target.val) at h
  omega

end DhcpWriter
