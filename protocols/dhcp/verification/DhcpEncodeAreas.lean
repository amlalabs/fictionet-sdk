import DhcpEncodeValidate

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## Soundness bridge to `Dhcp.decode` and `Dhcp.Conforms` -/

/-- The `Dhcp.Message` described by `(fixed, sname, file, options, values)`. -/
def targetMessage (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) : Dhcp.Message where
  op := if fixed.header.op = 1#u8 then .bootRequest else .bootReply
  htype := ofW fixed.header.htype
  hlen := ofW fixed.header.hlen
  hops := ofW fixed.header.hops
  xid := UInt32.ofNat fixed.header.xid.val
  secs := UInt16.ofNat fixed.header.secs.val
  broadcast := decide (32768 ≤ fixed.header.flags.val)
  reservedFlags := UInt16.ofNat (fixed.header.flags.val % 32768)
  ciaddr := UInt32.ofNat fixed.header.ciaddr.val
  yiaddr := UInt32.ofNat fixed.header.yiaddr.val
  siaddr := UInt32.ofNat fixed.header.siaddr.val
  giaddr := UInt32.ofNat fixed.header.giaddr.val
  chaddr := fixed.chaddr.val.map ofW
  sname := if Dhcp.usesSname (ovOf fixed.overload) then .options else .text (wire sname)
  file := if Dhcp.usesFile (ovOf fixed.overload) then .options else .text (wire file)
  opts := fun c =>
    (options.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values)

private theorem textField_zero_padded (a : Dhcp.Area) (txt : Dhcp.Bytes) (padN : Nat)
    (hnonul : 0 ∉ txt) (hpad : 0 < padN) :
    Dhcp.textField a (txt ++ List.replicate padN 0) = (.text txt, []) := by
  unfold Dhcp.textField
  have htake : (txt ++ List.replicate padN 0).takeWhile (· != 0) = txt := by
    induction txt with
    | nil =>
      cases padN with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    | cons x xs ih =>
      have hx : x ≠ 0 := fun h => hnonul (by simp [h])
      have hxb : (x != 0) = true := bne_iff_ne.mpr hx
      simp only [List.cons_append, List.takeWhile_cons, hxb, ↓reduceIte]
      congr 1
      exact ih (fun h => hnonul (by simp [h]))
  have hany : (txt ++ List.replicate padN 0).any (· == 0) = true := by
    rw [List.any_eq_true]
    refine ⟨0, List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
  simp [hany, htake]

private theorem scan_end_zero_pad (insts : List (UInt8 × Dhcp.Bytes)) (padN : Nat)
    (hok : ∀ p ∈ insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) :
    Dhcp.scan (insts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate padN 0)) =
      ⟨insts, .ended (List.replicate padN 0)⟩ := by
  rw [scan_insts_flatMap_append insts (255 :: List.replicate padN 0) hok, scan_end]
  simp

private theorem optionDeviations_nil_of_valid (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hval : OptionsValid fixed options values)
    (insts : List (UInt8 × Dhcp.Bytes))
    (hcollect : ∀ c : UInt8, Dhcp.collect insts c =
      (options.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values)) :
    Dhcp.optionDeviations insts = [] := by
  unfold Dhcp.optionDeviations
  rw [List.filterMap_eq_nil_iff]
  intro c _
  rw [hcollect c]
  cases hfind : options.val.find? (fun e => ofW e.code == c) with
  | none => rfl
  | some e =>
    rw [List.find?_eq_some_iff_getElem] at hfind
    obtain ⟨hce, j, hj, rfl, -⟩ := hfind
    have hceq : ofW options.val[j].code = c := by simpa using hce
    cases hko : Dhcp.kindOf c with
    | none => rfl
    | some k =>
      have hk := hval.kind_ok j hj k (by rw [hceq]; exact hko)
      simp [hk]

private theorem crossDeviations_nil_of_valid (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hval : OptionsValid fixed options values)
    (insts : List (UInt8 × Dhcp.Bytes))
    (hcollect : ∀ c : UInt8, Dhcp.collect insts c =
      (options.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values)) :
    Dhcp.crossDeviations insts = [] := by
  unfold Dhcp.crossDeviations
  dsimp only
  rw [hcollect 28, hcollect 1]
  cases hf28 : options.val.find? (fun e => ofW e.code == 28) with
  | none => rfl
  | some e28 =>
    rw [List.find?_eq_some_iff_getElem] at hf28
    obtain ⟨hce28, j28, hj28, rfl, -⟩ := hf28
    have hc28 : options.val[j28].code = 28#u8 := (ofW_eq _ _).mp (by simpa using hce28)
    have hdec28 := hval.kind_ok j28 hj28 .addr (by rw [hc28]; rfl)
    have h4_28 : (entryBytes options.val[j28] values).length = 4 := by
      cases h : Dhcp.Kind.addr.decode (entryBytes options.val[j28] values) with
      | none => rw [h] at hdec28; cases hdec28
      | some _ =>
        unfold Dhcp.Kind.decode at h
        by_cases hl : Dhcp.Kind.addr.lengthOk (entryBytes options.val[j28] values).length
        · simpa [Dhcp.Kind.lengthOk] using hl
        · simp [hl] at h
    have haddr28 : Dhcp.Kind.addr.decode (entryBytes options.val[j28] values) =
        some (.addr (Dhcp.word32 (entryBytes options.val[j28] values) 0)) := by
      simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h4_28]
    simp only [Option.map_some, haddr28]
    have hfind_eq : options.val.find? (fun e => e.code == 1#u8) =
        options.val.find? (fun e => ofW e.code == 1) := by
      apply List.find?_congr
      intro e _; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, DhcpArea.u8_eq_iff, UInt8.ext_iff]; rfl
    have hlb := hval.bcast_ok j28 hj28 hc28
    rw [hfind_eq] at hlb
    cases hf1 : options.val.find? (fun e => ofW e.code == 1) with
    | none => rw [hf1] at hlb; simp only [Option.map_none] at hlb; simp [hlb]
    | some e1 =>
      rw [hf1] at hlb
      simp only [Option.map_some] at hlb
      rw [List.find?_eq_some_iff_getElem] at hf1
      obtain ⟨hce1, j1, hj1, rfl, -⟩ := hf1
      have hc1 : options.val[j1].code = 1#u8 := (ofW_eq _ _).mp (by simpa using hce1)
      have hdec1 := hval.kind_ok j1 hj1 .subnetMask (by rw [hc1]; rfl)
      cases hd : Dhcp.Kind.subnetMask.decode (entryBytes options.val[j1] values) with
      | none => rw [hd] at hdec1; cases hdec1
      | some v =>
        have hv_eq : v = .addr (Dhcp.word32 (entryBytes options.val[j1] values) 0) := by
          unfold Dhcp.Kind.decode at hd
          by_cases hl : Dhcp.Kind.subnetMask.lengthOk (entryBytes options.val[j1] values).length
          · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
            by_cases hm : (Dhcp.word32 (entryBytes options.val[j1] values) 0 != 0 &&
                (~~~Dhcp.word32 (entryBytes options.val[j1] values) 0 &&&
                  (~~~Dhcp.word32 (entryBytes options.val[j1] values) 0 + 1)) == 0) = true
            · simp only [hm, ↓reduceIte, Option.some.injEq] at hd; exact hd.symm
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hd; cases hd
          · simp only [hl, Bool.not_false, ↓reduceIte] at hd; cases hd
        simp [hd, hv_eq, hlb]

/-- Core soundness bridge: if `b` has the fixed header, valid options, and option areas
scanning to `optInsts`, `fileInsts`, `snameInsts` with `End` + zero-padding and joined values
matching `targetMessage`, then `Dhcp.decode b = .ok rd` with `rd.msg = targetMessage ...`,
`rd.instances = optInsts ++ fileInsts ++ snameInsts`, `rd.deviations = []`, `Dhcp.Conforms b ...`,
and `Dhcp.PadsAfterEnd b`. -/
theorem conforms_of_encoded_areas
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (out : Slice U8) (len : Nat)
    (hlen_le : len ≤ out.val.length)
    (hlen_min : 240 ≤ len)
    (hlen_max : len ≤ 65507)
    (hf : FixedInputsOk fixed sname file out)
    (hhdr : HeaderWritten fixed sname file out.val)
    (hval : OptionsValid fixed options values)
    (optInsts fileInsts snameInsts : List (UInt8 × Dhcp.Bytes))
    (optPad : Nat)
    (hopt_area : (out.val.slice 240 len).map ofW =
      optInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate optPad 0))
    (hopt_ok : ∀ p ∈ optInsts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255)
    (hfile_area : Dhcp.usesFile (ovOf fixed.overload) = true →
      ∃ fPad, (out.val.slice 108 236).map ofW =
        fileInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) ∧
      (∀ p ∈ fileInsts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255))
    (hfile_none : Dhcp.usesFile (ovOf fixed.overload) = false → fileInsts = [])
    (hsname_area : Dhcp.usesSname (ovOf fixed.overload) = true →
      ∃ sPad, (out.val.slice 44 108).map ofW =
        snameInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) ∧
      (∀ p ∈ snameInsts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255))
    (hsname_none : Dhcp.usesSname (ovOf fixed.overload) = false → snameInsts = [])
    (h52_opt : Dhcp.collect optInsts 52 =
      match ovOf fixed.overload with
      | none => none
      | some .file => some [1] | some .sname => some [2] | some .both => some [3])
    (hcollect : ∀ c : UInt8,
      Dhcp.collect (optInsts ++ fileInsts ++ snameInsts) c =
        (targetMessage fixed sname file options values).opts c) :
    let b := (out.val.take len).map ofW
    ∃ rd, Dhcp.decode b = .ok rd ∧
      rd.msg = targetMessage fixed sname file options values ∧
      rd.instances = optInsts ++ fileInsts ++ snameInsts ∧
      rd.deviations = [] ∧
      Dhcp.Conforms b (targetMessage fixed sname file options values) ∧
      Dhcp.PadsAfterEnd b := by
  intro b
  have hblen : b.length = len := by simp [b, List.length_take, Nat.min_eq_left hlen_le]
  have hbyteAt : ∀ i (hi : i < 240), Dhcp.byteAt b i = ofW (out.val[i]'(by omega)) := by
    intro i hi
    simp only [Dhcp.byteAt, b, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_take, (by omega : i < len), ↓reduceIte,
      List.getElem?_eq_getElem (by omega : i < out.val.length), Option.map_some, Option.getD_some]
  have hslice_eq : ∀ p q, p + q ≤ 240 → Dhcp.slice b p q = (out.val.slice p (p + q)).map ofW := by
    intro p q hpq
    simp only [Dhcp.slice, b, List.slice]
    rw [← List.map_drop, ← List.map_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have : p + q - p = q := by omega
    rw [this]
  have hdrop240 : b.drop (Dhcp.optionsOffset + 4) =
      optInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate optPad 0) := by
    have : b.drop 240 = (out.val.slice 240 len).map ofW := by
      simp only [b, List.slice, ← List.map_drop, List.drop_take]
    simpa [Dhcp.optionsOffset, hopt_area] using this
  have hopt_scan : Dhcp.scan (b.drop (Dhcp.optionsOffset + 4)) =
      ⟨optInsts, .ended (List.replicate optPad 0)⟩ := by
    rw [hdrop240]
    exact scan_end_zero_pad optInsts optPad hopt_ok
  have hpads : Dhcp.PadsAfterEnd b := by
    intro rest hr
    unfold Dhcp.optScan at hr
    rw [hopt_scan] at hr
    cases hr
    simp
  have hov_eq : Dhcp.overloadOf optInsts = .ok (ovOf fixed.overload) := by
    unfold Dhcp.overloadOf
    rw [h52_opt]
    cases fixed.overload <;> rfl
  have hfs_true : Dhcp.usesFile (ovOf fixed.overload) = true →
      Dhcp.scanOverloaded .file .fileOverrun (Dhcp.slice b Dhcp.fileOffset 128) = .ok ⟨fileInsts, []⟩ := by
    intro hfu
    obtain ⟨fPad, hfbytes, hfok⟩ := hfile_area hfu
    have hsf : Dhcp.slice b Dhcp.fileOffset 128 =
        fileInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) := by
      simpa [Dhcp.fileOffset, hfbytes] using hslice_eq 108 128 (by omega)
    simp only [Dhcp.scanOverloaded, hsf]
    rw [scan_end_zero_pad fileInsts fPad (fun p hp => ⟨(hfok p hp).1, (hfok p hp).2.1, (hfok p hp).2.2.2⟩)]
    simp
  have hss_true : Dhcp.usesSname (ovOf fixed.overload) = true →
      Dhcp.scanOverloaded .sname .snameOverrun (Dhcp.slice b Dhcp.snameOffset 64) = .ok ⟨snameInsts, []⟩ := by
    intro hsu
    obtain ⟨sPad, hsbytes, hsok⟩ := hsname_area hsu
    have hss : Dhcp.slice b Dhcp.snameOffset 64 =
        snameInsts.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) := by
      simpa [Dhcp.snameOffset, hsbytes] using hslice_eq 44 64 (by omega)
    simp only [Dhcp.scanOverloaded, hss]
    rw [scan_end_zero_pad snameInsts sPad (fun p hp => ⟨(hsok p hp).1, (hsok p hp).2.1, (hsok p hp).2.2.2⟩)]
    simp
  have hno52 : (fileInsts ++ snameInsts).any (fun p => p.1 == 52) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [beq_iff_eq]
    rcases List.mem_append.mp hp with hf' | hs'
    · cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
      | false => rw [hfile_none hfu] at hf'; cases hf'
      | true => exact (hfile_area hfu).choose_spec.2 p hf' |>.2.2.1
    · cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
      | false => rw [hsname_none hsu] at hs'; cases hs'
      | true => exact (hsname_area hsu).choose_spec.2 p hs' |>.2.2.1
  -- Option 53 and direction
  obtain ⟨i53, hi53, t, hc53, hdec53, hdir53⟩ := hval.has_53
  have h53_col : Dhcp.collect (optInsts ++ fileInsts ++ snameInsts) 53 =
      some (entryBytes (options.val[i53]'hi53) values) := by
    rw [hcollect 53]
    simp only [targetMessage]
    have hfind53 : options.val.find? (fun e => ofW e.code == 53) = some (options.val[i53]'hi53) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by rw [hc53]; rfl, i53, hi53, rfl, fun j hj => ?_⟩
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hof
      have hce : options.val[j].code = 53#u8 := (ofW_eq _ _).mp hof
      have hnd := hval.nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have heq := @hnd ⟨j, by simp; omega⟩ ⟨i53, by simp; omega⟩ (by simpa [hc53] using hce)
      simp at heq; omega
    rw [hfind53]; rfl
  -- Fixed fields & op
  have hop_byte : (Dhcp.byteAt b 0).toNat = fixed.header.op.val := by
    rw [hbyteAt 0 (by omega), ofW_toNat, ← getD_eq out.val 0 (by omega), ← hhdr.hdr.op]
  have hhlen_byte : (Dhcp.byteAt b 2).toNat = fixed.header.hlen.val := by
    rw [hbyteAt 2 (by omega), ofW_toNat, ← getD_eq out.val 2 (by omega), ← hhdr.hdr.hlen]
  have hcookie : Dhcp.slice b Dhcp.optionsOffset 4 = Dhcp.cookie := by
    simp only [Dhcp.optionsOffset]
    rw [hslice_eq 236 4 (by omega), hhdr.cookie]; rfl
  have hfile_c : (if Dhcp.usesFile (ovOf fixed.overload) = true then (Dhcp.FieldContent.options, [])
      else Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128)) =
      (if Dhcp.usesFile (ovOf fixed.overload) = true then .options else .text (wire file), []) := by
    cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hov_ns : fixed.overload = .None ∨ fixed.overload = .Sname := by
        cases h : fixed.overload with
        | None => exact Or.inl rfl | Sname => exact Or.inr rfl
        | File => rw [h] at hfu; cases hfu | Both => rw [h] at hfu; cases hfu
      have hft := hhdr.file_text hov_ns
      have hfi := hf.file hfu
      have hsf : Dhcp.slice b Dhcp.fileOffset 128 = wire file ++ List.replicate (128 - file.val.length) 0 := by
        simp only [Dhcp.fileOffset]
        rw [hslice_eq 108 128 (by omega), hft, List.map_append, List.map_replicate]; rfl
      rw [hsf]
      exact textField_zero_padded .file (wire file) (128 - file.val.length) hfi.2 (by omega)
  have hsname_c : (if Dhcp.usesSname (ovOf fixed.overload) = true then (Dhcp.FieldContent.options, [])
      else Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64)) =
      (if Dhcp.usesSname (ovOf fixed.overload) = true then .options else .text (wire sname), []) := by
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hov_nf : fixed.overload = .None ∨ fixed.overload = .File := by
        cases h : fixed.overload with
        | None => exact Or.inl rfl | File => exact Or.inr rfl
        | Sname => rw [h] at hsu; cases hsu | Both => rw [h] at hsu; cases hsu
      have hst := hhdr.sname_text hov_nf
      have hsi := hf.sname hsu
      have hss : Dhcp.slice b Dhcp.snameOffset 64 = wire sname ++ List.replicate (64 - sname.val.length) 0 := by
        simp only [Dhcp.snameOffset]
        rw [hslice_eq 44 64 (by omega), hst, List.map_append, List.map_replicate]; rfl
      rw [hss]
      exact textField_zero_padded .sname (wire sname) (64 - sname.val.length) hsi.2 (by omega)
  -- Option deviations = []
  have hopt_devs : Dhcp.optionDeviations (optInsts ++ fileInsts ++ snameInsts) = [] :=
    optionDeviations_nil_of_valid fixed options values hval _ hcollect
  -- Cross deviations = []
  have hcross_devs : Dhcp.crossDeviations (optInsts ++ fileInsts ++ snameInsts) = [] :=
    crossDeviations_nil_of_valid fixed options values hval _ hcollect
  -- Word / flags field agreements
  have hw16_eq : ∀ pos (hpos : pos + 2 ≤ 240),
      Dhcp.be16 (Dhcp.byteAt b pos) (Dhcp.byteAt b (pos + 1)) = UInt16.ofNat (w16 out.val pos) := by
    intro pos hpos
    have h1 := be16_wire out pos (by omega)
    rw [byteAt_wire out pos (by omega), byteAt_wire out (pos + 1) (by omega)] at h1
    rw [hbyteAt pos (by omega), hbyteAt (pos + 1) (by omega)]
    exact h1
  have hw32_eq : ∀ pos (hpos : pos + 4 ≤ 240),
      Dhcp.word32 b pos = UInt32.ofNat (w32 out.val pos) := by
    intro pos hpos
    have h1 := word32_wire out pos (by omega)
    unfold Dhcp.word32 at h1 ⊢
    rw [byteAt_wire out pos (by omega), byteAt_wire out (pos + 1) (by omega),
      byteAt_wire out (pos + 2) (by omega), byteAt_wire out (pos + 3) (by omega)] at h1
    rw [hbyteAt pos (by omega), hbyteAt (pos + 1) (by omega),
      hbyteAt (pos + 2) (by omega), hbyteAt (pos + 3) (by omega)]
    exact h1
  have hflags_hi : (Dhcp.byteAt b 10).toNat = fixed.header.flags.val / 256 := by
    have h1 := hhdr.hdr.flags
    unfold w16 at h1
    rw [getD_eq out.val 10 (by omega), getD_eq out.val 11 (by omega)] at h1
    have hlt11 := u8_lt (out.val[11]'(by omega))
    rw [hbyteAt 10 (by omega), ofW_toNat]; omega
  have hflags_lo : (Dhcp.byteAt b 11).toNat = fixed.header.flags.val % 256 := by
    have h1 := hhdr.hdr.flags
    unfold w16 at h1
    rw [getD_eq out.val 10 (by omega), getD_eq out.val 11 (by omega)] at h1
    have hlt11 := u8_lt (out.val[11]'(by omega))
    rw [hbyteAt 11 (by omega), ofW_toNat]; omega
  have hbc_eq : decide (128 ≤ (Dhcp.byteAt b 10).toNat) = decide (32768 ≤ fixed.header.flags.val) := by
    rw [hflags_hi]; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
  have hres_eq : UInt16.ofNat (((Dhcp.byteAt b 10).toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat) =
      UInt16.ofNat (fixed.header.flags.val % 32768) := by
    have hdiv : (fixed.header.flags.val / 256) % 128 * 256 + fixed.header.flags.val % 256 =
        fixed.header.flags.val % 32768 := by omega
    rw [hflags_hi, hflags_lo, hdiv]
  have hcollect_fun : Dhcp.collect (optInsts ++ fileInsts ++ snameInsts) =
      (targetMessage fixed sname file options values).opts := funext hcollect
  -- Now unfold Dhcp.decode
  have hdec_ok : ∃ rd, Dhcp.decode b = .ok rd ∧
      rd.msg = targetMessage fixed sname file options values ∧
      rd.instances = optInsts ++ fileInsts ++ snameInsts ∧
      rd.deviations = [] := by
    unfold Dhcp.decode
    have hshort : ¬ b.length < Dhcp.optionsOffset + 4 := by simp [Dhcp.optionsOffset, hblen]; omega
    have hlong : ¬ 65507 < b.length := by omega
    have hhl : ¬ 16 < (Dhcp.byteAt b 2).toNat := by rw [hhlen_byte]; exact Nat.not_lt.mpr hf.hlen
    simp only [hshort, hlong, ↓reduceIte, hop_byte, hhl, hcookie, ne_eq, not_true_eq_false]
    have hstep_tail : ∀ (op : Dhcp.Op),
        ((op == Dhcp.Op.bootRequest) == t.fromClient) = true →
        (op = if fixed.header.op = 1#u8 then Dhcp.Op.bootRequest else Dhcp.Op.bootReply) →
        ∃ rd : Dhcp.Reading,
          ((do
            let fileRaw := Dhcp.slice b Dhcp.fileOffset 128
            let snameRaw := Dhcp.slice b Dhcp.snameOffset 64
            let fs ← if Dhcp.usesFile (ovOf fixed.overload) then Dhcp.scanOverloaded .file .fileOverrun fileRaw else pure ⟨[], []⟩
            let ss ← if Dhcp.usesSname (ovOf fixed.overload) then Dhcp.scanOverloaded .sname .snameOverrun snameRaw else pure ⟨[], []⟩
            if (fs.insts ++ ss.insts).any (fun p => p.1 == 52) then throw Dhcp.Reject.overloadOutsideOptions
            let insts := optInsts ++ fs.insts ++ ss.insts
            let opts := Dhcp.collect insts
            let t' ← match opts 53 with
              | none => throw Dhcp.Reject.noMessageType
              | some v =>
                match Dhcp.Kind.messageType.decode v with
                | some (.messageType t') => pure t'
                | _ => throw Dhcp.Reject.badMessageType
            let opDevs := if (op == Dhcp.Op.bootRequest) == t'.fromClient then [] else [Dhcp.Deviation.opMismatch]
            let flagsHi := Dhcp.byteAt b 10
            let broadcast := decide (128 ≤ flagsHi.toNat)
            let reserved := UInt16.ofNat ((flagsHi.toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat)
            let (fileC, fileDevs) :=
              if Dhcp.usesFile (ovOf fixed.overload) then (Dhcp.FieldContent.options, []) else Dhcp.textField .file fileRaw
            let (snameC, snameDevs) :=
              if Dhcp.usesSname (ovOf fixed.overload) then (Dhcp.FieldContent.options, []) else Dhcp.textField .sname snameRaw
            pure {
              msg := {
                op := op
                htype := Dhcp.byteAt b 1
                hlen := Dhcp.byteAt b 2
                hops := Dhcp.byteAt b 3
                xid := Dhcp.word32 b 4
                secs := Dhcp.be16 (Dhcp.byteAt b 8) (Dhcp.byteAt b 9)
                broadcast := broadcast
                reservedFlags := reserved
                ciaddr := Dhcp.word32 b 12
                yiaddr := Dhcp.word32 b 16
                siaddr := Dhcp.word32 b 20
                giaddr := Dhcp.word32 b 24
                chaddr := Dhcp.slice b 28 16
                sname := snameC
                file := fileC
                opts := opts
              }
              instances := insts
              deviations := opDevs ++ [] ++ fs.devs ++ ss.devs ++ snameDevs ++ fileDevs ++
                Dhcp.optionDeviations insts ++ Dhcp.crossDeviations insts
            }) : Except Dhcp.Reject Dhcp.Reading) = .ok rd ∧
          rd.msg = targetMessage fixed sname file options values ∧
          rd.instances = optInsts ++ fileInsts ++ snameInsts ∧
          rd.deviations = [] := by
      intro op hop_dir hop_eq'
      have hmsg_eq : ∀ (fileC snameC : Dhcp.FieldContent),
          fileC = (if Dhcp.usesFile (ovOf fixed.overload) = true then .options else .text (wire file)) →
          snameC = (if Dhcp.usesSname (ovOf fixed.overload) = true then .options else .text (wire sname)) →
          ({
            op := op
            htype := Dhcp.byteAt b 1
            hlen := Dhcp.byteAt b 2
            hops := Dhcp.byteAt b 3
            xid := Dhcp.word32 b 4
            secs := Dhcp.be16 (Dhcp.byteAt b 8) (Dhcp.byteAt b 9)
            broadcast := decide (128 ≤ (Dhcp.byteAt b 10).toNat)
            reservedFlags := UInt16.ofNat (((Dhcp.byteAt b 10).toNat % 128) * 256 + (Dhcp.byteAt b 11).toNat)
            ciaddr := Dhcp.word32 b 12
            yiaddr := Dhcp.word32 b 16
            siaddr := Dhcp.word32 b 20
            giaddr := Dhcp.word32 b 24
            chaddr := Dhcp.slice b 28 16
            sname := snameC
            file := fileC
            opts := Dhcp.collect (optInsts ++ fileInsts ++ snameInsts)
          } : Dhcp.Message) = targetMessage fixed sname file options values := by
        intro fileC snameC hfc hsc
        subst hfc; subst hsc
        simp only [targetMessage, hop_eq', hbyteAt 1 (by omega), hbyteAt 2 (by omega),
          hbyteAt 3 (by omega), ← getD_eq out.val 1 (by omega), ← getD_eq out.val 2 (by omega),
          ← getD_eq out.val 3 (by omega), ← hhdr.hdr.htype, ← hhdr.hdr.hlen, ← hhdr.hdr.hops,
          hw32_eq 4 (by omega), hw16_eq 8 (by omega), hw32_eq 12 (by omega), hw32_eq 16 (by omega),
          hw32_eq 20 (by omega), hw32_eq 24 (by omega), ← hhdr.hdr.xid, ← hhdr.hdr.secs,
          ← hhdr.hdr.ciaddr, ← hhdr.hdr.yiaddr, ← hhdr.hdr.siaddr, ← hhdr.hdr.giaddr,
          hbc_eq, hres_eq, hslice_eq 28 16 (by omega), hhdr.chaddr, hcollect_fun]
      cases hfu : Dhcp.usesFile (ovOf fixed.overload) <;> cases hsu : Dhcp.usesSname (ovOf fixed.overload)
      · have hfn := hfile_none hfu; have hsn := hsname_none hsu
        have hfc' : Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128) = (.text (wire file), []) := by
          simpa [hfu] using hfile_c
        have hsc' : Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64) = (.text (wire sname), []) := by
          simpa [hsu] using hsname_c
        rw [hfn, hsn] at hno52 h53_col hopt_devs hcross_devs hmsg_eq ⊢
        simp only [List.append_nil] at hno52 h53_col hopt_devs hcross_devs hmsg_eq
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind,
          hno52, h53_col, hdec53, hop_dir, hfc', hsc', hopt_devs, hcross_devs, List.append_nil]
        exact ⟨_, rfl, hmsg_eq _ _ (by simp [hfu]) (by simp [hsu]), rfl, rfl⟩
      · have hfn := hfile_none hfu; have hst := hss_true hsu
        have hfc' : Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128) = (.text (wire file), []) := by
          simpa [hfu] using hfile_c
        rw [hfn] at hno52 h53_col hopt_devs hcross_devs hmsg_eq ⊢
        simp only [List.append_nil, List.nil_append] at hno52 h53_col hopt_devs hcross_devs hmsg_eq
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ok_bind,
          hst, hno52, h53_col, hdec53, hop_dir, hfc', hopt_devs, hcross_devs, List.append_nil, List.nil_append]
        exact ⟨_, rfl, hmsg_eq _ _ (by simp [hfu]) (by simp [hsu]), rfl, rfl⟩
      · have hft := hfs_true hfu; have hsn := hsname_none hsu
        have hsc' : Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64) = (.text (wire sname), []) := by
          simpa [hsu] using hsname_c
        rw [hsn] at hno52 h53_col hopt_devs hcross_devs hmsg_eq ⊢
        simp only [List.append_nil] at hno52 h53_col hopt_devs hcross_devs hmsg_eq
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ok_bind,
          hft, hno52, h53_col, hdec53, hop_dir, hsc', hopt_devs, hcross_devs, List.append_nil]
        exact ⟨_, rfl, hmsg_eq _ _ (by simp [hfu]) (by simp [hsu]), rfl, rfl⟩
      · have hft := hfs_true hfu; have hst := hss_true hsu
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ok_bind,
          hft, hst, hno52, h53_col, hdec53, hop_dir, hopt_devs, hcross_devs, List.append_nil]
        exact ⟨_, rfl, hmsg_eq _ _ (by simp [hfu]) (by simp [hsu]), rfl, rfl⟩
    rcases hf.op with hop1 | hop2
    · have hop1u : fixed.header.op = 1#u8 := (DhcpArea.u8_eq_iff _ _).mpr hop1
      have ht_fc : t.fromClient = true := by rw [← hdir53, hop1u]
      simp only [hop1, pure_bind, hopt_scan, hov_eq]
      exact hstep_tail .bootRequest (by rw [ht_fc]; rfl) (by simp [hop1u])
    · have hop2ne : fixed.header.op ≠ 1#u8 := fun h => by
        have := (DhcpArea.u8_eq_iff _ _).mp h; change fixed.header.op.val = 1 at this; omega
      have ht_fc : t.fromClient = false := by
        cases hfc : t.fromClient with
        | false => rfl
        | true => exact absurd (hdir53.mpr hfc) hop2ne
      simp only [hop2, pure_bind, hopt_scan, hov_eq]
      exact hstep_tail .bootReply (by rw [ht_fc]; rfl) (by simp [hop2ne])
  obtain ⟨rd, hrd, hmsg, hinsts, hdevs⟩ := hdec_ok
  exact ⟨rd, hrd, hmsg, hinsts, hdevs, ⟨rd, hrd, hmsg, hdevs⟩, hpads⟩

/-! ## `emit_direct` specification -/

/-- Instances emitted by `emit_direct` for a list of option entries. -/
def directInsts (es : List dhcp.OptionEntry) (values : Slice U8) : List (UInt8 × Dhcp.Bytes) :=
  es.flatMap (fun e => chunksInsts (ofW e.code) (entryBytes e values))

theorem directInsts_bytes (es : List dhcp.OptionEntry) (values : Slice U8) :
    (directInsts es values).flatMap (fun p => tlvBytes p.1 p.2) =
      es.flatMap (fun e => chunksBytes (ofW e.code) (entryBytes e values)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [directInsts, List.flatMap_cons, List.flatMap_append]
    rw [← ih]; rfl

theorem collect_directInsts (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hnodup : (options.val.map (·.code)).Nodup) (c : UInt8) :
    Dhcp.collect (directInsts options.val values) c =
      (options.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values) := by
  generalize options.val = es at hnodup ⊢
  induction es with
  | nil => simp [directInsts]
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hstep : directInsts (e :: rest) values =
        chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values := rfl
    rw [hstep, collect_append, collect_chunksInsts]
    by_cases h : c = ofW e.code
    · subst h
      have hnone : rest.find? (fun x => ofW x.code == ofW e.code) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [beq_iff_eq]
        intro heq
        have hceq : x.code = e.code := (ofW_eq _ _).mp heq
        exact hnodup.1 (List.mem_map.mpr ⟨x, hx, hceq⟩)
      rw [ih hnodup.2, hnone]
      simp
    · have hne : (ofW e.code == c) = false := by
        rw [beq_eq_false_iff_ne]; exact fun he => h he.symm
      rw [ih hnodup.2]
      simp [h, hne]

private theorem emit_direct_loop_spec (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length) :
    ∀ k (out : Slice U8) (pos i : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      pos.val + ((options.val.drop i.val).map (fun e => minTlvCost e.len.val)).sum ≤ out.val.length →
      ∃ out' pos', dhcp.emit_direct_loop options values out pos i = ok (out', pos') ∧
        pos'.val = pos.val + ((options.val.drop i.val).map (fun e => minTlvCost e.len.val)).sum ∧
        out'.val.length = out.val.length ∧
        (out'.val.slice pos.val pos'.val).map ofW =
          (directInsts (options.val.drop i.val) values).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
          out'.val[j]! = out.val[j]!) := by
  intro k
  induction k with
  | zero =>
    intro out pos i hk hi hroom
    rw [dhcp.emit_direct_loop]
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hdrop : options.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hnot, ↓reduceIte, hdrop, List.map_nil, List.sum_nil, directInsts, List.flatMap_nil]
    exact ⟨out, pos, rfl, by omega, rfl, by simp [List.slice], fun _ _ _ => rfl⟩
  | succ k ih =>
    intro out pos i hk hi hroom
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    set e := options.val[i.val]'hlt
    have hdrop : options.val.drop i.val = e :: options.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop, List.map_cons, List.sum_cons] at hroom
    have hbi : e.start.val + e.len.val ≤ values.val.length := hbounds i.val hlt
    obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
    have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
    obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
    have hval_len : val.val.length = e.len.val := by
      rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
    have hval_wire : wire val = entryBytes e values := by simp [wire, entryBytes, hvalv, hendpv']
    obtain ⟨pos1, out1, hwc, hpos1v, hl1, hwc_bytes, hwc_pres⟩ :=
      write_chunks_spec out pos e.code val (by rw [hval_len]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    obtain ⟨out2, pos2, hrec, hpos2v, hl2, hrec_bytes, hrec_pres⟩ :=
      ih out1 pos1 i2 (by omega) (by omega) (by rw [hi2v', hl1, hpos1v, hval_len]; omega)
    rw [hval_len] at hpos1v
    rw [hi2v'] at hpos2v hrec_bytes
    have heval : dhcp.emit_direct_loop options values out pos i = ok (out2, pos2) := by
      rw [dhcp.emit_direct_loop]
      simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
      rw [hendp, bind_ok, hval, bind_ok]
      simp [hwc, hi2, hrec, e]
    rw [heval]
    refine ⟨out2, pos2, rfl, by rw [hdrop, List.map_cons, List.sum_cons]; omega,
      by omega, ?_, ?_⟩
    · rw [hdrop, directInsts, List.flatMap_cons, List.flatMap_append]
      have hsplit : out2.val.slice pos.val pos2.val =
          out2.val.slice pos.val pos1.val ++ out2.val.slice pos1.val pos2.val := by
        apply List.ext_getElem
        · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
            DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]
          omega
        · intro j hj1 hj2
          rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
          by_cases hj : j < pos1.val - pos.val
          · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
            simp [List.slice]
          · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
            simp only [List.slice, List.getElem_take, List.getElem_drop, List.length_take,
              List.length_drop]
            congr 1; omega
      rw [hsplit, List.map_append]
      congr 1
      · have hsame : out2.val.slice pos.val pos1.val = out1.val.slice pos.val pos1.val := by
          apply slice_eq_of_getElem _ _ pos.val pos1.val (by omega) (by omega)
          intro j hj1 hj2
          rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
          exact hrec_pres j (by omega) (Or.inl hj2)
        rw [hsame, hwc_bytes, hval_wire]; rfl
    · intro j hj hout
      rw [hrec_pres j (by omega) (by omega), hwc_pres j hj (by omega)]

theorem emit_direct_spec (ov : dhcp.Overload)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length)
    (hroom : 240 + (options.val.map (fun e => minTlvCost e.len.val)).sum + 1 ≤ out.val.length) :
    ∃ len out', dhcp.emit_direct ov options values out = ok (len, out') ∧
      len.val = 240 + (options.val.map (fun e => minTlvCost e.len.val)).sum + 1 ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice 240 len.val).map ofW =
        (directInsts options.val values).flatMap (fun p => tlvBytes p.1 p.2) ++ [255] ∧
      (Dhcp.usesFile (ovOf ov) = true →
        (out'.val.slice 108 236).map ofW = 255 :: List.replicate 127 0) ∧
      (Dhcp.usesSname (ovOf ov) = true →
        (out'.val.slice 44 108).map ofW = 255 :: List.replicate 63 0) ∧
      (∀ j (_ : j < out.val.length), j < 44 ∨ (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf ov) = false) ∨
        (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf ov) = false) ∨ (236 ≤ j ∧ j < 240) ∨ len.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.emit_direct
  have hmin : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  have hfi : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  have hsn : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
  have hop : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨out1, pos, hloop, hposv, hl1, hbytes, hpres1⟩ :=
    emit_direct_loop_spec options values hbounds options.val.length out dhcp.MIN_MESSAGE 0#usize
      (by simp) (by simp) (by rw [hmin, h0v, List.drop_zero]; omega)
  rw [hmin, h0v, List.drop_zero] at hposv hbytes
  obtain ⟨_, back, hmut, -, hback⟩ := slice_index_mut_ok out1 pos (by omega)
  simp [hloop, hmut, overload_file_spec]
  obtain ⟨out1e, ho1e_eq⟩ : ∃ x, x = back 255#u8 := ⟨_, rfl⟩
  have ho1ev : out1e.val = out1.val.set pos.val 255#u8 := by rw [ho1e_eq]; exact hback 255#u8
  have hl1e : out1e.val.length = out.val.length := by rw [ho1ev]; simp [hl1]
  rw [← ho1e_eq]
  -- file overload end + zero pad
  have hstep_f : ∃ out2,
      (if Dhcp.usesFile (ovOf ov) = true then do
          let out4 ← Slice.update out1e dhcp.FILE_AT 255#u8
          let i ← dhcp.FILE_AT + 1#usize
          let (s, back1) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut
            { start := i, «end» := dhcp.OPTIONS_AT } out4
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
          ok (back1 s1)
       else ok out1e) = ok out2 ∧
      out2.val.length = out.val.length ∧
      (Dhcp.usesFile (ovOf ov) = true → (out2.val.slice 108 236).map ofW = 255 :: List.replicate 127 0) ∧
      (∀ j (_ : j < out.val.length), j < 108 ∨ 236 ≤ j ∨ Dhcp.usesFile (ovOf ov) = false →
        out2.val[j]! = out1e.val[j]!) := by
    cases hfu : Dhcp.usesFile (ovOf ov) with
    | false => exact ⟨out1e, rfl, hl1e, (fun h => by cases h), fun _ _ _ => rfl⟩
    | true =>
      obtain ⟨out4, hout4, hout4v⟩ := slice_update_ok out1e dhcp.FILE_AT 255#u8 (by omega)
      rw [hfi] at hout4v
      have hl4 : out4.val.length = out.val.length := by rw [hout4v]; simp [hl1e]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.FILE_AT) (y := 1#usize) (by rw [hfi]; scalar_tac))
      have hiv' : i.val = 109 := by have h1 : i.val = dhcp.FILE_AT.val + 1 := hiv; omega
      obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out4 i dhcp.OPTIONS_AT (by omega) (by omega)
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
      have hslen : s.val.length = 127 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      obtain ⟨out2, ho2_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
      have ho2v : out2.val = out4.val.take 109 ++ List.replicate 127 0#u8 ++ out4.val.drop 236 := by
        have h1 := hback1 s1; rw [← ho2_eq, hs1v, hslen, hiv'] at h1
        rw [h1, setSlice_eq_append _ _ 109 (by rw [List.length_replicate]; omega), List.length_replicate]
      have hl2 : out2.val.length = out.val.length := by
        rw [ho2v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut1
      refine ⟨out2, by simp [hout4, hi, hmut1, hs1, ← ho2_eq],
        hl2, fun _ => ?_, ?_⟩
      · apply List.ext_getElem
        · rw [List.length_map, DhcpValues.slice_length _ _ _ (by omega)]; simp
        · intro j hj1 hj2
          simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
          simp only [List.length_cons, List.length_replicate] at hj2
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have : out2.val[108]'(by omega) = 255#u8 := by
              rw [← getElem!_pos out2.val 108 (by omega), ho2v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                ← getElem!_pos out4.val 108 (by omega), hout4v,
                getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
            rw [this]; rfl
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_replicate]
            have : out2.val[108 + (k + 1)]'(by omega) = 0#u8 := by
              rw [← getElem!_pos out2.val (108 + (k + 1)) (by omega), ho2v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
            rw [this]; rfl
      · intro j hj hcond
        rcases hcond with hlt | hge | hf
        · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1e.val j (by omega)]
        · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
          simp only [List.length_append, List.length_take, List.length_replicate,
            Nat.min_eq_left (by omega : 109 ≤ out4.val.length), List.getElem_drop]
          have heq : 236 + (j - (109 + 127)) = j := by omega
          simp only [heq]
          rw [← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1e.val j (by omega)]
        · cases hf
  obtain ⟨out2, hout2, hl2, hfile2, hpres2⟩ := hstep_f
  rw [hout2, bind_ok, overload_sname_spec, bind_ok]
  -- sname overload end + zero pad
  have hstep_s : ∃ out3,
      (if Dhcp.usesSname (ovOf ov) = true then do
          let out4 ← Slice.update out2 dhcp.SNAME_AT 255#u8
          let i ← dhcp.SNAME_AT + 1#usize
          let (s, back1) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut
            { start := i, «end» := dhcp.FILE_AT } out4
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
          ok (back1 s1)
       else ok out2) = ok out3 ∧
      out3.val.length = out.val.length ∧
      (Dhcp.usesSname (ovOf ov) = true → (out3.val.slice 44 108).map ofW = 255 :: List.replicate 63 0) ∧
      (∀ j (_ : j < out.val.length), j < 44 ∨ 108 ≤ j ∨ Dhcp.usesSname (ovOf ov) = false →
        out3.val[j]! = out2.val[j]!) := by
    cases hsu : Dhcp.usesSname (ovOf ov) with
    | false => exact ⟨out2, rfl, hl2, (fun h => by cases h), fun _ _ _ => rfl⟩
    | true =>
      obtain ⟨out4, hout4, hout4v⟩ := slice_update_ok out2 dhcp.SNAME_AT 255#u8 (by omega)
      rw [hsn] at hout4v
      have hl4 : out4.val.length = out.val.length := by rw [hout4v]; simp [hl2]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.SNAME_AT) (y := 1#usize) (by rw [hsn]; scalar_tac))
      have hiv' : i.val = 45 := by have h1 : i.val = dhcp.SNAME_AT.val + 1 := hiv; omega
      obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out4 i dhcp.FILE_AT (by omega) (by omega)
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
      have hslen : s.val.length = 63 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      obtain ⟨out3, ho3_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
      have ho3v : out3.val = out4.val.take 45 ++ List.replicate 63 0#u8 ++ out4.val.drop 108 := by
        have h1 := hback1 s1; rw [← ho3_eq, hs1v, hslen, hiv'] at h1
        rw [h1, setSlice_eq_append _ _ 45 (by rw [List.length_replicate]; omega), List.length_replicate]
      have hl3 : out3.val.length = out.val.length := by
        rw [ho3v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut1
      refine ⟨out3, by simp [hout4, hi, hmut1, hs1, ← ho3_eq],
        hl3, fun _ => ?_, ?_⟩
      · apply List.ext_getElem
        · rw [List.length_map, DhcpValues.slice_length _ _ _ (by omega)]; simp
        · intro j hj1 hj2
          simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
          simp only [List.length_cons, List.length_replicate] at hj2
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have : out3.val[44]'(by omega) = 255#u8 := by
              rw [← getElem!_pos out3.val 44 (by omega), ho3v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                ← getElem!_pos out4.val 44 (by omega), hout4v,
                getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
            rw [this]; rfl
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_replicate]
            have : out3.val[44 + (k + 1)]'(by omega) = 0#u8 := by
              rw [← getElem!_pos out3.val (44 + (k + 1)) (by omega), ho3v,
                getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
            rw [this]; rfl
      · intro j hj hcond
        rcases hcond with hlt | hge | hf
        · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out2.val j (by omega)]
        · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
            List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
          simp only [List.length_append, List.length_take, List.length_replicate,
            Nat.min_eq_left (by omega : 45 ≤ out4.val.length), List.getElem_drop]
          have heq : 108 + (j - (45 + 63)) = j := by omega
          simp only [heq]
          rw [← getElem!_pos out4.val j (by omega), hout4v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out2.val j (by omega)]
        · cases hf
  obtain ⟨out3, hout3, hl3, hsname3, hpres3⟩ := hstep_s
  rw [hout3, bind_ok]
  obtain ⟨len, hlen, hlenv⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hlenv' : len.val = pos.val + 1 := by simpa using hlenv
  rw [hlen, bind_ok]
  refine ⟨len, out3, rfl, by omega, hl3, ?_, ?_, hsname3, ?_⟩
  · -- options area slice = directInsts bytes ++ [255]
    have hsplit : out3.val.slice 240 len.val = out3.val.slice 240 pos.val ++ [255#u8] := by
      apply List.ext_getElem
      · rw [List.length_append, List.length_singleton,
          DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
      · intro j hj1 hj2
        rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
        by_cases hj : j < pos.val - 240
        · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
          simp [List.slice]
        · have hjeq : j = pos.val - 240 := by omega
          rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
          simp only [hjeq, List.getElem_singleton, List.slice, List.getElem_take, List.getElem_drop]
          have heq : 240 + (pos.val - 240) = pos.val := by omega
          rw [← getElem!_pos out3.val _ (by omega), heq, hpres3 pos.val (by omega) (by omega),
            hpres2 pos.val (by omega) (by omega), ho1ev,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
    have hsame : out3.val.slice 240 pos.val = out1.val.slice 240 pos.val := by
      apply slice_eq_of_getElem _ _ 240 pos.val (by omega) (by omega)
      intro j hj1 hj2
      rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos out1.val j (by omega),
        hpres3 j (by omega) (by omega), hpres2 j (by omega) (by omega), ho1ev,
        getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega),
        ← getElem!_pos out1.val j (by omega)]
    rw [hsplit, List.map_append, hsame, hbytes]; rfl
  · intro hfu
    have hsame : out3.val.slice 108 236 = out2.val.slice 108 236 := by
      apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
      intro j hj1 hj2
      rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos out2.val j (by omega)]
      exact hpres3 j (by omega) (by omega)
    rw [hsame]; exact hfile2 hfu
  · intro j hj hcond
    have hne_pos : j ≠ pos.val := by
      rcases hcond with h | h | h | h | h <;> omega
    have h1 : out3.val[j]! = out2.val[j]! := by
      apply hpres3 j hj
      rcases hcond with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h.2.2)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
    have h2 : out2.val[j]! = out1e.val[j]! := by
      apply hpres2 j hj
      rcases hcond with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h.2.2)
      · exact Or.inl h.2.1
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inl (by omega))
    rw [← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
    rw [h1, h2, ho1ev, getElem!_pos _ _ (by rw [List.length_set]; omega),
      List.getElem_set_ne (Ne.symm hne_pos), ← getElem!_pos out1.val j (by omega)]
    apply hpres1 j hj
    rcases hcond with h | h | h | h | h <;> omega


end DhcpEncode
