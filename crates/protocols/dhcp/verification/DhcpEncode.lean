import DhcpEncodePackComplete

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodeInternal

/-- Main soundness theorem for `encode_message_padded`: whenever it succeeds and returns
`(Ok len, out')`, the prefix `b = wire (out'.val.take len.val)` satisfies:
* `Dhcp.Conforms b m`, `Dhcp.EncodeOk (min out.val.length 65507) m b`, `Dhcp.PadsAfterEnd b`,
  and `Dhcp.DatagramSizeOk b d` for any valid IPv4 header fitting `b.length + d.ipHeaderLength + 8 ≤ 65535`;
* `min_len.val ≤ len.val ≤ min out.val.length 65507`;
* and whenever `fixed.overload = .None` (or `total_cost ≤ opt_cap`, i.e. the direct path),
  `rd.instances = directInsts options.val values`, giving `Dhcp.Whole` for every option of
  length ≤ 255, `Dhcp.SplitsOnlyForced`, and (when `Dhcp.TextNulFree m`) `Dhcp.EncodingShould`. -/
theorem encode_message_padded_sound
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (min_len : Usize) (out out' : Slice U8) (len : Usize)
    (hok : dhcp.encode_message_padded fixed sname file options values min_len out =
      ok (.Ok len, out')) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    let lim := min out.val.length 65507
    out'.val.length = out.val.length ∧
    240 ≤ len.val ∧ min_len.val ≤ len.val ∧ len.val ≤ lim ∧
    OptionsValid fixed options values ∧
    Dhcp.Conforms b m ∧
    Dhcp.EncodeOk lim m b ∧
    Dhcp.PadsAfterEnd b ∧
    (fixed.overload = .None →
      ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ rd.instances = directInsts options.val values ∧
        (∀ c : UInt8, (∀ v, m.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
        (∀ peerSplits : Bool, Dhcp.SplitsOnlyForced (Dhcp.EncodeOk lim m) peerSplits b) ∧
        (∀ peerSplits : Bool, Dhcp.TextNulFree m → Dhcp.EncodingShould peerSplits lim b)) := by
  intro b m lim
  unfold dhcp.encode_message_padded at hok
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := write_fixed_spec fixed sname file out
  rw [hwf, bind_ok₂] at hok
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
      Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  | Ok u =>
    cases u
    obtain ⟨hf_ok, hhdr1, htail1⟩ := hwf_post
    simp only [Library.result_branch_ok, bind_ok] at hok
    obtain ⟨r1, hvo, hok⟩ := bind_eq_ok hok
    cases r1 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
        Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
    | Ok tc =>
      simp only [Library.result_branch_ok, bind_ok] at hok
      obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values tc hvo
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
      set limit : Usize := if Slice.len out1 > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE else Slice.len out1
      have hlim_ev : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok limit := by
        by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE <;> simp [limit, h]
      have hlimv : limit.val = lim := by
        by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE
        · have h1 : 65507 < out.val.length := by
            have := (UScalar.lt_equiv _ _).mp h; rw [hmax65] at this; change 65507 < out1.val.length at this; omega
          simp [limit, h, hmax65, lim]; omega
        · have h1 : out.val.length ≤ 65507 := by
            have : ¬ dhcp.MAX_MESSAGE.val < out1.val.length := fun hc => h ((UScalar.lt_equiv _ _).mpr hc); omega
          simp [limit, h, lim, hl1]; omega
      rw [hlim_ev, bind_ok] at hok
      by_cases hlim_bad : (limit <= dhcp.MIN_MESSAGE) || (min_len > limit)
      · simp only [hlim_bad, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
      have hlim_gt : 240 < lim ∧ min_len.val ≤ lim := by
        have h1 : ¬ (limit <= dhcp.MIN_MESSAGE) := fun h => hlim_bad (by simp [h])
        have h2 : ¬ (min_len > limit) := fun h => hlim_bad (by simp [h])
        exact ⟨by change ¬ limit.val ≤ dhcp.MIN_MESSAGE.val at h1; omega,
          by change ¬ limit.val < min_len.val at h2; omega⟩
      simp only [hlim_bad, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := limit) (y := dhcp.MIN_MESSAGE) (by omega))
      have hi1v' : i1.val = lim - 240 := by have h1 := hi1v.1; change i1.val = limit.val - dhcp.MIN_MESSAGE.val at h1; omega
      obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize) (by change 1 ≤ i1.val; omega))
      have hocv' : opt_cap.val = lim - 241 := by have h1 := hocv.1; change opt_cap.val = i1.val - 1 at h1; omega
      rw [hi1, bind_ok, hoc, bind_ok] at hok
      by_cases hdir : tc <= opt_cap
      · -- Direct path!
        have htc_le : tc.val ≤ lim - 241 := by have : tc.val ≤ opt_cap.val := hdir; omega
        simp only [hdir, ↓reduceIte] at hok
        obtain ⟨dlen, out2, hed, hdlenv, hl2, hopt2, hf2, hs2, hpres2⟩ :=
          emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
        rw [hed, bind_ok₂] at hok
        obtain ⟨rlen, out3, hpad, hrlenv, hl3, htake3, hopt3⟩ :=
          pad_tail_spec out2 dlen min_len (by omega) (by omega)
        rw [hpad, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hok
        obtain ⟨hreq, ho3⟩ := hok
        subst rlen; subst out3
        have hhdr3 : HeaderWritten fixed sname file out'.val := by
          apply headerWritten_of_preserved fixed sname file out1.val out'.val hhdr1 (by omega)
          intro j hj hcond
          have ht3 : out'.val[j]'(by omega) = out2.val[j]'(by omega) := by
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
            exact Option.some.inj h1
          rw [ht3, ← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
          apply hpres2 j hj
          rcases hcond with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        have hf3 : Dhcp.usesFile (ovOf fixed.overload) = true →
            (out'.val.slice 108 236).map ofW = 255 :: List.replicate 127 0 := by
          intro hfu
          have hsame : out'.val.slice 108 236 = out2.val.slice 108 236 := by
            apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
            intro j hj1 hj2
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
            exact Option.some.inj h1
          rw [hsame]; exact hf2 hfu
        have hs3 : Dhcp.usesSname (ovOf fixed.overload) = true →
            (out'.val.slice 44 108).map ofW = 255 :: List.replicate 63 0 := by
          intro hsu
          have hsame : out'.val.slice 44 108 = out2.val.slice 44 108 := by
            apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
            intro j hj1 hj2
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
            exact Option.some.inj h1
          rw [hsame]; exact hs2 hsu
        have h52_opt : Dhcp.collect (directInsts options.val values) 52 =
            match ovOf fixed.overload with
            | none => none | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
          rw [collect_directInsts options values hval.nodup 52]
          cases hov : fixed.overload with
          | None =>
            have hnone : options.val.find? (fun e => ofW e.code == 52) = none := by
              rw [List.find?_eq_none]
              intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
              simp only [beq_iff_eq]
              intro h; exact hval.ov_52.1 hov j hj ((ofW_eq _ _).mp h)
            simp [hnone, ovOf]
          | File | Sname | Both =>
            have hne : fixed.overload ≠ .None := by rw [hov]; intro h; cases h
            obtain ⟨j, hj, hc52, hentry⟩ := hval.ov_52.2 hne
            have hfind : options.val.find? (fun e => ofW e.code == 52) = some (options.val[j]'hj) := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hc52]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h
              have hc' : options.val[j'].code = 52#u8 := (ofW_eq _ _).mp h
              have hnd := hval.nodup
              rw [List.nodup_iff_injective_getElem] at hnd
              have heq := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc52] using hc')
              simp at heq; omega
            rw [hfind, Option.map_some, hentry, hov]; rfl
        have hopt_ok : ∀ p ∈ directInsts options.val values, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
          intro p hp
          rw [directInsts, List.mem_flatMap] at hp
          obtain ⟨e, he, hp'⟩ := hp
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have ⟨h0, h255⟩ := hval.codes_ne j hj
          have h1 := chunksInsts_codes _ _ p hp'
          exact ⟨h1.1 ▸ fun h => h0 ((ofW_eq _ _).mp h), h1.1 ▸ fun h => h255 ((ofW_eq _ _).mp h), h1.2⟩
        obtain ⟨rd, hrd, hmsg, hinsts, -, hconf, hpads⟩ :=
          conforms_of_encoded_areas fixed sname file options values out' len.val
            (by omega) (by omega) (by omega)
            ⟨by omega, hf_ok.op, hf_ok.hlen, hf_ok.sname, hf_ok.file⟩ hhdr3 hval
            (directInsts options.val values) [] [] (len.val - dlen.val)
            (by rw [hopt3, hopt2, List.append_assoc]; rfl)
            hopt_ok
            (fun hfu => ⟨127, by simpa using hf3 hfu, by simp⟩) (fun _ => rfl)
            (fun hsu => ⟨63, by simpa using hs3 hsu, by simp⟩) (fun _ => rfl)
            h52_opt
            (fun c => by simpa [m, targetMessage] using collect_directInsts options values hval.nodup c)
        have hblen : b.length = len.val := by simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
        refine ⟨by omega, by omega, by omega, by omega, hval, hconf, ⟨hconf, by omega⟩, hpads, fun _ => ?_⟩
        have hinsts' : rd.instances = directInsts options.val values := by simpa using hinsts
        refine ⟨rd, hrd, hmsg, hinsts', ?_, ?_, ?_⟩
        · intro c hle
          exact (direct_path_whole_and_should fixed sname file options values b rd lim false
            hrd hmsg hinsts' hval.nodup hpads).1 c (by simpa [hmsg] using hle)
        · intro peerSplits
          have := (direct_path_whole_and_should fixed sname file options values b rd lim peerSplits
            hrd hmsg hinsts' hval.nodup hpads).2.1
          simpa [hmsg] using this
        · intro peerSplits hnul
          exact (direct_path_whole_and_should fixed sname file options values b rd lim peerSplits
            hrd hmsg hinsts' hval.nodup hpads).2.2 (by simpa [hmsg] using hnul)
      · -- Overload path!
        have htc_gt : lim - 241 < tc.val := by
          have : ¬ tc.val ≤ opt_cap.val := hdir; omega
        simp only [hdir, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec] at hok
        by_cases hsmall : opt_cap < 3#usize
        · simp only [hsmall, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq,
            false_and] at hok
        simp only [hsmall, ↓reduceIte] at hok
        set f_cap : Usize := if Dhcp.usesFile (ovOf fixed.overload) then 127#usize else 0#usize
        set s_cap : Usize := if Dhcp.usesSname (ovOf fixed.overload) then 63#usize else 0#usize
        have hfcap_ev : (if Dhcp.usesFile (ovOf fixed.overload) = true then ok 127#usize else ok 0#usize) = ok f_cap := by
          dsimp only [f_cap]; split <;> rfl
        have hscap_ev : (if Dhcp.usesSname (ovOf fixed.overload) = true then ok 63#usize else ok 0#usize) = ok s_cap := by
          dsimp only [s_cap]; split <;> rfl
        obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc) (y := opt_cap) (by omega))
        have hneedv' : need.val = tc.val - (lim - 241) := by have h1 := hneedv.1; change need.val = tc.val - opt_cap.val at h1; omega
        obtain ⟨cap_sum, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by
          have hf1 : f_cap.val ≤ 127 := by dsimp only [f_cap]; split <;> simp
          have hs1 : s_cap.val ≤ 63 := by dsimp only [s_cap]; split <;> simp
          scalar_tac))
        have hcsv' : cap_sum.val = f_cap.val + s_cap.val := by simpa using hcsv
        rw [hfcap_ev, bind_ok, hscap_ev, bind_ok, hneed, bind_ok, hcs, bind_ok] at hok
        by_cases hgt : need > cap_sum
        · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        simp only [hgt, ↓reduceIte] at hok
        have hov_ne : fixed.overload ≠ .None := by
          intro hnone
          have hf0 : f_cap.val = 0 := by simp [f_cap, hnone, ovOf, Dhcp.usesFile]
          have hs0 : s_cap.val = 0 := by simp [s_cap, hnone, ovOf, Dhcp.usesSname]
          have : ¬ cap_sum.val < need.val := hgt; omega
        obtain ⟨b2, af1, as1, hpo, hok⟩ := bind_eq_ok₃ hok
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        | true =>
          simp only [↓reduceIte] at hok
          have hpo_z := pack_overload_zero_cap options f_cap s_cap need _ _ af1 as1 hpo
          have hopt_le254 := optionsValid_length_le fixed options values hval
          have helen_le : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507 := by
            intro j hj
            have hmem : minTlvCost options.val[j].len.val ∈ options.val.map (fun e => minTlvCost e.len.val) :=
              List.mem_map.mpr ⟨options.val[j]'hj, List.getElem_mem hj, rfl⟩
            have hle := List.le_sum_of_mem hmem
            have hge := minTlvCost_ge options.val[j].len.val
            have := hval.cost_le; omega
          obtain ⟨r2, out2, hea_raw, hrest⟩ := bind_eq_ok₂ hok
          cases r2 with
          | Err e =>
            simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
              Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hrest
          | Ok alen =>
            have hroom244 : 244 ≤ out1.val.length :=
              emit_allocated_room244 fixed options values out1 out2 af1 as1 alen hov_ne hopt_le254 (by omega) hea_raw
            obtain ⟨r2', out2', hea, hl2, hea_post⟩ :=
              emit_allocated_spec fixed options values out1 af1 as1 (by omega) hval.bounds helen_le
                (by split <;> omega)
                (fun hnf j hj _ => by
                  have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
                  have := hpo_z.1 hf0 j (by omega); omega)
                (fun hns j hj _ => by
                  have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
                  have := hpo_z.2 hs0 j (by omega); omega)
            rw [hea, Result.ok.injEq, Prod.mk.injEq] at hea_raw
            obtain ⟨hreq2, ho2eq⟩ := hea_raw
            subst out2'
            cases hreq2
            simp only [Library.result_branch_ok, bind_ok] at hrest
            obtain ⟨hfit0, hfit1, hfit2, halenv, hopt2, hf2, hs2, hpres2⟩ := hea_post
            have hbase_ge : 240 ≤ (if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 243 else 240) := by split <;> omega
            obtain ⟨rlen, out3, hpad, hrlenv, hl3, htake3, hopt3⟩ :=
              pad_tail_spec out2 alen min_len (by omega) (by omega)
            rw [hpad, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hrest
            obtain ⟨hreq, ho3⟩ := hrest
            subst rlen; subst out3
            have hhdr3 : HeaderWritten fixed sname file out'.val := by
              apply headerWritten_of_preserved fixed sname file out1.val out'.val hhdr1 (by omega)
              intro j hj hcond
              have ht3 : out'.val[j]'(by omega) = out2.val[j]'(by omega) := by
                have h1 := congrArg (fun l => l[j]?) htake3
                simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < out'.val.length),
                  List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
                exact Option.some.inj h1
              rw [ht3, ← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              apply hpres2 j hj
              rcases hcond with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            set areas := allocatedAreas options values af1 as1 0
            set ovInst : List (UInt8 × Dhcp.Bytes) :=
              match ovOf fixed.overload with
              | none => [] | some .file => [(52, [1])] | some .sname => [(52, [2])] | some .both => [(52, [3])]
            have ⟨ha1_ok, ha2_ok, ha3_ok⟩ :=
              allocatedAreas_ok options values af1 as1 hval.codes_ne options.val.length 0 (by simp) (by simp)
            have h52_opt : Dhcp.collect (ovInst ++ areas.1) 52 =
                match ovOf fixed.overload with
                | none => none | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
              have hareas1_no52 : Dhcp.collect areas.1 52 = none := by
                rw [collect_eq]
                have hf : areas.1.filter (fun p => p.1 == 52) = [] := by
                  apply List.filter_eq_nil_iff.mpr
                  intro p hp; simp only [beq_iff_eq]; exact (ha1_ok p hp).2.2.1
                simp [hf, joinAll]
              rw [collect_append, hareas1_no52, joinO_none_right]
              dsimp only [ovInst, ovOf]
              cases fixed.overload <;> decide
            have hcollect_all : ∀ c : UInt8,
                Dhcp.collect ((ovInst ++ areas.1) ++ areas.2.1 ++ areas.2.2) c = m.opts c := by
              intro c
              by_cases hc52 : c = 52
              · subst hc52
                have hno52_f : Dhcp.collect areas.2.1 52 = none := by
                  rw [collect_eq]
                  have hf : areas.2.1.filter (fun p => p.1 == 52) = [] :=
                    List.filter_eq_nil_iff.mpr (fun p hp => by simp only [beq_iff_eq]; exact (ha2_ok p hp).2.2.1)
                  simp [hf, joinAll]
                have hno52_s : Dhcp.collect areas.2.2 52 = none := by
                  rw [collect_eq]
                  have hf : areas.2.2.filter (fun p => p.1 == 52) = [] :=
                    List.filter_eq_nil_iff.mpr (fun p hp => by simp only [beq_iff_eq]; exact (ha3_ok p hp).2.2.1)
                  simp [hf, joinAll]
                rw [collect_append, collect_append, h52_opt, hno52_f, hno52_s, joinO_none_right, joinO_none_right]
                obtain ⟨j, hj, hc52j, hentry⟩ := hval.ov_52.2 hov_ne
                have hfind : options.val.find? (fun e => ofW e.code == 52) = some (options.val[j]'hj) := by
                  rw [List.find?_eq_some_iff_getElem]
                  refine ⟨by rw [hc52j]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
                  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h
                  have hc' : (options.val[j']'(by omega)).code = 52#u8 := (ofW_eq _ 52).mp h
                  have hnd := hval.nodup; rw [List.nodup_iff_injective_getElem] at hnd
                  have heq := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc52j] using hc')
                  simp at heq; omega
                simp only [m, targetMessage, hfind, Option.map_some, hentry]
                cases hov : fixed.overload with
                | None => exact absurd hov hov_ne
                | File => rfl | Sname => rfl | Both => rfl
              · have hov_none : Dhcp.collect ovInst c = none := by
                  have hne52 : ((52 : UInt8) == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hc52)
                  dsimp only [ovInst, ovOf]
                  cases fixed.overload
                  · rfl
                  · rw [collect_eq]; simp only [List.filter_cons, hne52, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, joinAll]
                  · rw [collect_eq]; simp only [List.filter_cons, hne52, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, joinAll]
                  · rw [collect_eq]; simp only [List.filter_cons, hne52, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, joinAll]
                have hre : Dhcp.collect ((ovInst ++ areas.1) ++ areas.2.1 ++ areas.2.2) c =
                    Dhcp.collect (areas.1 ++ areas.2.1 ++ areas.2.2) c := by
                  simp [collect_append, hov_none]
                rw [hre]
                simpa [m, targetMessage] using
                  collect_allocatedAreas options values af1 as1 hval.nodup options.val.length 0 (by simp) (by simp) c hc52
            have hf3 : Dhcp.usesFile (ovOf fixed.overload) = true →
                ∃ fPad, (out'.val.slice 108 236).map ofW =
                  areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) ∧
                ∀ p ∈ areas.2.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255 := by
              intro hfu
              have hsame : out'.val.slice 108 236 = out2.val.slice 108 236 := by
                apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
                intro j hj1 hj2
                have h1 := congrArg (fun l => l[j]?) htake3
                simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < out'.val.length),
                  List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
                exact Option.some.inj h1
              exact ⟨127 - (allocatedCosts options af1 as1 0).2.1, by rw [hsame]; exact hf2 hfu, ha2_ok⟩
            have hs3 : Dhcp.usesSname (ovOf fixed.overload) = true →
                ∃ sPad, (out'.val.slice 44 108).map ofW =
                  areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) ∧
                ∀ p ∈ areas.2.2, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255 := by
              intro hsu
              have hsame : out'.val.slice 44 108 = out2.val.slice 44 108 := by
                apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
                intro j hj1 hj2
                have h1 := congrArg (fun l => l[j]?) htake3
                simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < out'.val.length),
                  List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
                exact Option.some.inj h1
              exact ⟨63 - (allocatedCosts options af1 as1 0).2.2, by rw [hsame]; exact hs2 hsu, ha3_ok⟩
            have hfile_none : Dhcp.usesFile (ovOf fixed.overload) = false → areas.2.1 = [] := by
              intro hnf
              have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
              have haux : ∀ k i, options.val.length - i = k → i ≤ options.val.length →
                  (allocatedAreas options values af1 as1 i).2.1 = [] := by
                intro k; induction k with
                | zero =>
                  intro i hk hi
                  have hEq : i = options.val.length := by omega
                  rw [hEq]; unfold allocatedAreas; simp
                | succ k ih =>
                  intro i hk hi
                  have hlt : i < options.val.length := by omega
                  rw [allocatedAreas_step options values af1 as1 i hlt]
                  have hfi0 := hpo_z.1 hf0 i (by omega)
                  split
                  · simp [allocFileInsts, ih (i + 1) (by omega) (by omega)]
                    change (af1.val.getD i 0#u8).val ≤ 1; omega
                  · exact ih (i + 1) (by omega) (by omega)
              exact haux options.val.length 0 (by simp) (by simp)
            have hsname_none : Dhcp.usesSname (ovOf fixed.overload) = false → areas.2.2 = [] := by
              intro hns
              have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
              have haux : ∀ k i, options.val.length - i = k → i ≤ options.val.length →
                  (allocatedAreas options values af1 as1 i).2.2 = [] := by
                intro k; induction k with
                | zero =>
                  intro i hk hi
                  have hEq : i = options.val.length := by omega
                  rw [hEq]; unfold allocatedAreas; simp
                | succ k ih =>
                  intro i hk hi
                  have hlt : i < options.val.length := by omega
                  rw [allocatedAreas_step options values af1 as1 i hlt]
                  have hsi0 := hpo_z.2 hs0 i (by omega)
                  split
                  · simp [allocSnameInsts, ih (i + 1) (by omega) (by omega)]
                    change (as1.val.getD i 0#u8).val ≤ 1; omega
                  · exact ih (i + 1) (by omega) (by omega)
              exact haux options.val.length 0 (by simp) (by simp)
            have hopt_ok : ∀ p ∈ ovInst ++ areas.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
              intro p hp
              rcases List.mem_append.mp hp with ho | ha
              · cases hov : fixed.overload <;> simp only [ovInst, ovOf, hov] at ho
                · cases ho
                · simp only [List.mem_singleton] at ho; subst ho; decide
                · simp only [List.mem_singleton] at ho; subst ho; decide
                · simp only [List.mem_singleton] at ho; subst ho; decide
              · have h := ha1_ok p ha; exact ⟨h.1, h.2.1, h.2.2.2⟩
            obtain ⟨_, _, _, _, -, hconf, hpads⟩ :=
              conforms_of_encoded_areas fixed sname file options values out' len.val
                (by omega) (by omega) (by omega)
                ⟨by omega, hf_ok.op, hf_ok.hlen, hf_ok.sname, hf_ok.file⟩ hhdr3 hval
                (ovInst ++ areas.1) areas.2.1 areas.2.2 (len.val - alen.val)
                (by rw [hopt3, hopt2, List.append_assoc]; rfl)
                hopt_ok hf3 hfile_none hs3 hsname_none h52_opt hcollect_all
            have hblen : b.length = len.val := by simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
            exact ⟨by omega, by omega, by omega, by omega, hval, hconf, ⟨hconf, by omega⟩, hpads,
              fun hnone => absurd hnone hov_ne⟩

theorem encode_message_sound
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (out out' : Slice U8) (len : Usize)
    (hok : dhcp.encode_message fixed sname file options values out = ok (.Ok len, out')) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    let lim := min out.val.length 65507
    out'.val.length = out.val.length ∧
    240 ≤ len.val ∧ len.val ≤ lim ∧
    OptionsValid fixed options values ∧
    Dhcp.Conforms b m ∧
    Dhcp.EncodeOk lim m b ∧
    Dhcp.PadsAfterEnd b ∧
    (∀ d : Dhcp.Dest, 20 ≤ d.ipHeaderLength → d.ipHeaderLength ≤ 60 → d.ipHeaderLength % 4 = 0 →
      lim + d.ipHeaderLength + 8 ≤ 65535 → Dhcp.DatagramSizeOk b d) ∧
    (fixed.overload = .None →
      ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ rd.instances = directInsts options.val values ∧
        (∀ c : UInt8, (∀ v, m.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
        (∀ peerSplits : Bool, Dhcp.SplitsOnlyForced (Dhcp.EncodeOk lim m) peerSplits b) ∧
        (∀ peerSplits : Bool, Dhcp.TextNulFree m → Dhcp.EncodingShould peerSplits lim b)) := by
  have h := encode_message_padded_sound fixed sname file options values 0#usize out out' len hok
  obtain ⟨hl, h240, -, hlim, hval, hconf, heok, hpads, hdirect⟩ := h
  refine ⟨hl, h240, hlim, hval, hconf, heok, hpads, ?_, hdirect⟩
  intro d h20 h60 h4 htot
  have hblen : ((out'.val.take len.val).map ofW).length = len.val := by
    simp [List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
  exact ⟨h20, h60, h4, by omega⟩

theorem encode_direct_ok
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hout_le : out.val.length ≤ 65507)
    (hfix : FixedInputsOk fixed sname file out)
    (hval : OptionsValid fixed options values)
    (hfit : 240 + (options.val.map (fun e => minTlvCost e.len.val)).sum + 1 ≤
      out.val.length) :
    ∃ len out', dhcp.encode_message fixed sname file options values out = ok (.Ok len, out') := by
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := write_fixed_spec fixed sname file out
  cases r0 with
  | Err e => exact absurd hfix hwf_post
  | Ok u =>
    rw [hwf, bind_ok₂, Library.result_branch_ok, bind_ok]
    obtain ⟨tc, hvo, htcv⟩ := validate_options_complete fixed options values hval
    rw [hvo, bind_ok, Library.result_branch_ok, bind_ok]
    have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
    have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
    have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
      change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
    have hnot_noroom : ((Slice.len out1 <= dhcp.MIN_MESSAGE) || (0#usize > Slice.len out1)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with h1 | h2
      · have : out1.val.length ≤ 240 := by
          have := h1; change out1.val.length ≤ dhcp.MIN_MESSAGE.val at this; omega
        omega
      · have : out1.val.length < 0 := h2; omega
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1)
      (y := dhcp.MIN_MESSAGE) (by change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
    have hi1v' : i1.val = out1.val.length - 240 := by
      have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
    obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize)
      (by scalar_tac))
    have hocv' : opt_cap.val = out1.val.length - 241 := by
      have h1 := hocv.1; change opt_cap.val = i1.val - 1 at h1; omega
    have hdir : tc <= opt_cap := by
      change tc.val ≤ opt_cap.val; omega
    dsimp only
    simp only [hlim_not_gt, ↓reduceIte, bind_ok, hnot_noroom, Bool.false_eq_true,
      hi1, hoc, hdir]
    obtain ⟨dlen, out2, hdirect, -, -, -, -, -, -⟩ :=
      emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
    rw [hdirect, bind_ok₂]
    have hnot_pad : ¬ (0#usize > dlen) := by change ¬ (dlen.val < 0); omega
    simp only [hnot_pad, ↓reduceIte]
    exact ⟨dlen, out2, rfl⟩

theorem encode_overload_ok
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hout_len : out.val.length = 65507)
    (hfix : FixedInputsOk fixed sname file out)
    (hval : OptionsValid fixed options values)
    (htc_gt : 65266 < (options.val.map (fun e => minTlvCost e.len.val)).sum)
    (hpack : ∀ (f_cap s_cap need : Usize),
      f_cap = (if Dhcp.usesFile (ovOf fixed.overload) then 127#usize else 0#usize) →
      s_cap = (if Dhcp.usesSname (ovOf fixed.overload) then 63#usize else 0#usize) →
      need.val = (options.val.map (fun e => minTlvCost e.len.val)).sum - 65266 →
      need.val ≤ f_cap.val + s_cap.val ∧
      ∃ af1 as1, dhcp.pack_overload options f_cap s_cap need
          (Array.repeat 256#usize 0#u8) (Array.repeat 256#usize 0#u8) = ok (true, af1, as1) ∧
        ∀ (out1 : Slice U8), out1.val.length = 65507 →
          ∃ alen out2, dhcp.emit_allocated fixed options values af1 as1 out1 = ok (.Ok alen, out2)) :
    ∃ len out', dhcp.encode_message fixed sname file options values out = ok (.Ok len, out') := by
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := write_fixed_spec fixed sname file out
  cases r0 with
  | Err e => exact absurd hfix hwf_post
  | Ok u =>
    rw [hwf, bind_ok₂, Library.result_branch_ok, bind_ok]
    obtain ⟨tc, hvo, htcv⟩ := validate_options_complete fixed options values hval
    rw [hvo, bind_ok, Library.result_branch_ok, bind_ok]
    have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
    have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
    have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
      change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
    have hnot_noroom : ((Slice.len out1 <= dhcp.MIN_MESSAGE) || (0#usize > Slice.len out1)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with h1 | h2
      · have : out1.val.length ≤ 240 := by have := h1; change out1.val.length ≤ dhcp.MIN_MESSAGE.val at this; omega
        omega
      · have : out1.val.length < 0 := h2; omega
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1) (y := dhcp.MIN_MESSAGE) (by
      change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
    have hi1v' : i1.val = 65267 := by
      have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
    obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize) (by scalar_tac))
    have hocv' : opt_cap.val = 65266 := by simpa [hi1v'] using hocv.1
    have hdir : ¬ (tc <= opt_cap) := by change ¬ tc.val ≤ opt_cap.val; omega
    dsimp only
    simp only [hlim_not_gt, ↓reduceIte, bind_ok, hnot_noroom, Bool.false_eq_true, hi1, hoc, hdir,
      overload_file_spec, overload_sname_spec]
    have hroom : ¬ (opt_cap < 3#usize) := by
      intro h; have h' := (UScalar.lt_equiv _ _).1 h; simp at h'; omega
    simp only [hroom, ↓reduceIte]
    set f_cap : Usize := if Dhcp.usesFile (ovOf fixed.overload) then 127#usize else 0#usize
    set s_cap : Usize := if Dhcp.usesSname (ovOf fixed.overload) then 63#usize else 0#usize
    have hfcap_ev : (if Dhcp.usesFile (ovOf fixed.overload) = true then ok 127#usize else ok 0#usize) = ok f_cap := by
      dsimp only [f_cap]; split <;> rfl
    have hscap_ev : (if Dhcp.usesSname (ovOf fixed.overload) = true then ok 63#usize else ok 0#usize) = ok s_cap := by
      dsimp only [s_cap]; split <;> rfl
    obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc) (y := opt_cap) (by omega))
    have hneedv' : need.val = (options.val.map (fun e => minTlvCost e.len.val)).sum - 65266 := by
      have h1 := hneedv.1; change need.val = tc.val - opt_cap.val at h1; omega
    have hfcap_le : f_cap.val ≤ 127 := by dsimp only [f_cap]; split <;> simp
    have hscap_le : s_cap.val ≤ 63 := by dsimp only [s_cap]; split <;> simp
    obtain ⟨cap_sum, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by scalar_tac))
    have hcsv' : cap_sum.val = f_cap.val + s_cap.val := by simpa using hcsv
    rw [hfcap_ev, bind_ok, hscap_ev, bind_ok, hneed, bind_ok, hcs, bind_ok]
    obtain ⟨hne_cap, af1, as1, hpo, hemit⟩ := hpack f_cap s_cap need rfl rfl hneedv'
    have hngt : ¬ (need > cap_sum) := by change ¬ cap_sum.val < need.val; omega
    simp only [hngt, ↓reduceIte]
    rw [hpo, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte]
    obtain ⟨alen, out2, hea⟩ := hemit out1 (by omega)
    rw [hea, bind_ok₂, Library.result_branch_ok, bind_ok]
    have hnot_pad : ¬ (0#usize > alen) := by change ¬ (alen.val < 0); omega
    simp only [hnot_pad, ↓reduceIte]
    exact ⟨alen, out2, rfl⟩

theorem encode_message_total (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hov : fixed.overload = .None) (hvl : values.val.length ≤ 65507)
    (hout : out.val.length ≤ 65507) :
    ∃ r, dhcp.encode_message fixed sname file options values out = ok r := by
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, hl1, -⟩ := write_fixed_spec fixed sname file out
  rw [hwf, bind_ok₂]
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact ⟨_, rfl⟩
  | Ok u =>
    simp only [Library.result_branch_ok, bind_ok]
    obtain ⟨tc, htc⟩ := validate_options_total fixed options values hvl
    rw [htc, bind_ok]
    cases tc with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
      exact ⟨_, rfl⟩
    | Ok tc =>
      obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values tc htc
      simp only [Library.result_branch_ok, bind_ok]
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
      have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
        change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
      simp only [hlim_not_gt, ↓reduceIte, bind_ok]
      split
      · exact ⟨_, rfl⟩
      rename_i hroom
      have hroom' : 240 < out1.val.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom
        have := hroom.1
        change ¬ (out1.val.length ≤ dhcp.MIN_MESSAGE.val) at this
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1)
        (y := dhcp.MIN_MESSAGE) (by change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
      have hi1v' : i1.val = out1.val.length - 240 := by
        have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
      obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize)
        (by scalar_tac))
      have hocv' : opt_cap.val = out1.val.length - 241 := by simp at hocv; omega
      rw [hi1, bind_ok, hoc, bind_ok]
      split
      · rename_i hdir
        have hdir' : tc.val ≤ opt_cap.val := (UScalar.le_equiv _ _).1 hdir
        obtain ⟨dlen, out2, hdirect, hdlenv, -⟩ :=
          emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
        rw [hdirect, bind_ok₂]
        have hng : ¬ (0#usize > dlen) := by
          intro h; have := (UScalar.lt_equiv _ _).1 h; simp at this
        simp only [hng, ↓reduceIte]
        exact ⟨_, rfl⟩
      · rename_i hdir
        have hdir' : opt_cap.val < tc.val := by
          have : ¬ (tc.val ≤ opt_cap.val) := fun h => hdir ((UScalar.le_equiv _ _).2 h)
          omega
        rw [hov, DhcpRead.overload_file_eq, DhcpRead.overload_sname_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc)
          (y := opt_cap) (by omega))
        obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize)
          (y := 0#usize) (by scalar_tac))
        rw [hneed, bind_ok, hz, bind_ok]
        have hgt : need > z := by
          change z.val < need.val; simp at hneedv hzv; omega
        simp only [hgt, ↓reduceIte]
        split <;> exact ⟨_, rfl⟩

end DhcpEncode
