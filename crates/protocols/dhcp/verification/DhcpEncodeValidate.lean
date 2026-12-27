import DhcpEncodeBase

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

private theorem lengthOk_of_decode_isSome (k : Dhcp.Kind) (bs : List UInt8)
    (h : (k.decode bs).isSome = true) : k.lengthOk bs.length = true := by
  cases hd : k.decode bs with
  | none => rw [hd] at h; cases h
  | some _ =>
    unfold Dhcp.Kind.decode at hd
    by_cases hl : k.lengthOk bs.length
    · exact hl
    · simp [hl] at hd

/-! ## `validate_options` specification -/

/-- Accumulated state invariant during `validate_options_loop`. -/
private structure ValAccInv (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (k : Nat) : Prop where
  seen_iff : ∀ c : U8, seen.val[c.val]'(by rw [seen.property]; have := u8_lt c; simp; omega) =
    decide (∃ j, j < k ∧ ∃ (hj : j < options.val.length), options.val[j].code = c)
  codes_ne : ∀ j (hj : j < options.val.length), j < k →
    options.val[j].code ≠ 0#u8 ∧ options.val[j].code ≠ 255#u8
  nodup : ((options.val.take k).map (·.code)).Nodup
  bounds : ∀ j (hj : j < options.val.length), j < k →
    options.val[j].start.val + options.val[j].len.val ≤ values.val.length
  kind_ok : ∀ j (hj : j < options.val.length), j < k → ∀ kd,
    Dhcp.kindOf (ofW options.val[j].code) = some kd →
    (kd.decode (entryBytes options.val[j] values)).isSome
  has_53 : acc.has_53 = true ↔ ∃ (j : Nat) (hj : j < options.val.length), j < k ∧ options.val[j].code = 53#u8
  ok_53 : ∀ j (hj : j < options.val.length), j < k → options.val[j].code = 53#u8 →
    ∃ t : Dhcp.MessageType,
      Dhcp.Kind.messageType.decode (entryBytes options.val[j] values) = some (.messageType t) ∧
      (fixed.header.op = 1#u8) = t.fromClient
  has_52 : acc.has_52 = true ↔ ∃ (j : Nat) (hj : j < options.val.length), j < k ∧ options.val[j].code = 52#u8
  ok_52 : ∀ j (hj : j < options.val.length), j < k → options.val[j].code = 52#u8 →
    entryBytes options.val[j] values =
      [match fixed.overload with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3]
  mask_eq : acc.mask.map (fun w => UInt32.ofNat w.val) =
    ((options.val.take k).find? (fun e => e.code == 1#u8)).map
      (fun e => Dhcp.word32 (entryBytes e values) 0)
  bcast_eq : acc.bcast.map (fun w => UInt32.ofNat w.val) =
    ((options.val.take k).find? (fun e => e.code == 28#u8)).map
      (fun e => Dhcp.word32 (entryBytes e values) 0)
  cost_eq : acc.total_cost.val = ((options.val.take k).map (fun e => minTlvCost e.len.val)).sum
  cost_le : acc.total_cost.val ≤ 65507

private theorem validate_one_option_of_ok (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (seen seen' : Array Bool 256#usize) (acc acc' : dhcp.ValidatedOptions) (i : Usize)
    (hi : i.val < options.val.length) (hinv : ValAccInv fixed options values seen acc i.val)
    (hok : dhcp.validate_one_option fixed (options.val[i.val]'hi) values seen acc =
      ok (.Ok (), seen', acc')) :
    ValAccInv fixed options values seen' acc' (i.val + 1) := by
  set e := options.val[i.val]'hi
  unfold dhcp.validate_one_option at hok
  by_cases h0255 : e.code = 0#u8 ∨ e.code = 255#u8
  · have hcond : ((e.code = 0#u8) || (e.code = 255#u8)) = true := by
      rcases h0255 with h | h <;> simp [h]
    simp only [hcond, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  push Not at h0255
  have hcond : ((e.code = 0#u8) || (e.code = 255#u8)) = false := by simp [h0255.1, h0255.2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hok
  set ci : Usize := UScalar.cast .Usize e.code
  have hci : ci.val = e.code.val := cast_val e.code
  have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt e.code
  rw [array_idx seen ci (by simp; omega), bind_ok] at hok
  have hseen_val : seen.val[ci.val]'(by rw [seen.property]; simp; omega) =
      decide (∃ j, j < i.val ∧ ∃ (hj : j < options.val.length), options.val[j].code = e.code) := by
    have h1 := hinv.seen_iff e.code; simpa [hci] using h1
  by_cases hdup : ∃ j, j < i.val ∧ ∃ (hj : j < options.val.length), options.val[j].code = e.code
  · rw [hseen_val, decide_eq_true hdup] at hok
    simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  rw [hseen_val, decide_eq_false hdup] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨_, back, hmut, -, hback⟩ := array_index_mut_ok seen ci (by simp; omega)
  simp [hmut] at hok
  set seen1 := back true
  have hseen1v : seen1.val = seen.val.set e.code.val true := by simpa [hci] using hback true
  by_cases hst : values.val.length < e.start.val
  · simp [hst] at hok
  have hst_le : e.start.val ≤ values.val.length := by omega
  simp [hst] at hok
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len values) (y := e.start) (by change e.start.val ≤ values.val.length; omega))
  have hremv' : rem.val = values.val.length - e.start.val := by
    have h1 := hremv.1; change rem.val = values.val.length - e.start.val at h1; exact h1
  rw [hrem, bind_ok] at hok
  by_cases hln : rem.val < e.len.val
  · simp only [hln, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  have hbounds_i : e.start.val + e.len.val ≤ values.val.length := by omega
  simp only [hln, ↓reduceIte] at hok
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  rw [hendp, bind_ok] at hok
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval' : core.slice.index.SliceIndexRangeUsizeSlice.index
      { start := e.start, «end» := endp } values = ok val := hval
  rw [hval', bind_ok] at hok
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hval_wire : wire val = entryBytes e values := by
    simp [wire, entryBytes, hvalv, hendpv']
  obtain ⟨b1, hov, hok⟩ := bind_eq_ok hok
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  | true =>
      simp only [↓reduceIte] at hok
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
      have htake_succ : options.val.take (i.val + 1) = options.val.take i.val ++ [e] :=
        List.take_succ_eq_append_getElem hi
      have hseen1_inv : ∀ c : U8,
          seen1.val[c.val]'(by rw [seen1.property]; have := u8_lt c; simp; omega) =
            decide (∃ j, j < i.val + 1 ∧ ∃ (hj : j < options.val.length), options.val[j].code = c) := by
        intro c
        by_cases hce : c = e.code
        · subst hce; simp only [hseen1v, List.getElem_set_self]
          symm; exact decide_eq_true ⟨i.val, Nat.lt_succ_self _, hi, rfl⟩
        · have hne : c.val ≠ e.code.val := fun h => hce ((DhcpArea.u8_eq_iff _ _).mpr h)
          simp only [hseen1v, List.getElem_set_ne (Ne.symm hne), hinv.seen_iff c]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
          · rintro ⟨j, hj1, hj2, hc⟩
            by_cases hji : j = i.val
            · subst hji; exact absurd hc.symm hce
            · exact ⟨j, by omega, hj2, hc⟩
      have hnodup1 : ((options.val.take (i.val + 1)).map (·.code)).Nodup := by
        rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hinv.nodup, List.nodup_singleton _, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        rw [List.mem_map] at ha
        obtain ⟨e', he', hcode'⟩ := ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
        rw [List.length_take, Nat.min_eq_left (by omega)] at hj
        rw [List.getElem_take] at hcode'
        exact hdup ⟨j, hj, by omega, hcode'⟩
      have hcost_sum :
          ((options.val.take (i.val + 1)).map (fun x => minTlvCost x.len.val)).sum =
            acc.total_cost.val + minTlvCost e.len.val := by
        rw [htake_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          hinv.cost_eq]
      -- Helper: extract cost bound and valid_i once `min_tlv_cost` + addition succeed
      have extract_cost : ∀ (cost : Usize) (tot : Usize),
          dhcp.min_tlv_cost e.len = ok cost →
          cost.val ≤ 65507 - acc.total_cost.val →
          tot.val = acc.total_cost.val + cost.val →
          tot.val = ((options.val.take (i.val + 1)).map (fun x => minTlvCost x.len.val)).sum ∧
          tot.val ≤ 65507 ∧
          ∀ kd, Dhcp.kindOf (ofW e.code) = some kd → (kd.decode (entryBytes e values)).isSome := by
        intro cost tot hmc hle htot
        have hcv := min_tlv_cost_of_ok e.len cost hmc
        have hge := minTlvCost_ge e.len.val
        have hroom_v : val.val.length + 35 ≤ Usize.max := by
          have := usize_max_ge_2_32; omega
        rw [option_valid_spec e.code val hroom_v, hval_wire, Result.ok.injEq] at hov
        refine ⟨by omega, by have := hinv.cost_le; omega, fun kd hkd => ?_⟩
        simpa [hkd] using hov.symm
      obtain ⟨remc, hremc, hremcv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := dhcp.MAX_MESSAGE) (y := acc.total_cost) (by rw [hmax65]; exact hinv.cost_le))
      have hremcv' : remc.val = 65507 - acc.total_cost.val := by
        have h1 := hremcv.1; change remc.val = dhcp.MAX_MESSAGE.val - acc.total_cost.val at h1; omega
      by_cases hc52 : e.code = 52#u8
      · simp only [hc52, ↓reduceIte] at hok
        obtain ⟨b0, hv0, hok⟩ := bind_eq_ok hok
        obtain ⟨ovb, hovb, hok⟩ := bind_eq_ok hok
        rw [overload_octet_spec, Result.ok.injEq] at hovb
        by_cases hne : b0.val = ovb.val
        swap
        · simp only [hne, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        have hbeq : b0 = ovb := UScalar.eq_of_val_eq hne
        simp only [hne, ↓reduceIte] at hok
        obtain ⟨cost, hmc, hok⟩ := bind_eq_ok hok
        rw [hremc, bind_ok] at hok
        by_cases hgt : remc.val < cost.val
        · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        have hle : cost.val ≤ 65507 - acc.total_cost.val := by omega
        simp only [hgt, ↓reduceIte] at hok
        obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
          (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
        rw [htot, bind_ok] at hok
        simp only [Result.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨-, hs', ha'⟩ := hok
        subst seen' acc'
        obtain ⟨htot_sum, htot_le, hkind_e⟩ := extract_cost cost tot hmc hle htotv
        have h52_dec := hkind_e .overload (by rw [hc52]; rfl)
        have h52_len : (entryBytes e values).length = 1 := by
          simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .overload _ h52_dec
        have he_len1 : e.len.val = 1 := by
          rw [← hval_wire, wire_length, hval_len] at h52_len; exact h52_len
        have hb0_eq : val.val[0]'(by omega) = b0 := by
          rw [slice_idx val 0#usize (by simp; omega), Result.ok.injEq] at hv0; exact hv0
        have hentry52 : entryBytes e values =
            [match fixed.overload with | .None => 0 | .File => 1 | .Sname => 2 | .Both => 3] := by
          rw [← hval_wire]
          cases hvlist : val.val with
          | nil => rw [hvlist] at hval_len; simp at hval_len; omega
          | cons x xs =>
            cases xs with
            | cons _ _ => rw [hvlist] at hval_len; simp at hval_len; omega
            | nil =>
              have hx : x = b0 := by simpa [hvlist] using hb0_eq
              rw [wire, hvlist, hx, hbeq, ← hovb]
              cases fixed.overload <;> rfl
        refine ⟨hseen1_inv, ?_, hnodup1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htot_sum, htot_le⟩
        · intro j hj hlt
          by_cases hji : j = i.val
          · subst hji; exact h0255
          · exact hinv.codes_ne j hj (by omega)
        · intro j hj hlt
          by_cases hji : j = i.val
          · subst hji; exact hbounds_i
          · exact hinv.bounds j hj (by omega)
        · intro j hj hlt kd hkd
          by_cases hji : j = i.val
          · subst hji; exact hkind_e kd hkd
          · exact hinv.kind_ok j hj (by omega) kd hkd
        · rw [hinv.has_53]; constructor
          · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
          · rintro ⟨j, hj, hlt, hc⟩
            by_cases hji : j = i.val
            · subst hji; rw [hc52] at hc; cases hc
            · exact ⟨j, hj, by omega, hc⟩
        · intro j hj hlt hc
          by_cases hji : j = i.val
          · subst hji; rw [hc52] at hc; cases hc
          · exact hinv.ok_53 j hj (by omega) hc
        · simp only [true_iff]; exact ⟨i.val, hi, Nat.lt_succ_self _, hc52⟩
        · intro j hj hlt hc
          by_cases hji : j = i.val
          · subst hji; exact hentry52
          · exact hinv.ok_52 j hj (by omega) hc
        · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc52])]; exact hinv.mask_eq
        · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc52])]; exact hinv.bcast_eq
      · simp only [hc52, ↓reduceIte] at hok
        by_cases hc53 : e.code = 53#u8
        · simp only [hc53, ↓reduceIte] at hok
          obtain ⟨b0, hv0, hok⟩ := bind_eq_ok hok
          obtain ⟨o, hmt, hok⟩ := bind_eq_ok hok
          cases o with
          | none => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
          | some mt =>
            have hfc : dhcp.MessageType.from_client mt = ok (Dhcp.MessageType.fromClient (typeOf mt)) := by
              rw [DhcpRead.from_client_eq]; cases mt <;> rfl
            simp only [hfc, bind_ok] at hok
            by_cases hdir_eq : decide (fixed.header.op = 1#u8) = Dhcp.MessageType.fromClient (typeOf mt)
            swap
            · simp only [hdir_eq, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
            simp only [hdir_eq, ↓reduceIte] at hok
            obtain ⟨cost, hmc, hok⟩ := bind_eq_ok hok
            rw [hremc, bind_ok] at hok
            by_cases hgt : remc.val < cost.val
            · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
            have hle : cost.val ≤ 65507 - acc.total_cost.val := by omega
            simp only [hgt, ↓reduceIte] at hok
            obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
              (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
            rw [htot, bind_ok] at hok
            simp only [Result.ok.injEq, Prod.mk.injEq] at hok
            obtain ⟨-, hs', ha'⟩ := hok
            subst seen' acc'
            obtain ⟨htot_sum, htot_le, hkind_e⟩ := extract_cost cost tot hmc hle htotv
            have h53_dec := hkind_e .messageType (by rw [hc53]; rfl)
            have h53_len : (entryBytes e values).length = 1 := by
              simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .messageType _ h53_dec
            have he_len1 : e.len.val = 1 := by
              rw [← hval_wire, wire_length, hval_len] at h53_len; exact h53_len
            have hb0_eq : val.val[0]'(by omega) = b0 := by
              rw [slice_idx val 0#usize (by simp; omega), Result.ok.injEq] at hv0; exact hv0
            have hmt_spec : Dhcp.MessageType.ofCode b0.val = some (typeOf mt) := by
              obtain ⟨r, hr, hrv⟩ := DhcpDecode.of_spec b0
              rw [hr, Result.ok.injEq] at hmt; subst hmt
              simpa [Option.map_some] using hrv.symm
            have hdec53 : Dhcp.Kind.messageType.decode (entryBytes e values) =
                some (.messageType (typeOf mt)) := by
              rw [← hval_wire]
              have hlen1 : (wire val).length = 1 := by rw [wire_length]; omega
              have hba0 : (Dhcp.byteAt (wire val) 0).toNat = b0.val := by
                rw [byteAt_wire val 0 (by omega), hb0_eq]; rfl
              simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen1, hba0, hmt_spec]
            refine ⟨hseen1_inv, ?_, hnodup1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htot_sum, htot_le⟩
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact h0255
              · exact hinv.codes_ne j hj (by omega)
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact hbounds_i
              · exact hinv.bounds j hj (by omega)
            · intro j hj hlt kd hkd
              by_cases hji : j = i.val
              · subst hji; exact hkind_e kd hkd
              · exact hinv.kind_ok j hj (by omega) kd hkd
            · simp only [true_iff]; exact ⟨i.val, hi, Nat.lt_succ_self _, hc53⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; exact ⟨typeOf mt, hdec53, by rw [← hdir_eq]; simp⟩
              · exact hinv.ok_53 j hj (by omega) hc
            · rw [hinv.has_52]; constructor
              · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
              · rintro ⟨j, hj, hlt, hc⟩
                by_cases hji : j = i.val
                · subst hji; rw [hc53] at hc; cases hc
                · exact ⟨j, hj, by omega, hc⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; rw [hc53] at hc; cases hc
              · exact hinv.ok_52 j hj (by omega) hc
            · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc53])]; exact hinv.mask_eq
            · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc53])]; exact hinv.bcast_eq
        · -- Other option code (possibly 1 or 28)
          simp only [hc53, ↓reduceIte] at hok
          have hbe32_word : ∀ (w : U32), dhcp.be32 val 0#usize = ok w → val.val.length = 4 →
              UInt32.ofNat w.val = Dhcp.word32 (entryBytes e values) 0 := by
            intro w hbe h4
            obtain ⟨w', hw', hw'v⟩ := be32_spec val 0#usize (by simp; omega)
            rw [hw', Result.ok.injEq] at hbe; subst hbe
            have hw0 : w'.val = w32 val.val 0 := hw'v
            rw [← hval_wire, word32_wire val 0 (by omega), hw0]
          have hstep_tail : ∀ (acc1 : dhcp.ValidatedOptions),
              acc1.has_52 = acc.has_52 → acc1.has_53 = acc.has_53 →
              acc1.total_cost = acc.total_cost →
              (e.code = 1#u8 → (∀ h4 : val.val.length = 4,
                  acc1.mask.map (fun w => UInt32.ofNat w.val) = some (Dhcp.word32 (entryBytes e values) 0)) ∧
                acc1.bcast = acc.bcast) →
              (e.code = 28#u8 → (∀ h4 : val.val.length = 4,
                  acc1.bcast.map (fun w => UInt32.ofNat w.val) = some (Dhcp.word32 (entryBytes e values) 0)) ∧
                acc1.mask = acc.mask) →
              (e.code ≠ 1#u8 → e.code ≠ 28#u8 → acc1 = acc) →
              (do
                let cost ← dhcp.min_tlv_cost e.len
                let i6 ← dhcp.MAX_MESSAGE - acc1.total_cost
                if cost > i6 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, seen1, acc1)
                else do
                  let i7 ← acc1.total_cost + cost
                  ok (core.result.Result.Ok (), seen1, { acc1 with total_cost := i7 })) =
                ok (core.result.Result.Ok (), seen', acc') →
              ValAccInv fixed options values seen' acc' (i.val + 1) := by
            intro acc1 h52eq h53eq htceq h1eq h28eq hoth hrest
            rw [htceq] at hrest
            obtain ⟨cost, hmc, hrest⟩ := bind_eq_ok hrest
            rw [hremc, bind_ok] at hrest
            by_cases hgt : cost > remc
            · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hrest
            have hle : cost.val ≤ 65507 - acc.total_cost.val := by
              have : ¬ remc.val < cost.val := hgt; omega
            simp only [hgt, ↓reduceIte] at hrest
            obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
              (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
            rw [htot, bind_ok] at hrest
            simp only [Result.ok.injEq, Prod.mk.injEq] at hrest
            obtain ⟨-, hs', ha'⟩ := hrest
            subst seen' acc'
            obtain ⟨htot_sum, htot_le, hkind_e⟩ := extract_cost cost tot hmc hle htotv
            refine ⟨hseen1_inv, ?_, hnodup1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htot_sum, htot_le⟩
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact h0255
              · exact hinv.codes_ne j hj (by omega)
            · intro j hj hlt
              by_cases hji : j = i.val
              · subst hji; exact hbounds_i
              · exact hinv.bounds j hj (by omega)
            · intro j hj hlt kd hkd
              by_cases hji : j = i.val
              · subst hji; exact hkind_e kd hkd
              · exact hinv.kind_ok j hj (by omega) kd hkd
            · rw [h53eq, hinv.has_53]; constructor
              · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
              · rintro ⟨j, hj, hlt, hc⟩
                by_cases hji : j = i.val
                · subst hji; exact absurd hc hc53
                · exact ⟨j, hj, by omega, hc⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; exact absurd hc hc53
              · exact hinv.ok_53 j hj (by omega) hc
            · rw [h52eq, hinv.has_52]; constructor
              · rintro ⟨j, hj, hlt, hc⟩; exact ⟨j, hj, by omega, hc⟩
              · rintro ⟨j, hj, hlt, hc⟩
                by_cases hji : j = i.val
                · subst hji; exact absurd hc hc52
                · exact ⟨j, hj, by omega, hc⟩
            · intro j hj hlt hc
              by_cases hji : j = i.val
              · subst hji; exact absurd hc hc52
              · exact hinv.ok_52 j hj (by omega) hc
            · -- mask_eq
              by_cases hc1 : e.code = 1#u8
              · have hdec1 := hkind_e .subnetMask (by rw [hc1]; rfl)
                have h4 : val.val.length = 4 := by
                  have : (entryBytes e values).length = 4 := by
                    simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .subnetMask _ hdec1
                  rw [← hval_wire, wire_length] at this; exact this
                have hnone := find?_take_none_of_nodup options i.val hi 1#u8 (by simpa [hc1] using hdup)
                rw [find?_take_succ_eq options.val _ i.val hi hnone (by simp [e, hc1])]
                exact (h1eq hc1).1 h4
              · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc1])]
                by_cases hc28 : e.code = 28#u8
                · rw [(h28eq hc28).2]; exact hinv.mask_eq
                · rw [hoth hc1 hc28]; exact hinv.mask_eq
            · -- bcast_eq
              by_cases hc28 : e.code = 28#u8
              · have hdec28 := hkind_e .addr (by rw [hc28]; rfl)
                have h4 : val.val.length = 4 := by
                  have : (entryBytes e values).length = 4 := by
                    simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .addr _ hdec28
                  rw [← hval_wire, wire_length] at this; exact this
                have hnone := find?_take_none_of_nodup options i.val hi 28#u8 (by simpa [hc28] using hdup)
                rw [find?_take_succ_eq options.val _ i.val hi hnone (by simp [e, hc28])]
                exact (h28eq hc28).1 h4
              · rw [find?_take_succ_ne options.val _ i.val hi (by simp [e, hc28])]
                by_cases hc1 : e.code = 1#u8
                · rw [(h1eq hc1).2]; exact hinv.bcast_eq
                · rw [hoth hc1 hc28]; exact hinv.bcast_eq
          obtain ⟨acc1, hacc1, hok⟩ := bind_eq_ok hok
          by_cases hc1 : e.code = 1#u8
          · simp only [hc1, ↓reduceIte] at hacc1
            obtain ⟨w, hbe, hacc1⟩ := bind_eq_ok hacc1
            rw [Result.ok.injEq] at hacc1; subst hacc1
            exact hstep_tail { acc with mask := some w } rfl rfl rfl
              (fun _ => ⟨fun h4 => by simp [hbe32_word w hbe h4], rfl⟩)
              (fun h28 => by rw [hc1] at h28; cases h28)
              (fun hne1 _ => absurd hc1 hne1) hok
          · simp only [hc1, ↓reduceIte] at hacc1
            by_cases hc28 : e.code = 28#u8
            · simp only [hc28, ↓reduceIte] at hacc1
              obtain ⟨w, hbe, hacc1⟩ := bind_eq_ok hacc1
              rw [Result.ok.injEq] at hacc1; subst hacc1
              exact hstep_tail { acc with bcast := some w } rfl rfl rfl
                (fun h1 => absurd h1 hc1)
                (fun _ => ⟨fun h4 => by simp [hbe32_word w hbe h4], rfl⟩)
                (fun _ hne28 => absurd hc28 hne28) hok
            · simp only [hc28, ↓reduceIte, Result.ok.injEq] at hacc1
              subst hacc1
              exact hstep_tail acc rfl rfl rfl
                (fun h1 => absurd h1 hc1) (fun h28 => absurd h28 hc28) (fun _ _ => rfl) hok

private theorem validate_options_loop_of_ok (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) :
    ∀ k (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i tc : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      ValAccInv fixed options values seen acc i.val →
      dhcp.validate_options_loop fixed options values seen acc i = ok (.Ok tc) →
      OptionsValid fixed options values ∧
        tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  intro k
  induction k with
  | zero =>
    intro seen acc i tc hk hi hinv hok
    rw [dhcp.validate_options_loop] at hok
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hieq : i.val = options.val.length := by omega
    simp only [hnot, ↓reduceIte] at hok
    cases h53 : acc.has_53 with
    | false => simp only [h53, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hok
    | true =>
      simp only [h53, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec] at hok
      by_cases h52ne : acc.has_52 != (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload))
      · simp only [h52ne, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hok
      have h52eq : acc.has_52 = (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) := by
        by_contra h; exact h52ne (bne_iff_ne.mpr h)
      simp only [h52ne, Bool.false_eq_true, ↓reduceIte] at hok
      have htake : options.val.take i.val = options.val := List.take_of_length_le (by omega)
      have htc_and_bcast : tc = acc.total_cost ∧
          (∀ w, acc.bcast = some w →
            Dhcp.legalBroadcast (acc.mask.map fun m => UInt32.ofNat m.val) (UInt32.ofNat w.val) = true) := by
        cases hbc : acc.bcast with
        | none =>
          rw [hbc] at hok; simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
          exact ⟨hok.symm, fun _ h => by cases h⟩
        | some a =>
          rw [hbc] at hok
          dsimp only at hok
          rw [legal_broadcast_spec, bind_ok] at hok
          cases hlb : Dhcp.legalBroadcast (acc.mask.map fun m => UInt32.ofNat m.val) (UInt32.ofNat a.val) with
          | false => simp only [hlb, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hok
          | true =>
            simp only [hlb, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] at hok
            exact ⟨hok.symm, fun w hw => by cases hw; exact hlb⟩
      obtain ⟨rfl, hbcast_ok⟩ := htc_and_bcast
      refine ⟨⟨fun j hj => hinv.codes_ne j hj (by omega), ?_, fun j hj => hinv.bounds j hj (by omega),
        fun j hj => hinv.kind_ok j hj (by omega), ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [htake] using hinv.nodup
      · obtain ⟨j, hj, hlt, hc53⟩ := hinv.has_53.mp h53
        obtain ⟨t, hdec, hdir⟩ := hinv.ok_53 j hj hlt hc53
        exact ⟨j, hj, t, hc53, hdec, hdir⟩
      · constructor
        · intro hnone j hj hc52
          have htrue : acc.has_52 = true := hinv.has_52.mpr ⟨j, hj, by omega, hc52⟩
          rw [h52eq, hnone] at htrue; cases htrue
        · intro hne
          have htrue : acc.has_52 = true := by
            rw [h52eq]; cases h : fixed.overload with
            | None => exact absurd h hne
            | File => rfl | Sname => rfl | Both => rfl
          obtain ⟨j, hj, hlt, hc52⟩ := hinv.has_52.mp htrue
          exact ⟨j, hj, hc52, hinv.ok_52 j hj hlt hc52⟩
      · intro j hj hc28
        have hnodup : (options.val.map (·.code)).Nodup := by simpa [htake] using hinv.nodup
        have hfind28 : options.val.find? (fun e => e.code == 28#u8) = some (options.val[j]'hj) := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨by rw [hc28]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
          rw [Bool.not_eq_true', beq_eq_false_iff_ne]; intro hc'
          rw [List.nodup_iff_injective_getElem] at hnodup
          have heq := @hnodup ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc28] using hc')
          simp at heq; omega
        have hb_eq := hinv.bcast_eq
        rw [htake, hfind28] at hb_eq
        cases hbc : acc.bcast with
        | none => rw [hbc] at hb_eq; cases hb_eq
        | some w =>
          rw [hbc] at hb_eq
          simp only [Option.map_some, Option.some.injEq] at hb_eq
          have hm_eq := hinv.mask_eq
          rw [htake] at hm_eq
          rw [← hm_eq, ← hb_eq]
          exact hbcast_ok w hbc
      · have h1 := hinv.cost_eq; rw [htake] at h1; rw [← h1]; exact hinv.cost_le
      · have h1 := hinv.cost_eq; rw [htake] at h1; exact h1
  | succ k ih =>
    intro seen acc i tc hk hi hinv hok
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.validate_options_loop] at hok
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at hok
    obtain ⟨⟨r, seen1, acc1⟩, h1, hok⟩ := bind_eq_ok hok
    cases r with
    | Err e =>
      simp [Library.result_branch_err, Library.result_residual_same] at hok
    | Ok u =>
      cases u
      simp [Library.result_branch_ok] at hok
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok] at hok
      have hinv1 := validate_one_option_of_ok fixed options values seen seen1 acc acc1 i hlt hinv h1
      exact ih seen1 acc1 i2 tc (by omega) (by omega) (by simpa [hi2v'] using hinv1) hok

theorem validate_options_of_ok (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8) (tc : Usize)
    (hok : dhcp.validate_options fixed options values = ok (.Ok tc)) :
    OptionsValid fixed options values ∧
      tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  unfold dhcp.validate_options at hok
  have hinit : ValAccInv fixed options values (Array.repeat 256#usize false)
      { has_52 := false, has_53 := false, mask := none, bcast := none, total_cost := 0#usize } 0 := by
    refine ⟨?_, fun _ _ h => by omega, by simp, fun _ _ h => by omega, fun _ _ h => by omega,
      ?_, fun _ _ h => by omega, ?_, fun _ _ h => by omega, by simp, by simp, by simp, by simp⟩
    · intro c
      simp only [Array.repeat_val, List.getElem_replicate, Nat.not_lt_zero, false_and, exists_false, decide_false]
    · simp
    · simp
  exact validate_options_loop_of_ok fixed options values options.val.length _ _ 0#usize tc
    (by simp) (by simp) hinit hok

/-! ## `validate_options` completeness (used by `DhcpPack.lean`) -/

private theorem validate_one_option_complete (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hv : OptionsValid fixed options values)
    (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize)
    (hi : i.val < options.val.length) (hinv : ValAccInv fixed options values seen acc i.val) :
    ∃ seen' acc',
      dhcp.validate_one_option fixed (options.val[i.val]'hi) values seen acc =
        ok (.Ok (), seen', acc') ∧
      ValAccInv fixed options values seen' acc' (i.val + 1) := by
  set e := options.val[i.val]'hi
  have hcodes : e.code ≠ 0#u8 ∧ e.code ≠ 255#u8 := hv.codes_ne i.val hi
  have hbounds : e.start.val + e.len.val ≤ values.val.length := hv.bounds i.val hi
  have hcost_le_tot : acc.total_cost.val + minTlvCost e.len.val ≤ 65507 := by
    have htake : options.val = options.val.take (i.val + 1) ++ options.val.drop (i.val + 1) :=
      (List.take_append_drop _ _).symm
    have hsum_all := hv.cost_le
    rw [htake, List.map_append, List.sum_append, List.take_succ_eq_append_getElem hi,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ← hinv.cost_eq] at hsum_all
    change acc.total_cost.val + minTlvCost e.len.val +
      ((options.val.drop (i.val + 1)).map (fun e => minTlvCost e.len.val)).sum ≤ 65507 at hsum_all
    omega
  have helen_le : e.len.val ≤ 65507 := by have := minTlvCost_ge e.len.val; omega
  have hdup : ¬ ∃ j, j < i.val ∧ ∃ (hj : j < options.val.length), options.val[j].code = e.code := by
    rintro ⟨j, hji, hj, hc⟩
    have hnd := hv.nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    have heq := @hnd ⟨j, by simp; omega⟩ ⟨i.val, by simp; omega⟩ (by simpa [e] using hc)
    simp at heq; omega
  -- Helper: once we show `validate_one_option = ok (.Ok (), seen', acc')`, `validate_one_option_of_ok` gives `ValAccInv`!
  suffices h : ∃ seen' acc',
      dhcp.validate_one_option fixed e values seen acc = ok (.Ok (), seen', acc') by
    obtain ⟨seen', acc', heq⟩ := h
    exact ⟨seen', acc', heq, validate_one_option_of_ok fixed options values seen seen' acc acc' i hi hinv heq⟩
  unfold dhcp.validate_one_option
  have hcond : ((e.code = 0#u8) || (e.code = 255#u8)) = false := by simp [hcodes.1, hcodes.2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  set ci : Usize := UScalar.cast .Usize e.code
  have hci : ci.val = e.code.val := cast_val e.code
  have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt e.code
  rw [array_idx seen ci (by simp; omega), bind_ok]
  have hseen_false : seen.val[ci.val]'(by rw [seen.property]; simp; omega) = false := by
    have h1 := hinv.seen_iff e.code
    simpa [hci, hdup] using h1
  rw [hseen_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, back, hmut, -, -⟩ := array_index_mut_ok seen ci (by simp; omega)
  have hst : ¬ (values.val.length < e.start.val) := by omega
  simp [hmut, hst]
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len values) (y := e.start) (by change e.start.val ≤ values.val.length; omega))
  have hremv' : rem.val = values.val.length - e.start.val := by
    have h1 := hremv.1; change rem.val = values.val.length - e.start.val at h1; exact h1
  rw [hrem, bind_ok]
  have hln : ¬ (rem.val < e.len.val) := by omega
  simp only [hln, ↓reduceIte]
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  rw [hendp, bind_ok]
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval' : core.slice.index.SliceIndexRangeUsizeSlice.index
      { start := e.start, «end» := endp } values = ok val := hval
  rw [hval', bind_ok]
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hval_wire : wire val = entryBytes e values := by simp [wire, entryBytes, hvalv, hendpv']
  have hov : dhcp.option_valid e.code val = ok true := by
    rw [option_valid_spec e.code val (by have := usize_max_ge_2_32; omega), hval_wire]
    cases hko : Dhcp.kindOf (ofW e.code) with
    | none => rfl
    | some k =>
      show ok ((k.decode (entryBytes e values)).isSome) = ok true
      rw [hv.kind_ok i.val hi k hko]
  rw [hov, bind_ok]
  simp only [↓reduceIte]
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
  obtain ⟨cost, hcost, hcostv⟩ := min_tlv_cost_spec e.len (by have := usize_max_ge_2_32; omega)
  obtain ⟨remc, hremc, hremcv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := dhcp.MAX_MESSAGE) (y := acc.total_cost) (by rw [hmax65]; exact hinv.cost_le))
  have hremcv' : remc.val = 65507 - acc.total_cost.val := by
    have h1 := hremcv.1; change remc.val = dhcp.MAX_MESSAGE.val - acc.total_cost.val at h1; omega
  have hnotgt : ¬ (remc.val < cost.val) := by omega
  obtain ⟨tot, htot, -⟩ := Library.ok_of_spec
    (Usize.add_spec (x := acc.total_cost) (y := cost) (by have := usize_max_ge_2_32; scalar_tac))
  by_cases hc52 : e.code = 52#u8
  · simp only [hc52, ↓reduceIte]
    have hne : fixed.overload ≠ .None := fun h => hv.ov_52.1 h i.val hi hc52
    obtain ⟨j, hj, hj52, hjv⟩ := hv.ov_52.2 hne
    have hji : j = i.val := by
      have hnd := hv.nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have heq := @hnd ⟨j, by simp; omega⟩ ⟨i.val, by simp; omega⟩ (by simpa [e, hc52] using hj52)
      simp at heq; exact heq
    subst hji
    have hlen1 : val.val.length = 1 := by
      have := congrArg List.length hjv
      rw [← hval_wire, wire_length] at this; exact this
    rw [slice_idx val 0#usize (by simp; omega), bind_ok, overload_octet_spec, bind_ok]
    have hb0 : val.val[(0#usize).val]'(by simp; omega) =
        (match fixed.overload with | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8) := by
      have h1 := congrArg (fun l => l[0]?) hjv
      rw [← hval_wire, wire, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.map_some, List.getElem?_cons_zero, Option.some.injEq] at h1
      apply UScalar.eq_of_val_eq
      have h2 := congrArg UInt8.toNat h1
      cases hov : fixed.overload <;> rw [hov] at h2 <;> exact h2
    cases hov_eq : fixed.overload <;> simp only [hov_eq] at hb0 ⊢ <;>
      simp only [hb0, ↓reduceIte, hcost, bind_ok, hremc, hnotgt, htot] <;>
      exact ⟨_, _, rfl⟩
  · simp only [hc52, ↓reduceIte]
    by_cases hc53 : e.code = 53#u8
    · simp only [hc53, ↓reduceIte]
      obtain ⟨j, hj, t, hj53, hdec53, hdir53⟩ := hv.has_53
      have hji : j = i.val := by
        have hnd := hv.nodup
        rw [List.nodup_iff_injective_getElem] at hnd
        have heq := @hnd ⟨j, by simp; omega⟩ ⟨i.val, by simp; omega⟩ (by simpa [e, hc53] using hj53)
        simp at heq; exact heq
      subst hji
      have hee : options.val[i.val]'hi = e := rfl
      rw [hee] at hdec53
      have hlen1 : val.val.length = 1 := by
        have : (entryBytes e values).length = 1 := by
          simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .messageType _ (by simp [hdec53])
        rw [← hval_wire, wire_length] at this; exact this
      rw [slice_idx val 0#usize (by simp; omega), bind_ok]
      have hb0_of : Dhcp.MessageType.ofCode (val.val[(0#usize).val]'(by simp; omega)).val = some t := by
        have h1 : (entryBytes e values).length = 1 := by rw [← hval_wire, wire_length]; exact hlen1
        have hba : (Dhcp.byteAt (entryBytes e values) 0).toNat =
            (val.val[(0#usize).val]'(by simp; omega)).val := by
          rw [← hval_wire, byteAt_wire val 0 (by omega)]; rfl
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hba] at hdec53
        cases hm : Dhcp.MessageType.ofCode (val.val[(0#usize).val]'(by simp; omega)).val with
        | none => rw [hm] at hdec53; cases hdec53
        | some t' => rw [hm] at hdec53; simp at hdec53; subst hdec53; rfl
      obtain ⟨r, hmt_of, hr⟩ := DhcpDecode.of_spec (val.val[(0#usize).val]'(by simp; omega))
      rw [hb0_of] at hr
      cases r with
      | none => cases hr
      | some mt =>
        simp only [Option.map_some, Option.some.injEq] at hr
        subst hr
        rw [hmt_of, bind_ok]
        have hfc : dhcp.MessageType.from_client mt = ok (typeOf mt).fromClient := by
          rw [DhcpRead.from_client_eq]; cases mt <;> rfl
        simp only [hfc, bind_ok]
        have hdir : decide (fixed.header.op = 1#u8) = (typeOf mt).fromClient := by
          simp [hdir53]
        simp only [hdir, ↓reduceIte, hcost, bind_ok, hremc, hnotgt, htot]
        exact ⟨_, _, rfl⟩
    · simp only [hc53, ↓reduceIte]
      by_cases hc1 : e.code = 1#u8
      · simp only [hc1, ↓reduceIte]
        have hdec1 := hv.kind_ok i.val hi .subnetMask (by rw [hc1]; rfl)
        have h4 : val.val.length = 4 := by
          have : (entryBytes e values).length = 4 := by
            simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .subnetMask _ hdec1
          rw [← hval_wire, wire_length] at this; exact this
        obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
        simp only [hw, bind_ok, hcost, hremc, hnotgt, htot]
        exact ⟨_, _, rfl⟩
      · simp only [hc1, ↓reduceIte]
        by_cases hc28 : e.code = 28#u8
        · simp only [hc28, ↓reduceIte]
          have hdec28 := hv.kind_ok i.val hi .addr (by rw [hc28]; rfl)
          have h4 : val.val.length = 4 := by
            have : (entryBytes e values).length = 4 := by
              simpa [Dhcp.Kind.lengthOk] using lengthOk_of_decode_isSome .addr _ hdec28
            rw [← hval_wire, wire_length] at this; exact this
          obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
          simp only [hw, bind_ok, hcost, hremc, hnotgt, htot]
          exact ⟨_, _, rfl⟩
        · simp only [hc28, ↓reduceIte, bind_ok, hcost, hremc, hnotgt, htot]
          exact ⟨_, _, rfl⟩

private theorem validate_options_loop_complete (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hv : OptionsValid fixed options values) :
    ∀ k (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      ValAccInv fixed options values seen acc i.val →
      ∃ tc, dhcp.validate_options_loop fixed options values seen acc i = ok (.Ok tc) ∧
        tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  intro k
  induction k with
  | zero =>
    intro seen acc i hk hi hinv
    rw [dhcp.validate_options_loop]
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hieq : i.val = options.val.length := by omega
    have htake : options.val.take i.val = options.val := List.take_of_length_le (by omega)
    simp only [hnot, ↓reduceIte]
    have h53 : acc.has_53 = true := by
      obtain ⟨j, hj, _, hc53, -, -⟩ := hv.has_53
      exact hinv.has_53.mpr ⟨j, hj, by omega, hc53⟩
    simp only [h53, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec]
    have h52eq : acc.has_52 = (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) := by
      cases hov : fixed.overload with
      | None =>
        change acc.has_52 = false
        cases h : acc.has_52 with
        | false => rfl
        | true =>
          obtain ⟨j, hj, -, hc52⟩ := hinv.has_52.mp h
          exact absurd hc52 (hv.ov_52.1 hov j hj)
      | File | Sname | Both =>
        have hne : fixed.overload ≠ .None := by rw [hov]; intro h; cases h
        obtain ⟨j, hj, hc52, -⟩ := hv.ov_52.2 hne
        have htrue := hinv.has_52.mpr ⟨j, hj, by omega, hc52⟩
        rw [htrue]; rfl
    simp only [h52eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hcost_eq : acc.total_cost.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
      have h1 := hinv.cost_eq; rw [htake] at h1; exact h1
    cases hbc : acc.bcast with
    | none => exact ⟨acc.total_cost, rfl, hcost_eq⟩
    | some a =>
      dsimp only
      rw [legal_broadcast_spec, bind_ok]
      have hb_eq := hinv.bcast_eq
      rw [hbc, htake] at hb_eq
      cases hfind : options.val.find? (fun e => e.code == 28#u8) with
      | none => rw [hfind] at hb_eq; cases hb_eq
      | some e28 =>
        rw [hfind] at hb_eq
        simp only [Option.map_some, Option.some.injEq] at hb_eq
        rw [List.find?_eq_some_iff_getElem] at hfind
        obtain ⟨hc28b, j, hj, rfl, -⟩ := hfind
        have hc28 : options.val[j].code = 28#u8 := by simpa using hc28b
        have hlb := hv.bcast_ok j hj hc28
        have hm_eq := hinv.mask_eq
        rw [htake] at hm_eq
        rw [hm_eq, hb_eq]
        simp [hlb, hcost_eq]
  | succ k ih =>
    intro seen acc i hk hi hinv
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.validate_options_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    obtain ⟨seen1, acc1, h1, hinv1⟩ := validate_one_option_complete fixed options values hv seen acc i hlt hinv
    simp [h1, Library.result_branch_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok]
    exact ih seen1 acc1 i2 (by omega) (by omega) (by simpa [hi2v'] using hinv1)

theorem validate_options_complete (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hv : OptionsValid fixed options values) :
    ∃ tc, dhcp.validate_options fixed options values = ok (.Ok tc) ∧
      tc.val = (options.val.map (fun e => minTlvCost e.len.val)).sum := by
  unfold dhcp.validate_options
  have hinit : ValAccInv fixed options values (Array.repeat 256#usize false)
      { has_52 := false, has_53 := false, mask := none, bcast := none, total_cost := 0#usize } 0 := by
    refine ⟨?_, fun _ _ h => by omega, by simp, fun _ _ h => by omega, fun _ _ h => by omega,
      ?_, fun _ _ h => by omega, ?_, fun _ _ h => by omega, by simp, by simp, by simp, by simp⟩
    · intro c
      simp only [Array.repeat_val, List.getElem_replicate, Nat.not_lt_zero, false_and, exists_false, decide_false]
    · simp
    · simp
  exact validate_options_loop_complete fixed options values hv options.val.length _ _ 0#usize
    (by simp) (by simp) hinit

private theorem length_of_valid_total (code : U8) (val : Slice U8) (k : Dhcp.Kind)
    (hk : Dhcp.kindOf (ofW code) = some k) (hroom : val.val.length + 35 ≤ Usize.max)
    (hv : dhcp.option_valid code val = ok true) : k.lengthOk val.val.length = true := by
  rw [option_valid_spec code val hroom, hk, Result.ok.injEq] at hv
  simpa [wire_length] using lengthOk_of_decode_isSome k (wire val) hv

theorem validate_one_option_total (fixed : dhcp.Fixed) (e : dhcp.OptionEntry)
    (values : Slice U8) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions)
    (hvl : values.val.length ≤ 65507) (hacc : acc.total_cost.val ≤ 65507) :
    ∃ r seen' acc', dhcp.validate_one_option fixed e values seen acc = ok (r, seen', acc') ∧
      acc'.total_cost.val ≤ 65507 := by
  have hmax := usize_max_ge_2_32
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
  unfold dhcp.validate_one_option
  by_cases hc0 : ((e.code = 0#u8) || (e.code = 255#u8)) = true
  · simp only [hc0, ↓reduceIte]; exact ⟨_, _, _, rfl, hacc⟩
  simp only [hc0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  set ci : Usize := UScalar.cast .Usize e.code
  have hci : ci.val = e.code.val := cast_val e.code
  have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt e.code
  rw [array_idx seen ci (by simp; omega), bind_ok]
  cases seen.val[ci.val]'(by rw [seen.property]; simp; omega)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, back, hmut, -, -⟩ := array_index_mut_ok seen ci (by simp; omega)
    simp only [hmut, bind_ok, uncurry_apply_pair]
    split
    · exact ⟨_, _, _, rfl, hacc⟩
    rename_i hst
    have hst' : e.start.val ≤ values.val.length := by
      have : ¬ (values.val.length < e.start.val) := fun h => hst ((UScalar.lt_equiv _ _).2 (by simpa using h)); omega
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := Slice.len values) (y := e.start) (by simpa using hst'))
    rw [hrem, bind_ok]
    split
    · exact ⟨_, _, _, rfl, hacc⟩
    rename_i hln
    have hremv' : rem.val = values.val.length - e.start.val := by simpa using hremv.1
    have hln' : e.len.val ≤ rem.val := by
      have : ¬ (rem.val < e.len.val) := fun h => hln ((UScalar.lt_equiv _ _).2 h); omega
    obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
    have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
    rw [hendp, bind_ok]
    obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
    rw [hval, bind_ok]
    have hval_len : val.val.length = e.len.val := by
      rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
    have hroom : val.val.length + 35 ≤ Usize.max := by omega
    obtain ⟨b1, hv⟩ : ∃ b, dhcp.option_valid e.code val = ok b := ⟨_, option_valid_spec e.code val hroom⟩
    rw [hv, bind_ok]
    cases b1
    · exact ⟨_, _, _, rfl, hacc⟩
    simp only [↓reduceIte]
    obtain ⟨cost, hcost, hcostv⟩ := min_tlv_cost_spec e.len (by
      have : minTlvCost e.len.val ≤ 3 * e.len.val + 2 := by unfold minTlvCost; split <;> omega
      omega)
    obtain ⟨remc, hremc, hremcv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := dhcp.MAX_MESSAGE) (y := acc.total_cost) (by rw [hmax65]; exact hacc))
    have hremcv' : remc.val = 65507 - acc.total_cost.val := by
      have h1 := hremcv.1; rw [hmax65] at h1; exact h1
    have tail : ∀ (a : dhcp.ValidatedOptions) (sn : Array Bool 256#usize),
        a.total_cost = acc.total_cost →
        ∃ r seen' acc', (do
            let cost ← dhcp.min_tlv_cost e.len
            let i6 ← dhcp.MAX_MESSAGE - a.total_cost
            if cost > i6 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, sn, a)
            else
              let i7 ← a.total_cost + cost
              ok (core.result.Result.Ok (), sn, { a with total_cost := i7 })) =
            ok (r, seen', acc') ∧ acc'.total_cost.val ≤ 65507 := by
      intro a sn ha
      rw [hcost, bind_ok, ha, hremc, bind_ok]
      split
      · exact ⟨_, _, _, rfl, by rw [ha]; exact hacc⟩
      · rename_i hng
        have hng' : cost.val ≤ remc.val := by
          have : ¬ (remc.val < cost.val) := fun h => hng ((UScalar.lt_equiv _ _).2 h); omega
        obtain ⟨tot, htot, htotv⟩ := Library.ok_of_spec
          (Usize.add_spec (x := acc.total_cost) (y := cost) (by scalar_tac))
        rw [htot, bind_ok]; exact ⟨_, _, _, rfl, by simp only; omega⟩
    split
    · rename_i hc52
      have hl1 : val.val.length = 1 := by
        simpa [Dhcp.Kind.lengthOk] using length_of_valid_total e.code val .overload (by rw [hc52]; rfl) hroom hv
      rw [slice_idx val 0#usize (by simp; omega), bind_ok, overload_octet_spec, bind_ok]
      split_ifs
      · exact ⟨_, _, _, rfl, hacc⟩
      · exact tail { acc with has_52 := true } _ rfl
    · split
      · rename_i hc53
        have hl1 : val.val.length = 1 := by
          simpa [Dhcp.Kind.lengthOk] using length_of_valid_total e.code val .messageType (by rw [hc53]; rfl) hroom hv
        rw [slice_idx val 0#usize (by simp; omega), bind_ok]
        obtain ⟨o, ho, -⟩ := DhcpDecode.of_spec (val.val[(0#usize).val]'(by simp; omega))
        rw [ho, bind_ok]
        cases o with
        | none => exact ⟨_, _, _, rfl, hacc⟩
        | some mt =>
          simp only [DhcpRead.from_client_eq, bind_ok]
          split_ifs
          · exact ⟨_, _, _, rfl, hacc⟩
          · exact tail { acc with has_53 := true } _ rfl
      · split
        · rename_i hc1
          have hl4 : val.val.length = 4 := by
            simpa [Dhcp.Kind.lengthOk] using length_of_valid_total e.code val .subnetMask (by rw [hc1]; rfl) hroom hv
          obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
          simp only [hw, bind_ok]; exact tail { acc with mask := some w } _ rfl
        · split
          · rename_i hc28
            have hl4 : val.val.length = 4 := by
              simpa [Dhcp.Kind.lengthOk] using length_of_valid_total e.code val .addr (by rw [hc28]; rfl) hroom hv
            obtain ⟨w, hw, -⟩ := be32_spec val 0#usize (by simp; omega)
            simp only [hw, bind_ok]; exact tail { acc with bcast := some w } _ rfl
          · simp only [bind_ok]; exact tail acc _ rfl
  · exact ⟨_, _, _, rfl, hacc⟩

theorem validate_options_loop_total (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hvl : values.val.length ≤ 65507) :
    ∀ (n : Nat) (seen : Array Bool 256#usize) (acc : dhcp.ValidatedOptions) (i : Usize),
      options.val.length - i.val = n → acc.total_cost.val ≤ 65507 →
      ∃ r, dhcp.validate_options_loop fixed options values seen acc i = ok r := by
  intro n
  induction n with
  | zero =>
    intro seen acc i hn hacc
    rw [dhcp.validate_options_loop]
    have hnlt : ¬ (i < Slice.len options) := fun h => by
      have := (UScalar.lt_equiv _ _).1 h; simp at this; omega
    simp only [hnlt, ↓reduceIte]
    split
    · simp only [DhcpDecode.file_spec, DhcpDecode.sname_spec, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rw [legal_broadcast_spec, bind_ok]
          split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | succ k ih =>
    intro seen acc i hn hacc
    rw [dhcp.validate_options_loop]
    have hlt : i < Slice.len options := (UScalar.lt_equiv _ _).2 (by simp; omega)
    have hil : i.val < options.val.length := by omega
    simp only [hlt, ↓reduceIte, slice_idx options i hil, bind_ok]
    obtain ⟨r, seen', acc', hr, hacc'⟩ :=
      validate_one_option_total fixed (options.val[i.val]'hil) values seen acc hvl hacc
    simp only [hr, bind_ok, uncurry_apply_pair]
    cases r with
    | Err e =>
      rw [Library.result_branch_err, bind_ok]; simp only [Library.result_residual_same]
      exact ⟨_, rfl⟩
    | Ok u =>
      rw [Library.result_branch_ok, bind_ok]
      have hmax : options.val.length ≤ Usize.max := options.property
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1, bind_ok]
      exact ih seen' acc' i1 (by simp at hi1v; omega) hacc'

theorem validate_options_total (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry)
    (values : Slice U8) (hvl : values.val.length ≤ 65507) :
    ∃ r, dhcp.validate_options fixed options values = ok r :=
  validate_options_loop_total fixed options values hvl _ _ _ 0#usize rfl (by simp)

end DhcpEncode
