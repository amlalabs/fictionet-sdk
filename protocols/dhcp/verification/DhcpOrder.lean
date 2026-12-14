import DhcpOrder.Normalize

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpOrder

open DhcpOrderInternal

/-! ## Combining `order_reply_options` with `encode_message` -/

private theorem directInsts_codes_eraseDups (es : List dhcp.OptionEntry) (values : Slice U8)
    (hnodup : (es.map (·.code)).Nodup) (p : UInt8 → Bool) :
    (((directInsts es values).map (·.1)).filter p).eraseDups =
      (es.map (fun e => ofW e.code)).filter p := by
  induction es with
  | nil => simp [directInsts]
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hne_rest : ofW e.code ∉ (rest.map (fun x => ofW x.code)) := by
      intro hm; rw [List.mem_map] at hm; obtain ⟨x, hx, heq⟩ := hm
      exact hnodup.1 (List.mem_map.mpr ⟨x, hx, UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using heq)⟩)
    have hchunk_map : (chunksInsts (ofW e.code) (entryBytes e values)).map (·.1) =
        List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact (chunksInsts_codes _ _ _ (List.getElem_mem (by simpa using hi1))).1
    have hlen_pos : 0 < (chunksInsts (ofW e.code) (entryBytes e values)).length :=
      List.length_pos_iff.mpr (chunksInsts_nonempty _ _)
    have hdir_cons : directInsts (e :: rest) values = chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values := rfl
    rw [hdir_cons, List.map_append, List.filter_append, hchunk_map]
    by_cases hp : p (ofW e.code) = true
    · have hfilt_rep : (List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code)).filter p =
          List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code) := by
        rw [List.filter_replicate, hp]; rfl
      rw [hfilt_rep]
      have hrep_cons : List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code) =
          ofW e.code :: List.replicate ((chunksInsts (ofW e.code) (entryBytes e values)).length - 1) (ofW e.code) := by
        cases h : (chunksInsts (ofW e.code) (entryBytes e values)).length with
        | zero => omega
        | succ m => simp [List.replicate_succ]
      rw [hrep_cons, List.cons_append, List.eraseDups_cons]
      have hfilt_rem :
          (List.replicate ((chunksInsts (ofW e.code) (entryBytes e values)).length - 1) (ofW e.code) ++
            ((directInsts rest values).map (·.1)).filter p).filter (fun x => !(x == ofW e.code)) =
          ((directInsts rest values).map (·.1)).filter p := by
        rw [List.filter_append]
        have h1 : (List.replicate ((chunksInsts (ofW e.code) (entryBytes e values)).length - 1) (ofW e.code)).filter
            (fun x => !(x == ofW e.code)) = [] := by
          rw [List.filter_replicate]; simp
        have h2 : (((directInsts rest values).map (·.1)).filter p).filter (fun x => !(x == ofW e.code)) =
            ((directInsts rest values).map (·.1)).filter p := by
          apply List.filter_eq_self.mpr
          intro x hx
          have hx1 := (List.mem_filter.mp hx).1
          rw [List.mem_map] at hx1; obtain ⟨q, hq, rfl⟩ := hx1
          rw [directInsts, List.mem_flatMap] at hq
          obtain ⟨y, hy, hqy⟩ := hq
          rw [(chunksInsts_codes _ _ q hqy).1]
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro heq; exact hne_rest (List.mem_map.mpr ⟨y, hy, heq⟩)
        rw [h1, h2, List.nil_append]
      rw [hfilt_rem, ih hnodup.2]
      simp [hp]
    · have hp_f : p (ofW e.code) = false := Bool.eq_false_iff.mpr hp
      have hfilt_rep : (List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code)).filter p = [] := by
        rw [List.filter_replicate, hp_f]; rfl
      rw [hfilt_rep, List.nil_append, ih hnodup.2]
      simp [hp_f]

private theorem directInsts_findIdx_lt (es : List dhcp.OptionEntry) (values : Slice U8)
    (i1 i3 : Nat) (h1 : i1 < es.length) (h3 : i3 < es.length)
    (hc1 : es[i1].code = 1#u8) (hc3 : es[i3].code = 3#u8) (hlt : i1 < i3)
    (hnodup : (es.map (·.code)).Nodup) :
    (directInsts es values).findIdx (fun p => p.1 == 1) <
      (directInsts es values).findIdx (fun p => p.1 == 3) := by
  induction es generalizing i1 i3 with
  | nil => simp at h1
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hdir_cons : directInsts (e :: rest) values = chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values := rfl
    rw [hdir_cons]
    have hne_c : chunksInsts (ofW e.code) (entryBytes e values) ≠ [] := chunksInsts_nonempty _ _
    cases i1 with
    | zero =>
      have he1 : e.code = 1#u8 := hc1
      have hfirst1 : (chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values).findIdx (fun p => p.1 == 1) = 0 := by
        cases h : chunksInsts (ofW e.code) (entryBytes e values) with
        | nil => exact absurd h hne_c
        | cons q qs =>
          have hq1 : q.1 = 1 := by
            have := (chunksInsts_codes (ofW e.code) (entryBytes e values) q (by rw [h]; exact List.mem_cons_self)).1
            rw [this, he1]; rfl
          simp only [List.cons_append, List.findIdx_cons, hq1, beq_self_eq_true, ↓reduceIte]
      have hno3 : ∀ q ∈ chunksInsts (ofW e.code) (entryBytes e values), (q.1 == 3) = false := by
        intro q hq
        rw [(chunksInsts_codes _ _ q hq).1, he1]; decide
      have hpos3 : 0 < (chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values).findIdx (fun p => p.1 == 3) := by
        cases h : chunksInsts (ofW e.code) (entryBytes e values) with
        | nil => exact absurd h hne_c
        | cons q qs =>
          have hq3 := hno3 q (by rw [h]; exact List.mem_cons_self)
          simp only [List.cons_append, List.findIdx_cons, hq3, Bool.false_eq_true, ↓reduceIte]
          omega
      omega
    | succ j1 =>
      cases i3 with
      | zero => omega
      | succ j3 =>
        have he_ne1 : e.code ≠ 1#u8 := fun he => hnodup.1 (List.mem_map.mpr ⟨rest[j1]'(by simp at h1; omega),
          List.getElem_mem _, by simpa [he] using hc1⟩)
        have he_ne3 : e.code ≠ 3#u8 := fun he => hnodup.1 (List.mem_map.mpr ⟨rest[j3]'(by simp at h3; omega),
          List.getElem_mem _, by simpa [he] using hc3⟩)
        have hfind_app : ∀ (c : UInt8) (xs ys : List (UInt8 × Dhcp.Bytes)),
            (∀ q ∈ xs, (q.1 == c) = false) → (xs ++ ys).findIdx (fun p => p.1 == c) = xs.length + ys.findIdx (fun p => p.1 == c) := by
          intro c xs ys hno
          induction xs with
          | nil => simp
          | cons q qs ihq =>
            have hq := hno q List.mem_cons_self
            simp only [List.cons_append, List.findIdx_cons, hq, Bool.false_eq_true, ↓reduceIte,
              ihq (fun r hr => hno r (List.mem_cons_of_mem _ hr)), List.length_cons]
            omega
        rw [hfind_app 1 _ _ (fun q hq => by
            rw [beq_eq_false_iff_ne, (chunksInsts_codes _ _ q hq).1]
            exact fun h => he_ne1 ((ofW_eq _ _).mp h)),
          hfind_app 3 _ _ (fun q hq => by
            rw [beq_eq_false_iff_ne, (chunksInsts_codes _ _ q hq).1]
            exact fun h => he_ne3 ((ofW_eq _ _).mp h))]
        have hrec := ih j1 j3 (by simp at h1; omega) (by simp at h3; omega) hc1 hc3 (by omega) hnodup.2
        omega

/-- Encoding options ordered by `order_reply_options` with `encode_message` (when
`fixed.overload = .None`) satisfies `Dhcp.InRequestedOrder`, `Dhcp.ServerBytesMust`,
`Dhcp.ServerOrderMust`, and `Dhcp.ReplyOk`. -/
theorem reply_encode_sound
    (s : Dhcp.ServerSend)
    (fixed : dhcp.Fixed) (sname file prl : Slice U8)
    (options options' : Slice dhcp.OptionEntry) (values out out' : Slice U8) (len : Usize)
    (hov : fixed.overload = .None)
    (hord : dhcp.order_reply_options prl options = ok options')
    (henc : dhcp.encode_message fixed sname file options' values out = ok (.Ok len, out'))
    (hprl : s.req.prl = some (wire prl))
    (hsize : match s.req.u16Opt 57 with
      | some n => min out.val.length 65507 + Dhcp.ipUdpHeaders ≤ n.toNat
      | none => min out.val.length 65507 + Dhcp.ipUdpHeaders ≤ 576) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    Dhcp.Conforms b m ∧
    Dhcp.InRequestedOrder (Dhcp.normalizePrl (wire prl)) b ∧
    Dhcp.ServerBytesMust s b ∧
    Dhcp.ServerOrderMust s m b ∧
    Dhcp.ReplyOk s m b := by
  intro b m
  obtain ⟨hl, h240, hlim, hval', hconf', -, -, -, hdir⟩ :=
    encode_message_sound fixed sname file options' values out out' len henc
  obtain ⟨rd, hrd, hmsg', hinsts', -, -, -⟩ := hdir hov
  -- Wait: we know `options'` has Nodup codes (from `hval'.nodup`), and `order_reply_options` preserves permutation!
  -- First show `options.val.map (·.code)` is also `Nodup` from `order_reply_options` always producing a permutation:
  have hperm_raw : options'.val.Perm options.val := by
    unfold dhcp.order_reply_options at hord
    rw [order_loop0_spec prl prl.val.length false false 0#usize (by simp) (by simp), bind_ok₂] at hord
    obtain ⟨o1, ho1, ho1v⟩ := loop1_exec prl _ _ prl.val.length options
      (Array.repeat 256#usize false) 0#usize 0#usize (by simp) (by simp) (by simp)
    rw [ho1, bind_ok] at hord
    have hfold_perm : ∀ (cs : List U8) (l : List dhcp.OptionEntry) (dst : Nat),
        dst ≤ l.length → (cs.foldl (fun st c => emitCode st.1 st.2 c) (l, dst)).1.Perm l := by
      intro cs
      induction cs with
      | nil => intro l dst _; exact List.Perm.refl _
      | cons c rest ih =>
        intro l dst hd
        simp only [List.foldl_cons]
        have hstep : emitCode l dst c =
            match (l.drop dst).findIdx? (fun e => e.code == c) with
            | none => (l, dst)
            | some rel => if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1) else (l, dst) := rfl
        rw [hstep]
        cases hf : (l.drop dst).findIdx? (fun e => e.code == c) with
        | none => exact ih l dst hd
        | some rel =>
          by_cases hlt : dst + rel < l.length
          · simp only [hlt, ↓reduceDIte]
            have hp1 := moveTo_perm l dst (dst + rel) (by omega) hlt
            have hl1 := moveTo_length l dst (dst + rel) (by omega) hlt
            exact (ih _ (dst + 1) (by omega)).trans hp1
          · simp only [hlt, ↓reduceDIte]
            exact ih l dst hd
    have hp1 : o1.val.Perm options.val := by rw [ho1v]; exact hfold_perm _ _ 0 (Nat.zero_le _)
    obtain ⟨idx1, hidx1, -, hle1, -, -⟩ := find_option_spec o1 0#usize 1#u8 (by simp)
    obtain ⟨idx3, hidx3, -, hle3, -, -⟩ := find_option_spec o1 0#usize 3#u8 (by simp)
    rw [hidx1, bind_ok, hidx3, bind_ok] at hord
    by_cases hsw : ((idx1 < Slice.len o1) && (idx3 < Slice.len o1)) && (idx3 < idx1)
    · have hlt1 : idx1.val < o1.val.length := by
        have h1 := (Bool.and_eq_true _ _).mp hsw; exact decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h1.1).1
      have h31 : idx3.val < idx1.val := by
        have h1 := (Bool.and_eq_true _ _).mp hsw; exact decide_eq_true_eq.mp h1.2
      simp only [hsw, ↓reduceIte] at hord
      obtain ⟨o2, ho2, ho2v⟩ := move_option_to_spec o1 idx3 idx1 (by omega) hlt1
      rw [ho2, Result.ok.injEq] at hord; subst hord
      exact (ho2v ▸ moveTo_perm o1.val idx3.val idx1.val (by omega) hlt1).trans hp1
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hord
      subst hord; exact hp1
  have hnodup : (options.val.map (·.code)).Nodup := (hperm_raw.map (·.code)).nodup_iff.mp hval'.nodup
  obtain ⟨o_sp, ho_sp, hperm, hfilt_eq, h13_ord⟩ := order_reply_options_spec prl options hnodup
  rw [hord, Result.ok.injEq] at ho_sp; subst ho_sp
  -- targetMessage is invariant under permutations of Nodup options!
  have hm_eq : targetMessage fixed sname file options' values = m := by
    simp only [m, targetMessage]
    congr 1
    funext c
    cases hf1 : options'.val.find? (fun e => ofW e.code == c) with
    | none =>
      have hf2 : options.val.find? (fun e => ofW e.code == c) = none := by
        rw [List.find?_eq_none] at hf1 ⊢
        intro e he; exact hf1 e (hperm.symm.subset he)
      rw [hf2]
    | some e1 =>
      rw [List.find?_eq_some_iff_getElem] at hf1
      obtain ⟨hc1, j1, hj1, rfl, -⟩ := hf1
      have hmem : options'.val[j1]'hj1 ∈ options.val := hperm.subset (List.getElem_mem hj1)
      obtain ⟨j2, hj2, heq2⟩ := List.getElem_of_mem hmem
      have hf2 : options.val.find? (fun e => ofW e.code == c) = some (options.val[j2]'hj2) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by rw [heq2]; exact hc1, j2, hj2, rfl, fun k hk => ?_⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hck
        have hceq : options.val[k].code = options.val[j2].code :=
          UScalar.eq_of_val_eq (by
            have h1 : ofW options.val[k].code = ofW options.val[j2].code := by
              rw [hck, heq2]; exact (beq_iff_eq.mp hc1).symm
            simpa [ofW, UInt8.ext_iff] using h1)
        rw [List.nodup_iff_injective_getElem] at hnodup
        have hinj := @hnodup ⟨k, by simp; omega⟩ ⟨j2, by simp; omega⟩ (by simpa using hceq)
        simp at hinj; omega
      rw [hf2, heq2]
  have hconf : Dhcp.Conforms b m := hm_eq ▸ hconf'
  have hnorm_nd : (Dhcp.normalizePrl (wire prl)).Nodup := normalizePrl_nodup (wire prl)
  have hinreq : Dhcp.InRequestedOrder (Dhcp.normalizePrl (wire prl)) b := by
    intro rd1 hrd1
    rw [hrd, Except.ok.injEq] at hrd1; subst hrd1
    dsimp only
    rw [hinsts', directInsts_codes_eraseDups options'.val values hval'.nodup, hfilt_eq]
    rw [eraseDups_of_nodup (hnorm_nd.filter _)]
    apply List.filter_congr
    intro c hc
    rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_filter]
    exact ⟨fun hm => ⟨hc, List.elem_iff.mpr hm⟩, fun h => List.elem_iff.mp h.2⟩
  have hbytes_must : Dhcp.ServerBytesMust s b := by
    refine ⟨?_, ?_⟩
    · intro rd1 hrd1 hh1 hh3
      rw [hrd, Except.ok.injEq] at hrd1; subst hrd1
      rw [hmsg'] at hh1 hh3
      unfold Dhcp.Message.has at hh1 hh3
      simp only [targetMessage, Option.isSome_map] at hh1 hh3
      obtain ⟨e1, hf1⟩ := Option.isSome_iff_exists.mp hh1
      obtain ⟨e3, hf3⟩ := Option.isSome_iff_exists.mp hh3
      rw [List.find?_eq_some_iff_getElem] at hf1 hf3
      obtain ⟨hc1b, i1, hi1, rfl, -⟩ := hf1
      obtain ⟨hc3b, i3, hi3, rfl, -⟩ := hf3
      have hc1 : options'.val[i1].code = 1#u8 := (ofW_eq _ _).mp (beq_iff_eq.mp hc1b)
      have hc3 : options'.val[i3].code = 3#u8 := (ofW_eq _ _).mp (beq_iff_eq.mp hc3b)
      rw [hinsts']
      exact directInsts_findIdx_lt options'.val values i1 i3 hi1 hi3 hc1 hc3
        (h13_ord i1 i3 hi1 hi3 hc1 hc3) hval'.nodup
    · have hblen : b.length = len.val := by
        simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
      rw [hblen]
      cases h57 : s.req.u16Opt 57 with
      | none => rw [h57] at hsize; omega
      | some n => rw [h57] at hsize; omega
  have hord_must : Dhcp.ServerOrderMust s m b := by
    intro l hl hnot
    rw [hprl, Option.some.injEq] at hl; subst hl
    exact absurd hinreq hnot
  exact ⟨hconf, hinreq, hbytes_must, hord_must, ⟨hconf, hbytes_must, hord_must⟩⟩

end DhcpOrder

