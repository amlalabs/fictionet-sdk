import DhcpEncodeAlloc

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

private theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

private theorem bind_eq_ok₂ {α β γ : Type} {x : Result (α × β)} {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  obtain ⟨⟨a, b⟩, hx, hf⟩ := bind_eq_ok (x := x) (f := fun p => f p.1 p.2) h
  exact ⟨a, b, hx, hf⟩

private theorem bind_eq_ok₃ {α β γ δ : Type} {x : Result (α × β × γ)} {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  obtain ⟨⟨a, b, c⟩, hx, hf⟩ := bind_eq_ok (x := x) (f := fun p => f p.1 p.2.1 p.2.2) h
  exact ⟨a, b, c, hx, hf⟩

private theorem bind_eq_ok₄ {α β γ δ ε : Type} {x : Result (α × β × γ × δ)} {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  obtain ⟨⟨a, b, c, d⟩, hx, hf⟩ := bind_eq_ok (x := x) (f := fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) h
  exact ⟨a, b, c, d, hx, hf⟩

/-! ## Soundness of `encode_message_padded` and `encode_message` -/

/-- Helper: zero-padding `[len .. min_len)` preserves `[0 .. len)` and extends the
options area's trailing zero-pad list cleanly. -/
private theorem pad_tail_spec (out : Slice U8) (len min_len : Usize)
    (hlen : 240 ≤ len.val) (hml : min_len.val ≤ out.val.length) :
    ∃ rlen out',
      (if min_len > len then do
          let (s, back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) out { start := len, «end» := min_len }
          let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
          ok ((core.result.Result.Ok min_len : core.result.Result Usize dhcp.EncodeError), back s1)
       else ok ((core.result.Result.Ok len : core.result.Result Usize dhcp.EncodeError), out)) =
        ok ((core.result.Result.Ok rlen : core.result.Result Usize dhcp.EncodeError), out') ∧
      rlen.val = max len.val min_len.val ∧
      out'.val.length = out.val.length ∧
      out'.val.take len.val = out.val.take len.val ∧
      (out'.val.slice 240 rlen.val).map ofW =
        (out.val.slice 240 len.val).map ofW ++ List.replicate (rlen.val - len.val) 0 := by
  by_cases hgt : min_len > len
  · have hlt : len.val < min_len.val := hgt
    obtain ⟨s, back, hmut, hsv, hback⟩ := DhcpValues.range_index_mut out len min_len (by omega) hml
    obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
    have hslen : s.val.length = min_len.val - len.val := by
      rw [hsv, DhcpValues.slice_length _ _ _ hml]
    set out' := back s1
    have ho'v : out'.val = out.val.take len.val ++ List.replicate (min_len.val - len.val) 0#u8 ++ out.val.drop min_len.val := by
      have h1 := hback s1; rw [hs1v, hslen] at h1
      rw [h1, setSlice_eq_append _ _ len.val (by simp; omega)]
      have : len.val + (min_len.val - len.val) = min_len.val := by omega
      simp [this]
    have hl' : out'.val.length = out.val.length := by rw [ho'v]; simp; omega
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut
    refine ⟨min_len, out', by simp [hgt, hmut, hs1, out'], by omega, hl', ?_, ?_⟩
    · rw [ho'v, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
      simp
    · have hsplit : out'.val.slice 240 min_len.val =
          out'.val.slice 240 len.val ++ out'.val.slice len.val min_len.val := by
        apply List.ext_getElem
        · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
            DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
        · intro j hj1 hj2
          rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
          by_cases hj : j < len.val - 240
          · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
            simp [List.slice]
          · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
            simp only [List.slice, List.getElem_take, List.getElem_drop]
            have hidx : 240 + j = len.val + (j - (out'.val.slice 240 len.val).length) := by
              rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
            simp only [hidx]; rfl
      have hpre : out'.val.slice 240 len.val = out.val.slice 240 len.val := by
        apply slice_eq_of_getElem _ _ 240 len.val (by omega) (by omega)
        intro j hj1 hj2
        simp only [ho'v, List.append_assoc]
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      have hmid : out'.val.slice len.val min_len.val = List.replicate (min_len.val - len.val) 0#u8 := by
        rw [ho'v]
        have hm := slice_append_mid (out.val.take len.val) (List.replicate (min_len.val - len.val) 0#u8) (out.val.drop min_len.val)
        simpa [Nat.min_eq_left (by omega : len.val ≤ out.val.length),
          (by omega : len.val + (min_len.val - len.val) = min_len.val)] using hm
      rw [hsplit, List.map_append, hpre, hmid, List.map_replicate]; rfl
  · have hle : min_len.val ≤ len.val := by
      have : ¬ len.val < min_len.val := hgt; omega
    refine ⟨len, out, by simp [hgt], by omega, rfl, rfl, by simp⟩

/-- Helper: preserving `HeaderWritten` across modifications that only touch indices `≥ 240`
or overloaded `file`/`sname` regions. -/
private theorem headerWritten_of_preserved (fixed : dhcp.Fixed) (sname file : Slice U8)
    (l1 l2 : List U8) (hh : HeaderWritten fixed sname file l1) (hlen : l2.length = l1.length)
    (hpres : ∀ j (hj : j < l1.length),
      j < 44 ∨ (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf fixed.overload) = false) ∨
      (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf fixed.overload) = false) ∨
      (236 ≤ j ∧ j < 240) → l2[j]'(by omega) = l1[j]'hj) :
    HeaderWritten fixed sname file l2 := by
  have hl1 := hh.len
  have hlt44 : ∀ j (hj : j < 44), l2[j]'(by omega) = l1[j]'(by omega) :=
    fun j hj => hpres j (by omega) (Or.inl hj)
  have hw16_eq : ∀ pos, pos + 2 ≤ 44 → w16 l2 pos = w16 l1 pos := by
    intro pos hp; unfold w16
    rw [getD_eq l2 pos (by omega), getD_eq l2 (pos + 1) (by omega),
      getD_eq l1 pos (by omega), getD_eq l1 (pos + 1) (by omega),
      hlt44 pos (by omega), hlt44 (pos + 1) (by omega)]
  have hw32_eq : ∀ pos, pos + 4 ≤ 44 → w32 l2 pos = w32 l1 pos := by
    intro pos hp; unfold w32
    rw [hw16_eq pos (by omega), hw16_eq (pos + 2) (by omega)]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getD_eq l2 0 (by omega), hlt44 0 (by omega), ← getD_eq l1 0 (by omega)]; exact hh.hdr.op
    · rw [getD_eq l2 1 (by omega), hlt44 1 (by omega), ← getD_eq l1 1 (by omega)]; exact hh.hdr.htype
    · rw [getD_eq l2 2 (by omega), hlt44 2 (by omega), ← getD_eq l1 2 (by omega)]; exact hh.hdr.hlen
    · rw [getD_eq l2 3 (by omega), hlt44 3 (by omega), ← getD_eq l1 3 (by omega)]; exact hh.hdr.hops
    · rw [hw32_eq 4 (by omega)]; exact hh.hdr.xid
    · rw [hw16_eq 8 (by omega)]; exact hh.hdr.secs
    · rw [hw16_eq 10 (by omega)]; exact hh.hdr.flags
    · rw [hw32_eq 12 (by omega)]; exact hh.hdr.ciaddr
    · rw [hw32_eq 16 (by omega)]; exact hh.hdr.yiaddr
    · rw [hw32_eq 20 (by omega)]; exact hh.hdr.siaddr
    · rw [hw32_eq 24 (by omega)]; exact hh.hdr.giaddr
  · rw [← hh.chaddr]
    exact slice_eq_of_getElem l2 l1 28 44 (by omega) (by omega) (fun j _ hj2 => hlt44 j hj2)
  · intro hov
    have hsf : Dhcp.usesSname (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [← hh.sname_text hov]
    exact slice_eq_of_getElem l2 l1 44 108 (by omega) (by omega)
      (fun j hj1 hj2 => hpres j (by omega) (Or.inr (Or.inl ⟨hj1, hj2, hsf⟩)))
  · intro hov
    have hff : Dhcp.usesFile (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [← hh.file_text hov]
    exact slice_eq_of_getElem l2 l1 108 236 (by omega) (by omega)
      (fun j hj1 hj2 => hpres j (by omega) (Or.inr (Or.inr (Or.inl ⟨hj1, hj2, hff⟩))))
  · rw [← hh.cookie]
    exact slice_eq_of_getElem l2 l1 236 240 (by omega) (by omega)
      (fun j hj1 hj2 => hpres j (by omega) (Or.inr (Or.inr (Or.inr ⟨hj1, hj2⟩))))

/-- No conforming encoding of a message can hold an option of length `> 255` in at most
one TLV instance (since every TLV length octet is `≤ 255`). -/
private theorem hasPrefix_eq_decide (n : Nat) (xs : List UInt8) :
    Dhcp.hasPrefix n xs = decide (n ≤ xs.length) := by
  simp only [Dhcp.hasPrefix, List.length_take]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  omega

theorem scan_inst_len_le_255 (b : Dhcp.Bytes) :
    ∀ p ∈ (Dhcp.scan b).insts, p.2.length ≤ 255 := by
  induction b using Dhcp.scan.induct with
  | case1 => simp [scan_nil]
  | case2 rest ih => rw [scan_pad]; exact ih
  | case3 rest => rw [scan_end]; simp
  | case4 c h0 h255 => rw [scan_cut c h0 h255]; simp
  | case5 c h0 h255 l rest hpre ih =>
    have hle : l.toNat ≤ rest.length := by
      rw [hasPrefix_eq_decide, decide_eq_true_eq] at hpre; exact hpre
    rw [scan_option c l rest h0 h255]
    simp only [hle, ↓reduceIte]
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.length_take]
      have := l.toNat_lt; omega
    · exact ih p hp
  | case6 c h0 h255 l rest hpre =>
    have hlt : ¬ l.toNat ≤ rest.length := by
      rw [hasPrefix_eq_decide, decide_eq_true_eq] at hpre; exact hpre
    rw [scan_option c l rest h0 h255]
    simp [hlt]

theorem decode_instances_and_opts (b : Dhcp.Bytes) (rd : Dhcp.Reading)
    (hdec : Dhcp.decode b = .ok rd) :
    (∀ p ∈ rd.instances, p.2.length ≤ 255) ∧ rd.msg.opts = Dhcp.collect rd.instances := by
  by_cases h1 : b.length < Dhcp.optionsOffset + 4
  · rw [decode_tooShort b h1] at hdec; cases hdec
  by_cases h2 : 65507 < b.length
  · rw [decode_tooLong b h1 h2] at hdec; cases hdec
  by_cases hop : OpOk b
  swap
  · rw [decode_badOp b h1 h2 hop] at hdec; cases hdec
  by_cases hh : 16 < (Dhcp.byteAt b 2).toNat
  · rw [decode_badHlen b h1 h2 hop hh] at hdec; cases hdec
  by_cases hc : Dhcp.slice b Dhcp.optionsOffset 4 = Dhcp.cookie
  swap
  · rw [decode_badCookie b h1 h2 hop hh hc] at hdec; cases hdec
  have hf : FixedOk b := ⟨h1, h2, hop, hh, hc⟩
  by_cases hst : (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).stop = .overrun
  · rw [decode_optionsOverrun b hf hst] at hdec; cases hdec
  cases hov : Dhcp.overloadOf (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).insts with
  | error e => rw [decode_badOverload b hf hst ⟨e, hov⟩] at hdec; cases hdec
  | ok ov =>
    have hoo : OptionsOk b ov := ⟨hst, hov⟩
    have hf_ok : Dhcp.usesFile ov = true → (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).stop ≠ .overrun := by
      intro hu hfo
      have he : Dhcp.scanOverloaded .file .fileOverrun (Dhcp.slice b Dhcp.fileOffset 128) = .error .fileOverrun := by
        simp [Dhcp.scanOverloaded, hfo]
      rw [decode_fileOverrun b hf ov hoo _ hu he] at hdec; cases hdec
    obtain ⟨fs, hfs⟩ := fileIs_of b ov hf_ok
    have hs_ok : Dhcp.usesSname ov = true → (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).stop ≠ .overrun := by
      intro hu hso
      have he : Dhcp.scanOverloaded .sname .snameOverrun (Dhcp.slice b Dhcp.snameOffset 64) = .error .snameOverrun := by
        simp [Dhcp.scanOverloaded, hso]
      rw [decode_snameOverrun b hf ov hoo fs hfs _ hu he] at hdec; cases hdec
    obtain ⟨ss, hss⟩ := snameIs_of b ov hs_ok
    have ha : AreasOk b ov fs ss := ⟨hoo, hfs, hss⟩
    cases h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) with
    | true => rw [decode_outside b hf ov fs ss ha h52] at hdec; cases hdec
    | false =>
      cases h53 : Dhcp.collect (instsOf b fs ss) 53 with
      | none => rw [decode_noType b hf ov fs ss ha h52 h53] at hdec; cases hdec
      | some v =>
        by_cases hmt : ∃ t, Dhcp.Kind.messageType.decode v = some (.messageType t)
        · obtain ⟨t, ht⟩ := hmt
          have hfs_insts : ∀ p ∈ fs.insts, p.2.length ≤ 255 := by
            unfold FileIs at hfs
            split at hfs
            · unfold Dhcp.scanOverloaded at hfs
              cases hstf : (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).stop with
              | overrun => simp [hstf] at hfs
              | unterminated =>
                simp only [hstf, Except.ok.injEq] at hfs; subst hfs
                exact scan_inst_len_le_255 _
              | ended rest =>
                simp only [hstf, Except.ok.injEq] at hfs; subst hfs
                exact scan_inst_len_le_255 _
            · rw [hfs]; simp
          have hss_insts : ∀ p ∈ ss.insts, p.2.length ≤ 255 := by
            unfold SnameIs at hss
            split at hss
            · unfold Dhcp.scanOverloaded at hss
              cases hsts : (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).stop with
              | overrun => simp [hsts] at hss
              | unterminated =>
                simp only [hsts, Except.ok.injEq] at hss; subst hss
                exact scan_inst_len_le_255 _
              | ended rest =>
                simp only [hsts, Except.ok.injEq] at hss; subst hss
                exact scan_inst_len_le_255 _
            · rw [hss]; simp
          have hrd_eq : rd.instances = instsOf b fs ss ∧ rd.msg.opts = Dhcp.collect (instsOf b fs ss) := by
            unfold Dhcp.decode at hdec
            simp only [hf.long, hf.short, ↓reduceIte] at hdec
            unfold FileIs at hfs; unfold SnameIs at hss; unfold instsOf at h53 ⊢
            by_cases hfu : Dhcp.usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
            by_cases hsu : Dhcp.usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
            (try rw [hfs] at h52 h53 ⊢) <;> (try rw [hss] at h52 h53 ⊢) <;>
            rcases hf.op with hop | hop <;>
              simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] at hdec <;>
              cases hst' : (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).stop with
              | overrun => exact absurd hst' hst
              | unterminated =>
                simp only [hst', hov, hfu, hsu, ↓reduceIte, ok_bind, hfs, hss, h52,
                  Bool.false_eq_true, h53, ht] at hdec
                injection hdec with hdec
                subst hdec; exact ⟨rfl, rfl⟩
              | ended rest =>
                simp only [hst', hov, hfu, hsu, ↓reduceIte, ok_bind, hfs, hss, h52,
                  Bool.false_eq_true, h53, ht] at hdec
                injection hdec with hdec
                subst hdec; exact ⟨rfl, rfl⟩
          refine ⟨?_, by rw [hrd_eq.1, hrd_eq.2]⟩
          rw [hrd_eq.1]; unfold instsOf
          intro p hp
          rcases List.mem_append.mp hp with hp' | hps
          · rcases List.mem_append.mp hp' with hpo | hpf
            · exact scan_inst_len_le_255 _ p hpo
            · exact hfs_insts p hpf
          · exact hss_insts p hps
        · push Not at hmt
          rw [decode_badType b hf ov fs ss ha h52 v h53 hmt] at hdec; cases hdec

theorem not_whole_of_len_gt_255 (b' : Dhcp.Bytes) (rd' : Dhcp.Reading) (c : UInt8) (v : Dhcp.Bytes)
    (hdec : Dhcp.decode b' = .ok rd') (hopt : rd'.msg.opts c = some v) (hgt : 255 < v.length) :
    ¬ (rd'.instances.filter (fun p => p.1 == c)).length ≤ 1 := by
  obtain ⟨hall, hopts⟩ := decode_instances_and_opts b' rd' hdec
  rw [hopts, collect_eq] at hopt
  intro hle
  cases hf : rd'.instances.filter (fun p => p.1 == c) with
  | nil => simp [hf, joinAll] at hopt
  | cons p rest =>
    cases rest with
    | cons _ _ => rw [hf] at hle; simp at hle
    | nil =>
      simp only [hf, List.map_cons, List.map_nil, joinAll, joinO_none_right, Option.some.injEq] at hopt
      have hp_mem : p ∈ rd'.instances := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
      have hplen := hall p hp_mem
      rw [hopt] at hplen; omega

theorem direct_path_whole_and_should
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (b : Dhcp.Bytes) (rd : Dhcp.Reading) (limit : Nat) (peerSplits : Bool)
    (hdec : Dhcp.decode b = .ok rd)
    (hmsg : rd.msg = targetMessage fixed sname file options values)
    (hinsts : rd.instances = directInsts options.val values)
    (hnodup : (options.val.map (·.code)).Nodup)
    (hpads : Dhcp.PadsAfterEnd b) :
    (∀ c : UInt8, (∀ v, rd.msg.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
    Dhcp.SplitsOnlyForced (Dhcp.EncodeOk limit rd.msg) peerSplits b ∧
    (Dhcp.TextNulFree rd.msg → Dhcp.EncodingShould peerSplits limit b) := by
  have hfilt_len : ∀ c : UInt8,
      (rd.instances.filter (fun p => p.1 == c)).length =
        match options.val.find? (fun e => ofW e.code == c) with
        | none => 0
        | some e => (chunksInsts (ofW e.code) (entryBytes e values)).length := by
    intro c
    rw [hinsts]
    generalize options.val = es at hnodup ⊢
    induction es with
    | nil => simp [directInsts]
    | cons e rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [directInsts, List.flatMap_cons, List.filter_append, List.length_append]
      by_cases h : ofW e.code = c
      · have hfilt_e : (chunksInsts (ofW e.code) (entryBytes e values)).filter (fun p => p.1 == c) =
            chunksInsts (ofW e.code) (entryBytes e values) := by
          apply List.filter_eq_self.mpr
          intro p hp; simp [(chunksInsts_codes _ _ p hp).1, h]
        have hfind_none : rest.find? (fun x => ofW x.code == c) = none := by
          rw [List.find?_eq_none]
          intro x hx
          simp only [beq_iff_eq]
          intro heq
          have hceq : x.code = e.code := (ofW_eq _ _).mp (heq.trans h.symm)
          exact hnodup.1 (List.mem_map.mpr ⟨x, hx, hceq⟩)
        have hih := ih hnodup.2
        rw [hfind_none] at hih
        rw [hfilt_e]
        simpa [directInsts, h] using hih
      · have hfilt_e : (chunksInsts (ofW e.code) (entryBytes e values)).filter (fun p => p.1 == c) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro p hp
          simp only [beq_iff_eq, (chunksInsts_codes _ _ p hp).1]
          exact h
        have hbeq : (ofW e.code == c) = false := beq_eq_false_iff_ne.mpr h
        rw [hfilt_e]
        simpa [directInsts, hbeq] using ih hnodup.2
  have hgt_of_split : ∀ c, 1 < (rd.instances.filter (fun p => p.1 == c)).length →
      ∃ v, rd.msg.opts c = some v ∧ 255 < v.length := by
    intro c hgt
    rw [hfilt_len c] at hgt
    cases hf : options.val.find? (fun e => ofW e.code == c) with
    | none => rw [hf] at hgt; simp at hgt
    | some e =>
      rw [hf] at hgt
      dsimp only at hgt
      refine ⟨entryBytes e values, by rw [hmsg]; simp [targetMessage, hf], ?_⟩
      by_contra hle; push Not at hle
      rw [chunksInsts_short _ _ hle] at hgt; simp at hgt
  refine ⟨?_, ?_, ?_⟩
  · -- Whole for every option with len ≤ 255
    intro c hle rd' hdec'
    rw [hdec, Except.ok.injEq] at hdec'; subst hdec'
    rw [hfilt_len c]
    cases hf : options.val.find? (fun e => ofW e.code == c) with
    | none => simp
    | some e =>
      dsimp only
      have hv : rd.msg.opts c = some (entryBytes e values) := by rw [hmsg]; simp [targetMessage, hf]
      have hlen := hle _ hv
      rw [chunksInsts_short _ _ hlen]; simp
  · -- SplitsOnlyForced
    intro _ c hnotwhole ⟨b', ⟨⟨rd', hdec', hmsg', _⟩, _⟩, hwb', _⟩
    have hgt : 1 < (rd.instances.filter (fun p => p.1 == c)).length := by
      by_contra hle; push Not at hle
      apply hnotwhole; intro rd1 hdec1
      rw [hdec, Except.ok.injEq] at hdec1; subst hdec1; exact hle
    obtain ⟨v, hv, hv255⟩ := hgt_of_split c hgt
    exact not_whole_of_len_gt_255 b' rd' c v hdec' (hmsg' ▸ hv) hv255 (hwb' rd' hdec')
  · -- EncodingShould
    intro hnul
    refine ⟨hpads, fun rd1 hdec1 => ?_⟩
    rw [hdec, Except.ok.injEq] at hdec1; subst hdec1
    refine ⟨hnul, fun c hgt _ ⟨b', rd', _, hdec', hmsg', _, hle'⟩ => ?_⟩
    obtain ⟨v, hv, hv255⟩ := hgt_of_split c hgt
    exact not_whole_of_len_gt_255 b' rd' c v hdec' (hmsg' ▸ hv) hv255 hle'

/-- Helper: `pack_overload` only sets `alloc_f` to non-zero when `f_cap ≥ 2`, and `alloc_s` to
non-zero when `s_cap ≥ 2`. We prove this purely structurally on `pack_overload` / `try_pack_with_skip`
so soundness of `encode_message_padded` does not need DP optimality! -/
private theorem relax_preserves_cap (table : Array U8 32768#usize) (idx : Usize) (val : U8)
    (h : idx.val < 32768) :
    ∃ t', dhcp.relax table idx val = ok t' := by
  unfold dhcp.relax
  rw [array_idx table idx (by simp; omega), bind_ok]
  split
  · obtain ⟨t', ht', -⟩ := array_update_ok table idx val (by simp; omega)
    exact ⟨t', ht'⟩
  · exact ⟨table, rfl⟩

private theorem greedy_fill_zero_cap (options : Slice dhcp.OptionEntry) :
    ∀ k (rem_f rem_s : Usize) (af as_ af' as_' : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      dhcp.greedy_fill_loop options rem_f rem_s af as_ i = ok (af', as_') →
      (rem_f.val < 2 → af' = af) ∧ (rem_s.val < 2 → as_' = as_) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s af as_ af' as_' i hk hi h
    rw [dhcp.greedy_fill_loop] at h
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro rem_f rem_s af as_ af' as_' i hk hi h
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.greedy_fill_loop] at h
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at h
    set oe := options.val[i.val]'hlt
    obtain ⟨rem_f1, rem_s1, af1, as1, hst, h⟩ := bind_eq_ok₄ h
    have hstep : (rem_f.val < 2 → rem_f1 = rem_f ∧ af1 = af) ∧
        (rem_s.val < 2 → rem_s1 = rem_s ∧ as1 = as_) := by
      cases h52 : (oe.code != 52#u8) with
      | true =>
        simp only [h52, ↓reduceIte] at hst
        obtain ⟨i2, -, hst⟩ := bind_eq_ok hst
        simp only [lift, bind_ok] at hst
        obtain ⟨i3, -, hst⟩ := bind_eq_ok hst
        set af_u : Usize := UScalar.cast .Usize i2
        set as_u : Usize := UScalar.cast .Usize i3
        obtain ⟨i4, hi4, _⟩ := area_cap_spec af_u
        obtain ⟨i5, hi5, _⟩ := area_cap_spec as_u
        rw [hi4, bind_ok, hi5, bind_ok] at hst
        obtain ⟨used, -, hst⟩ := bind_eq_ok hst
        obtain ⟨rem_f2, af2, rem_l1, moved_empty, hfs, hst⟩ := bind_eq_ok₄ hst
        obtain ⟨rem_s2, as2, hss, hst⟩ := bind_eq_ok₂ hst
        rw [Result.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
        constructor
        · intro hlt2
          have hge : ¬ (rem_f >= 2#usize) := by change ¬ (2 ≤ rem_f.val); omega
          simp only [hge, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Result.ok.injEq, Prod.mk.injEq] at hfs
          exact ⟨hfs.1.symm, hfs.2.1.symm⟩
        · intro hlt2
          have hge : ¬ (rem_s >= 2#usize) := by change ¬ (2 ≤ rem_s.val); omega
          simp only [hge, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Result.ok.injEq, Prod.mk.injEq] at hss
          exact ⟨hss.1.symm, hss.2.symm⟩
      | false =>
        simp only [h52, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok] at h
    have hrec := ih rem_f1 rem_s1 af1 as1 af' as_' i2 (by omega) (by omega) h
    exact ⟨fun hlt2 => by obtain ⟨rfl, rfl⟩ := hstep.1 hlt2; exact hrec.1 hlt2,
      fun hlt2 => by obtain ⟨rfl, rfl⟩ := hstep.2 hlt2; exact hrec.2 hlt2⟩

private theorem expand_long_zero_cap (options : Slice dhcp.OptionEntry) :
    ∀ k (rem_f rem_s rem_f' rem_s' : Usize) (af as_ af' as_' : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      dhcp.expand_long_loop options rem_f rem_s af as_ i = ok (rem_f', rem_s', af', as_') →
      (rem_f.val = 0 → rem_f'.val = 0 ∧ af' = af) ∧ (rem_s.val = 0 → rem_s'.val = 0 ∧ as_' = as_) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s rem_f' rem_s' af as_ af' as_' i hk hi h
    rw [dhcp.expand_long_loop] at h
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun hz => ⟨hz, rfl⟩, fun hz => ⟨hz, rfl⟩⟩
  | succ k ih =>
    intro rem_f rem_s rem_f' rem_s' af as_ af' as_' i hk hi h
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.expand_long_loop] at h
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at h
    set oe := options.val[i.val]'hlt
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    by_cases hgt : oe.len > 255#usize
    · simp only [hgt, ↓reduceIte] at h
      obtain ⟨v1, -, h⟩ := bind_eq_ok h
      by_cases hrf : (rem_f > 0#usize) && (v1 >= 2#u8)
      · have hpos_f : 0 < rem_f.val := by
          have := (Bool.and_eq_true _ _).mp hrf; exact decide_eq_true_eq.mp this.1
        simp only [hrf, ↓reduceIte, lift, bind_ok] at h
        obtain ⟨v4, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, back⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨v5, -, h⟩ := bind_eq_ok h
        by_cases hrs : (rem_s > 0#usize) && (v5 >= 2#u8)
        · have hpos_s : 0 < rem_s.val := by
            have := (Bool.and_eq_true _ _).mp hrs; exact decide_eq_true_eq.mp this.1
          exact ⟨fun hz => by omega, fun hz => by omega⟩
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h
          have hrec := ih 0#usize rem_s rem_f' rem_s' (back v4) as_ af' as_' i2 (by omega) (by omega) h
          exact ⟨fun hz => by omega, hrec.2⟩
      · simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v3, -, h⟩ := bind_eq_ok h
        by_cases hrs : (rem_s > 0#usize) && (v3 >= 2#u8)
        · have hpos_s : 0 < rem_s.val := by
            have := (Bool.and_eq_true _ _).mp hrs; exact decide_eq_true_eq.mp this.1
          simp only [hrs, ↓reduceIte, lift, bind_ok] at h
          obtain ⟨v5, -, h⟩ := bind_eq_ok h
          obtain ⟨a', -, h⟩ := bind_eq_ok h
          rw [hi2, bind_ok] at h
          have hrec := ih rem_f 0#usize rem_f' rem_s' af a' af' as_' i2 (by omega) (by omega) h
          exact ⟨hrec.1, fun hz => by omega⟩
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h
          exact ih rem_f rem_s rem_f' rem_s' af as_ af' as_' i2 (by omega) (by omega) h
    · simp only [hgt, ↓reduceIte, hi2, bind_ok] at h
      exact ih rem_f rem_s rem_f' rem_s' af as_ af' as_' i2 (by omega) (by omega) h

private theorem find_prev_zero_cap (dp : Array U8 32768#usize) (win : dhcp.DpWin) (len : Usize)
    (in_file : Bool) (prev : dhcp.DpWin)
    (h : dhcp.find_prev dp win len in_file = ok (some prev)) :
    (in_file = true → 2 ≤ win.f.val ∧ prev.f.val ≤ win.f.val ∧ prev.s = win.s) ∧
    (in_file = false → 2 ≤ win.s.val ∧ prev.s.val ≤ win.s.val ∧ prev.f = win.f) := by
  unfold dhcp.find_prev at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨w, hw, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  have hw_ge2 : 2 ≤ w.val := by have := usize_add_of_ok hw; simp at this; omega
  by_cases hlt : UScalar.cast .Usize win.g < w
  · simp only [hlt, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  simp only [hlt, ↓reduceIte] at h
  set exp : Usize := if len > 255#usize then 1#usize else 0#usize
  have hexp : (if len > 255#usize then ok 1#usize else ok 0#usize) = ok exp := by
    by_cases h1 : len > 255#usize <;> simp [exp, h1]
  rw [hexp, bind_ok] at h
  obtain ⟨ng, -, h⟩ := bind_eq_ok h
  cases in_file with
  | true =>
    simp only [↓reduceIte] at h
    by_cases hf : win.f < w
    · simp only [hf, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    have hf_ge : w.val ≤ win.f.val := by
      have : ¬ win.f.val < w.val := hf; omega
    simp only [hf, ↓reduceIte] at h
    have hloop : ∀ k ef0, 2 - ef0.val = k → ef0.val ≤ 2 →
        dhcp.find_prev_loop0 dp win.ef win.es win.f win.s w exp ng ef0 = ok (some prev) →
        prev.f.val ≤ win.f.val ∧ prev.s = win.s := by
      intro k; induction k with
      | zero =>
        intro ef0 hk hle hl; rw [dhcp.find_prev_loop0] at hl
        have hnot : ¬ (ef0 < 2#usize) := by change ¬ (ef0.val < 2); omega
        simp only [hnot, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hl
      | succ k ih =>
        intro ef0 hk hle hl; rw [dhcp.find_prev_loop0] at hl
        have hlt' : ef0 < 2#usize := by change ef0.val < 2; omega
        simp only [hlt', ↓reduceIte, lift, bind_ok] at hl
        by_cases he : (ef0 ||| exp) = win.ef
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := win.f) (y := w) (by omega))
          have hi5v' : i5.val = win.f.val - w.val := by have h1 := hi5v.1; change i5.val = win.f.val - w.val at h1; exact h1
          rw [hi5, bind_ok] at hl
          obtain ⟨idx, -, hl⟩ := bind_eq_ok hl
          obtain ⟨pg, -, hl⟩ := bind_eq_ok hl
          by_cases hok : (pg != 255#u8) && (pg >= ng)
          · simp only [hok, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hl
            subst hl; exact ⟨by dsimp only; omega, rfl⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨ef1, hef1, hef1v⟩ := Library.ok_of_spec (Usize.add_spec (x := ef0) (y := 1#usize) (by scalar_tac))
            have hef1v' : ef1.val = ef0.val + 1 := by simpa using hef1v
            rw [hef1, bind_ok] at hl; exact ih ef1 (by omega) (by omega) hl
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨ef1, hef1, hef1v⟩ := Library.ok_of_spec (Usize.add_spec (x := ef0) (y := 1#usize) (by scalar_tac))
          have hef1v' : ef1.val = ef0.val + 1 := by simpa using hef1v
          rw [hef1, bind_ok] at hl; exact ih ef1 (by omega) (by omega) hl
    have ⟨h1, h2⟩ := hloop 2 0#usize (by simp) (by simp) h
    exact ⟨fun _ => ⟨by omega, h1, h2⟩, fun hf => by cases hf⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hs : win.s < w
    · simp only [hs, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    have hs_ge : w.val ≤ win.s.val := by
      have : ¬ win.s.val < w.val := hs; omega
    simp only [hs, ↓reduceIte] at h
    have hloop : ∀ k es0, 2 - es0.val = k → es0.val ≤ 2 →
        dhcp.find_prev_loop1 dp win.ef win.es win.f win.s w exp ng es0 = ok (some prev) →
        prev.s.val ≤ win.s.val ∧ prev.f = win.f := by
      intro k; induction k with
      | zero =>
        intro es0 hk hle hl; rw [dhcp.find_prev_loop1] at hl
        have hnot : ¬ (es0 < 2#usize) := by change ¬ (es0.val < 2); omega
        simp only [hnot, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hl
      | succ k ih =>
        intro es0 hk hle hl; rw [dhcp.find_prev_loop1] at hl
        have hlt' : es0 < 2#usize := by change es0.val < 2; omega
        simp only [hlt', ↓reduceIte, lift, bind_ok] at hl
        by_cases he : (es0 ||| exp) = win.es
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := win.s) (y := w) (by omega))
          have hi5v' : i5.val = win.s.val - w.val := by have h1 := hi5v.1; change i5.val = win.s.val - w.val at h1; exact h1
          rw [hi5, bind_ok] at hl
          obtain ⟨idx, -, hl⟩ := bind_eq_ok hl
          obtain ⟨pg, -, hl⟩ := bind_eq_ok hl
          by_cases hok : (pg != 255#u8) && (pg >= ng)
          · simp only [hok, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hl
            subst hl; exact ⟨by dsimp only; omega, rfl⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨es1, hes1, hes1v⟩ := Library.ok_of_spec (Usize.add_spec (x := es0) (y := 1#usize) (by scalar_tac))
            have hes1v' : es1.val = es0.val + 1 := by simpa using hes1v
            rw [hes1, bind_ok] at hl; exact ih es1 (by omega) (by omega) hl
        · simp only [he, ↓reduceIte] at hl
          obtain ⟨es1, hes1, hes1v⟩ := Library.ok_of_spec (Usize.add_spec (x := es0) (y := 1#usize) (by scalar_tac))
          have hes1v' : es1.val = es0.val + 1 := by simpa using hes1v
          rw [hes1, bind_ok] at hl; exact ih es1 (by omega) (by omega) hl
    have ⟨h1, h2⟩ := hloop 2 0#usize (by simp) (by simp) h
    exact ⟨fun hf => (by cases hf), fun _ => ⟨by omega, h1, h2⟩⟩

private theorem try_pack_loop_zero_cap (options : Slice dhcp.OptionEntry) (skip f_cap s_cap : Usize) :
    ∀ k (af as_ af' as_' : Array U8 256#usize) (dp next : Array U8 32768#usize) (cur : dhcp.DpWin) (i : Usize),
      i.val = k →
      dhcp.try_pack_with_skip_loop options skip f_cap s_cap af as_ dp next cur i = ok (af', as_') →
      (cur.f.val = 0 → af' = af) ∧ (cur.s.val = 0 → as_' = as_) := by
  intro k
  induction k with
  | zero =>
    intro af as_ af' as_' dp next cur i hk h
    rw [dhcp.try_pack_with_skip_loop] at h
    have hnot : ¬ (i > 0#usize) := by change ¬ (0 < i.val); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro af as_ af' as_' dp next cur i hk h
    rw [dhcp.try_pack_with_skip_loop] at h
    have hgt : i > 0#usize := by change 0 < i.val; omega
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
    have hi1v' : i1.val = k := by have h1 := hi1v.1; change i1.val = i.val - 1 at h1; omega
    rw [hi1, bind_ok] at h
    obtain ⟨oe, -, h⟩ := bind_eq_ok h
    by_cases hsk : (i1 = skip) || (oe.code = 52#u8)
    · simp only [hsk, ↓reduceIte] at h
      exact ih af as_ af' as_' dp next cur i1 hi1v' h
    simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨dp1, next1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨stay, -, h⟩ := bind_eq_ok h
    by_cases hkeep : (stay != 255#u8) && (stay >= cur.g)
    · simp only [hkeep, ↓reduceIte] at h
      exact ih af as_ af' as_' dp1 next1 cur i1 hi1v' h
    simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨w, -, h⟩ := bind_eq_ok h
    obtain ⟨of_, hpf, h⟩ := bind_eq_ok h
    cases of_ with
    | some prev =>
      have hfp := (find_prev_zero_cap dp1 cur oe.len true prev hpf).1 rfl
      simp only [lift, bind_ok] at h
      obtain ⟨a, -, h⟩ := bind_eq_ok h
      have hrec := ih a as_ af' as_' dp1 next1 prev i1 hi1v' h
      exact ⟨fun hf0 => by omega, fun hs0 => hrec.2 (by rw [hfp.2.2]; exact hs0)⟩
    | none =>
      obtain ⟨os_, hps, h⟩ := bind_eq_ok h
      cases os_ with
      | none => exact ih af as_ af' as_' dp1 next1 cur i1 hi1v' h
      | some prev =>
        have hsp := (find_prev_zero_cap dp1 cur oe.len false prev hps).2 rfl
        simp only [lift, bind_ok] at h
        obtain ⟨a, -, h⟩ := bind_eq_ok h
        have hrec := ih af a af' as_' dp1 next1 prev i1 hi1v' h
        exact ⟨fun hf0 => hrec.1 (by rw [hsp.2.2]; exact hf0), fun hs0 => by omega⟩

private theorem find_win_bounds (dp : Array U8 32768#usize) (f_cap s_cap need : Usize)
    (split_len : Option Usize) (win : dhcp.DpWin)
    (h : dhcp.find_win dp f_cap s_cap need split_len = ok (some win)) :
    win.f.val ≤ f_cap.val ∧ win.s.val ≤ s_cap.val := by
  have hloop : ∀ k idx, 32768 - idx.val = k → idx.val ≤ 32768 →
      dhcp.find_win_loop dp f_cap s_cap need split_len idx = ok (some win) →
      win.f.val ≤ f_cap.val ∧ win.s.val ≤ s_cap.val := by
    intro k; induction k with
    | zero =>
      intro idx hk hle hl; rw [dhcp.find_win_loop] at hl
      have hnot : ¬ (idx < 32768#usize) := by change ¬ (idx.val < 32768); omega
      simp only [hnot, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hl
    | succ k ih =>
      intro idx hk hle hl; rw [dhcp.find_win_loop] at hl
      have hlt : idx < 32768#usize := by change idx.val < 32768; omega
      simp only [hlt, ↓reduceIte, array_idx dp idx (by simp; omega), bind_ok] at hl
      obtain ⟨su, hsu, -⟩ := Library.ok_of_spec (Usize.rem_spec (x := idx) (y := 64#usize) (by decide))
      obtain ⟨i, hi, -⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 64#usize) (by decide))
      obtain ⟨fu, hfu, -⟩ := Library.ok_of_spec (Usize.rem_spec (x := i) (y := 128#usize) (by decide))
      obtain ⟨i1, hi1, -⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 8192#usize) (by decide))
      obtain ⟨es, hes, -⟩ := Library.ok_of_spec (Usize.rem_spec (x := i1) (y := 2#usize) (by decide))
      obtain ⟨ef, hef, -⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 16384#usize) (by decide))
      rw [hsu, bind_ok, hi, bind_ok, hfu, bind_ok, hi1, bind_ok, hes, bind_ok, hef, bind_ok] at hl
      obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hidx1v' : idx1.val = idx.val + 1 := by simpa using hidx1v
      by_cases hcond : ((dp.val[idx.val]'(by rw [dp.property]; simp; omega) != 255#u8) && (fu <= f_cap)) && (su <= s_cap)
      · have hle_fs : fu.val ≤ f_cap.val ∧ su.val ≤ s_cap.val := by
          have h1 := (Bool.and_eq_true _ _).mp hcond
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          exact ⟨decide_eq_true_eq.mp h2.2, decide_eq_true_eq.mp h1.2⟩
        simp only [hcond, ↓reduceIte, lift, bind_ok] at hl
        obtain ⟨i3, hi3, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := fu) (by exact hle_fs.1))
        obtain ⟨i4, hi4, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := su) (by exact hle_fs.2))
        rw [hi3, bind_ok, hi4, bind_ok] at hl
        obtain ⟨tot, -, hl⟩ := bind_eq_ok hl
        by_cases hge : tot >= need
        · simp only [hge, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at hl
          subst hl; exact hle_fs
        · simp only [hge, ↓reduceIte, hidx1, bind_ok] at hl
          exact ih idx1 (by omega) (by omega) hl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hidx1, bind_ok] at hl
        exact ih idx1 (by omega) (by omega) hl
  exact hloop 32768 0#usize (by simp) (by simp) h

private theorem split_item_alloc_bounds (len rem_f rem_s : Usize) (ef es : Bool) (bf bs : Usize)
    (h : dhcp.split_item_alloc len rem_f rem_s ef es = ok (some (bf, bs))) :
    bf.val ≤ rem_f.val ∧ bs.val ≤ rem_s.val := by
  unfold dhcp.split_item_alloc at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, -⟩ := area_cap_spec rem_f
  obtain ⟨cs, hcs, -⟩ := area_cap_spec rem_s
  rw [hcf, bind_ok, hcs, bind_ok] at h
  obtain ⟨csum, -, h⟩ := bind_eq_ok h
  by_cases hgt : r > csum
  · simp only [hgt, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  simp only [hgt, ↓reduceIte] at h
  by_cases hef : ef && (¬ es)
  · simp only [hef, ↓reduceIte] at h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    by_cases hs : rem_s >= i2
    · simp only [hs, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, hs⟩
    · simp only [hs, ↓reduceIte] at h
      by_cases h2 : (rem_s >= 2#usize) && (rem_f >= 2#usize)
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨i3, -, h⟩ := bind_eq_ok h
        obtain ⟨bf', -, h⟩ := bind_eq_ok h
        by_cases hle : bf' <= rem_f
        · simp only [hle, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨hle, le_refl _⟩
        · simp only [hle, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  · simp only [hef, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    by_cases hf : rem_f >= i2
    · simp only [hf, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hf, by simp⟩
    · simp only [hf, ↓reduceIte] at h
      by_cases h2 : (rem_f >= 2#usize) && (rem_s >= 2#usize)
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨i3, -, h⟩ := bind_eq_ok h
        obtain ⟨bs', -, h⟩ := bind_eq_ok h
        by_cases hle : bs' <= rem_s
        · simp only [hle, ↓reduceIte, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨le_refl _, hle⟩
        · simp only [hle, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h

theorem pack_overload_zero_cap (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (af as_ af' as_' : Array U8 256#usize)
    (h : dhcp.pack_overload options f_cap s_cap need af as_ = ok (true, af', as_')) :
    (f_cap.val = 0 → ∀ j, j < 256 → (af'.val.getD j 0#u8).val = 0) ∧
    (s_cap.val = 0 → ∀ j, j < 256 → (as_'.val.getD j 0#u8).val = 0) := by
  have htry : ∀ (skip : Usize) (af0 as0 af1 as1 : Array U8 256#usize),
      dhcp.try_pack_with_skip options skip f_cap s_cap need af0 as0 = ok (true, af1, as1) →
      (f_cap.val = 0 → ∀ j (hj : j < 256), (af1.val.getD j 0#u8).val = 0) ∧
      (s_cap.val = 0 → ∀ j (hj : j < 256), (as1.val.getD j 0#u8).val = 0) := by
    intro skip af0 as0 af1 as1 ht
    unfold dhcp.try_pack_with_skip at ht
    obtain ⟨⟨dp1, next1⟩, -, ht⟩ := bind_eq_ok ht
    obtain ⟨split_len, -, ht⟩ := bind_eq_ok ht
    obtain ⟨ow, hfw, ht⟩ := bind_eq_ok ht
    cases ow with
    | none => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at ht
    | some cur =>
      have ⟨hfle, hsle⟩ := find_win_bounds dp1 f_cap s_cap need split_len cur hfw
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice af0) 0#u8
      obtain ⟨s3, hs3, hs3v⟩ := slice_fill_ok (Array.to_slice as0) 0#u8
      dsimp only at ht
      rw [lift, Array.to_slice_mut, bind_ok₂, hs1, bind_ok, lift, Array.to_slice_mut, bind_ok₂, hs3, bind_ok] at ht
      set af_z := Array.from_slice af0 s1
      set as_z := Array.from_slice as0 s3
      have haf_z : ∀ j (hj : j < 256), (af_z.val.getD j 0#u8).val = 0 := by
        intro j hj
        have hts : (Array.to_slice af0).val.length = 256 := by simp [Array.to_slice, af0.property]
        have hs1l : s1.val.length = (256#usize).val := by rw [hs1v, List.length_replicate, hts]; rfl
        have hval : af_z.val = List.replicate 256 0#u8 :=
          (Array.from_slice_val af0 s1 hs1l).trans (by rw [hs1v, hts])
        rw [hval, getD_eq _ j (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
      have has_z : ∀ j (hj : j < 256), (as_z.val.getD j 0#u8).val = 0 := by
        intro j hj
        have hts : (Array.to_slice as0).val.length = 256 := by simp [Array.to_slice, as0.property]
        have hs3l : s3.val.length = (256#usize).val := by rw [hs3v, List.length_replicate, hts]; rfl
        have hval : as_z.val = List.replicate 256 0#u8 :=
          (Array.from_slice_val as0 s3 hs3l).trans (by rw [hs3v, hts])
        rw [hval, getD_eq _ j (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
      obtain ⟨af2, as2, hloop, ht⟩ := bind_eq_ok₂ ht
      have hloop_z := try_pack_loop_zero_cap options skip f_cap s_cap (Slice.len options).val
        af_z as_z af2 as2 dp1 next1 cur (Slice.len options) rfl hloop
      obtain ⟨af3, as3, hfin, ht⟩ := bind_eq_ok₂ ht
      rw [Result.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl, rfl⟩ := ht
      -- Unpack finish_alloc
      unfold dhcp.finish_alloc at hfin
      obtain ⟨rf, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := cur.f) hfle)
      obtain ⟨rs, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := cur.s) hsle)
      have hrfv' : rf.val = f_cap.val - cur.f.val := by have h1 := hrfv.1; change rf.val = f_cap.val - cur.f.val at h1; exact h1
      have hrsv' : rs.val = s_cap.val - cur.s.val := by have h1 := hrsv.1; change rs.val = s_cap.val - cur.s.val at h1; exact h1
      rw [hrf, bind_ok, hrs, bind_ok] at hfin
      obtain ⟨af2', as2', rf1, rs1, hsp_ev, hfin⟩ := bind_eq_ok₄ hfin
      have hsp_fs :
          (f_cap.val = 0 → rf1.val = 0 ∧ ∀ j (hj : j < 256), (af2'.val.getD j 0#u8).val = 0) ∧
          (s_cap.val = 0 → rs1.val = 0 ∧ ∀ j (hj : j < 256), (as2'.val.getD j 0#u8).val = 0) := by
        have haf2_0 : f_cap.val = 0 → ∀ j (hj : j < 256), (af2.val.getD j 0#u8).val = 0 := by
          intro hfz; rw [hloop_z.1 (by omega)]; exact haf_z
        have has2_0 : s_cap.val = 0 → ∀ j (hj : j < 256), (as2.val.getD j 0#u8).val = 0 := by
          intro hsz; rw [hloop_z.2 (by omega)]; exact has_z
        by_cases hsk : skip < Slice.len options
        · simp only [hsk, ↓reduceIte] at hsp_ev
          obtain ⟨oe, -, hsp_ev⟩ := bind_eq_ok hsp_ev
          obtain ⟨o, hsi, hsp_ev⟩ := bind_eq_ok hsp_ev
          cases o with
          | none =>
            rw [Result.ok.injEq, Prod.mk.injEq] at hsp_ev
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
            exact ⟨fun hfz => ⟨by omega, haf2_0 hfz⟩, fun hsz => ⟨by omega, has2_0 hsz⟩⟩
          | some p =>
            obtain ⟨bf, bs⟩ := p
            have ⟨hbfle, hbsle⟩ := split_item_alloc_bounds oe.len rf rs _ _ bf bs hsi
            simp only [lift, bind_ok] at hsp_ev
            obtain ⟨a, hu1, hsp_ev⟩ := bind_eq_ok hsp_ev
            obtain ⟨a1, hu2, hsp_ev⟩ := bind_eq_ok hsp_ev
            obtain ⟨rf2, hrf2, hrf2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rf) (y := bf) hbfle)
            obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rs) (y := bs) hbsle)
            have hrf2v' : rf2.val = rf.val - bf.val := by have h1 := hrf2v.1; change rf2.val = rf.val - bf.val at h1; exact h1
            have hrs2v' : rs2.val = rs.val - bs.val := by have h1 := hrs2v.1; change rs2.val = rs.val - bs.val at h1; exact h1
            rw [hrf2, bind_ok, hrs2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hsp_ev
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
            have hskip_lt : skip.val < 256 := by
              by_contra hge
              have hnone : af2.val[skip.val]? = none := List.getElem?_eq_none (by rw [af2.property]; simp; omega)
              have hnone' : af2[skip]? = none := hnone
              simp only [Array.update, hnone'] at hu1
              exact absurd hu1 (fail_ne_ok _ _)
            obtain ⟨a', ha', ha'v⟩ := array_update_ok af2 skip (UScalar.cast .U8 bf) (by simp; omega)
            rw [ha', Result.ok.injEq] at hu1; subst hu1
            obtain ⟨a1', ha1', ha1'v⟩ := array_update_ok as2 skip (UScalar.cast .U8 bs) (by simp; omega)
            rw [ha1', Result.ok.injEq] at hu2; subst hu2
            constructor
            · intro hfz
              have hbf0 : bf.val = 0 := by omega
              refine ⟨by omega, fun j hj => ?_⟩
              rw [getD_eq _ j (by rw [ha'v, List.length_set, af2.property]; simp; omega)]
              simp only [ha'v]
              by_cases hjs : j = skip.val
              · subst hjs; rw [List.getElem_set_self, UScalar.cast_val_eq, hbf0]; simp
              · rw [List.getElem_set_ne (Ne.symm hjs), ← getD_eq af2.val j (by rw [af2.property]; simp; omega)]
                exact haf2_0 hfz j hj
            · intro hsz
              have hbs0 : bs.val = 0 := by omega
              refine ⟨by omega, fun j hj => ?_⟩
              rw [getD_eq _ j (by rw [ha1'v, List.length_set, as2.property]; simp; omega)]
              simp only [ha1'v]
              by_cases hjs : j = skip.val
              · subst hjs; rw [List.getElem_set_self, UScalar.cast_val_eq, hbs0]; simp
              · rw [List.getElem_set_ne (Ne.symm hjs), ← getD_eq as2.val j (by rw [as2.property]; simp; omega)]
                exact has2_0 hsz j hj
        · simp only [hsk, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hsp_ev
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
          exact ⟨fun hfz => ⟨by omega, haf2_0 hfz⟩, fun hsz => ⟨by omega, has2_0 hsz⟩⟩
      obtain ⟨rf2, rs2, af_e, as_e, hexp, hfin⟩ := bind_eq_ok₄ hfin
      have hexp_z := expand_long_zero_cap options options.val.length rf1 rs1 rf2 rs2 af2' as2' af_e as_e 0#usize
        (by simp) (by simp) hexp
      have hgr_z := greedy_fill_zero_cap options options.val.length rf2 rs2 af_e as_e af1 as1 0#usize
        (by simp) (by simp) hfin
      refine ⟨fun hfz => ?_, fun hsz => ?_⟩
      · obtain ⟨hrf1, haf0⟩ := hsp_fs.1 hfz
        obtain ⟨hrf2, rfl⟩ := hexp_z.1 hrf1
        rw [hgr_z.1 (by omega)]; exact haf0
      · obtain ⟨hrs1, has0⟩ := hsp_fs.2 hsz
        obtain ⟨hrs2, rfl⟩ := hexp_z.2 hrs1
        rw [hgr_z.2 (by omega)]; exact has0
  unfold dhcp.pack_overload at h
  obtain ⟨b, af1, as1, h1, h⟩ := bind_eq_ok₃ h
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact htry _ af as_ _ _ h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : (f_cap < 2#usize) || (s_cap < 2#usize)
    · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · have hge : 2 ≤ f_cap.val ∧ 2 ≤ s_cap.val := by
        have hf : ¬ (f_cap < 2#usize) := fun hf => hlt (by simp [hf])
        have hs : ¬ (s_cap < 2#usize) := fun hs => hlt (by simp [hs])
        exact ⟨by change ¬ f_cap.val < 2 at hf; omega, by change ¬ s_cap.val < 2 at hs; omega⟩
      exact ⟨fun hz => by omega, fun hz => by omega⟩

/-- If `emit_allocated` succeeds with an overloaded message, `out1` has length ≥ 244
(240-byte header + 3-byte option 52 + 1-byte End). -/
private theorem emit_allocated_room244
    (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry) (values out1 out2 : Slice U8)
    (af1 as1 : Array U8 256#usize) (alen : Usize)
    (hov_ne : fixed.overload ≠ .None)
    (hopt_le : options.val.length ≤ 254)
    (hge240 : 240 ≤ out1.val.length)
    (hea : dhcp.emit_allocated fixed options values af1 as1 out1 = ok (.Ok alen, out2)) :
    244 ≤ out1.val.length := by
  by_contra hlt244
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
  have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  unfold dhcp.emit_allocated at hea
  have hlim1 : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok (Slice.len out1) := by
    have : ¬ Slice.len out1 > dhcp.MAX_MESSAGE := by
      change ¬ dhcp.MAX_MESSAGE.val < out1.val.length; omega
    simp [this]
  have hb_true : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
    cases hov : fixed.overload with
    | None => exact absurd hov hov_ne
    | File => rfl | Sname => rfl | Both => rfl
  dsimp only at hea
  rw [hlim1, bind_ok, overload_file_spec, bind_ok, overload_sname_spec, bind_ok, hb_true] at hea
  simp only [↓reduceIte, overload_octet_spec, bind_ok] at hea
  set initCur0 : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
  have hinit0 : initCur0.val[(0#usize).val]'(by simp [initCur0]) = dhcp.MIN_MESSAGE := rfl
  rw [array_idx initCur0 0#usize (by simp), bind_ok, hinit0, lift, bind_ok] at hea
  have h240lt : out1.val.length = 240 ∨ out1.val.length = 241 ∨ out1.val.length = 242 ∨ out1.val.length = 243 := by omega
  rcases h240lt with hl | hl | hl | hl
  · obtain ⟨_, _, hsub, -⟩ := bind_eq_ok₂ hea
    obtain ⟨_, _, htlv, -⟩ := bind_eq_ok₂ hsub
    unfold dhcp.write_tlv at htlv
    obtain ⟨_, hu1, -⟩ := bind_eq_ok htlv
    have hnone : out1.val[240]? = none := List.getElem?_eq_none (by omega)
    simp only [Slice.update, hmin240, hnone] at hu1
    exact absurd hu1 (fail_ne_ok _ _)
  · obtain ⟨_, _, hsub, -⟩ := bind_eq_ok₂ hea
    obtain ⟨_, _, htlv, -⟩ := bind_eq_ok₂ hsub
    unfold dhcp.write_tlv at htlv
    obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out1 dhcp.MIN_MESSAGE 52#u8 (by omega)
    rw [ho1, bind_ok] at htlv
    obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 1#usize) (by rw [hmin240]; scalar_tac))
    have hp1v' : p1.val = 241 := by have h1 : p1.val = dhcp.MIN_MESSAGE.val + 1 := hp1v; omega
    rw [hp1, bind_ok, lift, bind_ok] at htlv
    obtain ⟨_, hu2, -⟩ := bind_eq_ok htlv
    have hnone : o1.val[p1.val]? = none := List.getElem?_eq_none (by rw [ho1v, List.length_set]; omega)
    simp only [Slice.update, hnone] at hu2
    exact absurd hu2 (fail_ne_ok _ _)
  · obtain ⟨_, _, hsub, -⟩ := bind_eq_ok₂ hea
    obtain ⟨_, _, htlv, -⟩ := bind_eq_ok₂ hsub
    have hch_bad : ∀ (ch : Slice U8), ch.val.length = 1 →
        ∀ p' b', dhcp.write_tlv out1 dhcp.MIN_MESSAGE 52#u8 ch = ok (p', b') → False := by
      intro ch hchl p' b' ht
      unfold dhcp.write_tlv at ht
      obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out1 dhcp.MIN_MESSAGE 52#u8 (by omega)
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 1#usize) (by rw [hmin240]; scalar_tac))
      have hp1v' : p1.val = 241 := by have h1 : p1.val = dhcp.MIN_MESSAGE.val + 1 := hp1v; omega
      obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 p1 (UScalar.cast .U8 (Slice.len ch)) (by rw [ho1v, List.length_set]; omega)
      obtain ⟨p2, hp2, hp2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 2#usize) (by rw [hmin240]; scalar_tac))
      have hp2v' : p2.val = 242 := by have h1 : p2.val = dhcp.MIN_MESSAGE.val + 2 := hp2v; omega
      obtain ⟨p3, hp3, hp3v⟩ := Library.ok_of_spec (Usize.add_spec (x := p2) (y := Slice.len ch) (by scalar_tac))
      have hp3v' : p3.val = 243 := by have h1 : p3.val = p2.val + ch.val.length := hp3v; omega
      rw [ho1, bind_ok, hp1, bind_ok, lift, bind_ok, ho2, bind_ok, hp2, bind_ok] at ht
      dsimp only at ht
      rw [hp3, bind_ok] at ht
      obtain ⟨_, hm, -⟩ := bind_eq_ok ht
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
      have hnot : ¬ (p2 ≤ p3 ∧ p3.val ≤ o2.val.length) := by rw [ho2v, List.length_set, ho1v, List.length_set]; omega
      simp only [hnot, ↓reduceIte] at hm
      exact absurd hm (fail_ne_ok _ _)
    exact hch_bad _ (by simp) _ _ htlv
  · have htlv_len : ∀ (b : Slice U8) p c ch p' b', dhcp.write_tlv b p c ch = ok (p', b') → b'.val.length = b.val.length := by
      intro b p c ch p' b' ht
      unfold dhcp.write_tlv at ht
      obtain ⟨b1, hu1, ht⟩ := bind_eq_ok ht
      have hl_1 : b1.val.length = b.val.length := by
        unfold Slice.update at hu1; split at hu1
        · exact absurd hu1 (fail_ne_ok _ _)
        · rw [Result.ok.injEq] at hu1; subst hu1; simp
      obtain ⟨q1, -, ht⟩ := bind_eq_ok ht
      simp only [lift, bind_ok] at ht
      obtain ⟨b2, hu2, ht⟩ := bind_eq_ok ht
      have hl_2 : b2.val.length = b1.val.length := by
        unfold Slice.update at hu2; split at hu2
        · exact absurd hu2 (fail_ne_ok _ _)
        · rw [Result.ok.injEq] at hu2; subst hu2; simp
      obtain ⟨q2, -, ht⟩ := bind_eq_ok ht
      obtain ⟨q3, -, ht⟩ := bind_eq_ok ht
      obtain ⟨s, bk, hm, ht⟩ := bind_eq_ok₂ ht
      obtain ⟨s1, -, ht⟩ := bind_eq_ok ht
      obtain ⟨_, -, ht⟩ := bind_eq_ok ht
      rw [Result.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
      split at hm
      · rw [Result.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        simp [List.length_setSlice!, hl_2, hl_1]
      · exact absurd hm (fail_ne_ok _ _)
    have hcur_mono : ∀ (k : Nat) (buf : Slice U8) (cur : Array Usize 3#usize) (i : Usize) r' out'',
        options.val.length - i.val = k → i.val ≤ options.val.length →
        buf.val.length = 243 → 243 ≤ (cur.val[0]'(by rw [cur.property]; simp)).val →
        dhcp.emit_allocated_loop options values af1 as1 buf (Slice.len out1) cur fixed.overload i = ok (r', out'') →
        ∃ e, r' = .Err e := by
      intro k; induction k with
      | zero =>
        intro buf cur i r' out'' hk hi hbl hc0 hlp
        rw [dhcp.emit_allocated_loop] at hlp
        have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
        simp only [hnot, ↓reduceIte, array_idx cur 0#usize (by simp), bind_ok] at hlp
        obtain ⟨_, hm, -⟩ := bind_eq_ok hlp
        set c0 := cur.val[(0#usize).val]'(by rw [cur.property]; simp)
        have hc0_eq : c0.val = (cur.val[0]'(by rw [cur.property]; simp)).val := rfl
        have hnone : buf[c0]? = none := List.getElem?_eq_none (by omega)
        simp only [Slice.index_mut_usize, Slice.index_usize, hnone] at hm
        obtain ⟨_, hfail, -⟩ := bind_eq_ok hm
        exact absurd hfail (fail_ne_ok _ _)
      | succ k ih =>
        intro buf cur i r' out'' hk hi hbl hc0 hlp
        have hlt : i.val < options.val.length := by omega
        have hlt_u : i < Slice.len options := hlt
        rw [dhcp.emit_allocated_loop] at hlp
        simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at hlp
        split at hlp
        · rw [array_idx af1 i (by simp; omega), bind_ok, lift, bind_ok,
            array_idx as1 i (by simp; omega), bind_ok, lift, bind_ok] at hlp
          obtain ⟨r1, cur1, buf1, h1, hlp⟩ := bind_eq_ok₃ hlp
          cases r1 with
          | Err e =>
            simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
              Result.ok.injEq, Prod.mk.injEq] at hlp
            exact ⟨e, hlp.1.symm⟩
          | Ok u =>
            cases u
            simp only [Library.result_branch_ok, bind_ok] at hlp
            obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have hi6v' : i6.val = i.val + 1 := by simpa using hi6v
            rw [hi6, bind_ok] at hlp
            have hmono1 : buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
              unfold dhcp.emit_one_allocated at h1
              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
              obtain ⟨val, -, h1⟩ := bind_eq_ok h1
              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
              obtain ⟨df, -, h1⟩ := bind_eq_ok h1
              obtain ⟨rem1, -, h1⟩ := bind_eq_ok h1
              obtain ⟨ds, -, h1⟩ := bind_eq_ok h1
              obtain ⟨ol, -, h1⟩ := bind_eq_ok h1
              split at h1
              · obtain ⟨need, -, h1⟩ := bind_eq_ok h1
                obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1) (y := 1#usize) (by change 1 ≤ out1.val.length; omega))
                have hi2v' : i2.val = 242 := by have h := hi2v.1; change i2.val = out1.val.length - 1 at h; omega
                rw [hi2, bind_ok, array_idx cur 0#usize (by simp), bind_ok] at h1
                obtain ⟨_, hsub, -⟩ := bind_eq_ok h1
                set c0 := cur.val[(0#usize).val]'(by rw [cur.property]; simp)
                have hc0_eq : c0.val = (cur.val[0]'(by rw [cur.property]; simp)).val := rfl
                have hlt_sub : i2.val < c0.val := by omega
                simp only [HSub.hSub, UScalar.sub, hlt_sub, ↓reduceIte] at hsub
                exact absurd hsub (fail_ne_ok _ _)
              · have hs_step : ∀ (P : Prop) [Decidable P] (b0 : Slice U8) (c0 : Array Usize 3#usize) (off : Usize),
                    b0.val.length = 243 → 243 ≤ (c0.val[0]'(by rw [c0.property]; simp)).val →
                    (if P then do
                       let i8 ← ds + 2#usize
                       let i9 ← dhcp.FILE_AT - 1#usize
                       let i10 ← Array.index_usize c0 2#usize
                       let i11 ← i9 - i10
                       if i8 > i11 then ok ((core.result.Result.Err dhcp.EncodeError.NoRoom : core.result.Result Unit dhcp.EncodeError), c0, b0)
                       else do
                         let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val { start := off, «end» := options.val[i.val].len }
                         let (i12, b_2) ← dhcp.write_tlv b0 i10 options.val[i.val].code s2
                         let c_2 ← Array.update c0 2#usize i12
                         ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), c_2, b_2)
                     else ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), c0, b0)) =
                      ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), cur1, buf1) →
                    buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
                  intro P _ b0 c0 off hb0 hc0' hs_h
                  split at hs_h
                  · obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                    obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                    rw [array_idx c0 2#usize (by simp), bind_ok] at hs_h
                    obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                    split at hs_h
                    · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hs_h
                    · obtain ⟨s2, -, hs_h⟩ := bind_eq_ok hs_h
                      obtain ⟨i12, b_2, ht2, hs_h⟩ := bind_eq_ok₂ hs_h
                      have hlb2 := htlv_len _ _ _ _ _ _ ht2
                      obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok c0 2#usize i12 (by simp)
                      rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hs_h
                      obtain ⟨-, rfl, rfl⟩ := hs_h
                      refine ⟨by omega, ?_⟩
                      simp only [hc_2v, List.getElem_set_ne (by show (2#usize).val ≠ 0; decide)]; exact hc0'
                  · rw [Result.ok.injEq, Prod.mk.injEq] at hs_h
                    obtain ⟨-, rfl, rfl⟩ := hs_h; exact ⟨hb0, hc0'⟩
                split at h1
                · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                  rw [array_idx cur 1#usize (by simp), bind_ok] at h1
                  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                  split at h1
                  · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
                  · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
                    obtain ⟨s, -, h1⟩ := bind_eq_ok h1
                    obtain ⟨i7, b_1, ht1, h1⟩ := bind_eq_ok₂ h1
                    have hlb1 := htlv_len _ _ _ _ _ _ ht1
                    obtain ⟨_, bk1, hmut1, -, hbk1⟩ := array_index_mut_ok cur 1#usize (by simp)
                    rw [hmut1, bind_ok₂] at h1
                    have hc0_1 : 243 ≤ ((bk1 i7).val[0]'(by rw [(bk1 i7).property]; simp)).val := by
                      simp only [hbk1, List.getElem_set_ne (by show (1#usize).val ≠ 0; decide)]; exact hc0
                    exact hs_step _ b_1 (bk1 i7) i6' (by omega) hc0_1 h1
                · split at h1
                  · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                    obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                    rw [array_idx cur 2#usize (by simp), bind_ok] at h1
                    obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                    split at h1
                    · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
                    · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
                      obtain ⟨s2, -, h1⟩ := bind_eq_ok h1
                      obtain ⟨i7, b_2, ht2, h1⟩ := bind_eq_ok₂ h1
                      have hlb2 := htlv_len _ _ _ _ _ _ ht2
                      obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok cur 2#usize i7 (by simp)
                      rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h1
                      obtain ⟨-, rfl, rfl⟩ := h1
                      refine ⟨by omega, ?_⟩
                      simp only [hc_2v, List.getElem_set_ne (by show (2#usize).val ≠ 0; decide)]; exact hc0
                  · rw [Result.ok.injEq, Prod.mk.injEq] at h1
                    obtain ⟨-, rfl, rfl⟩ := h1; exact ⟨hbl, hc0⟩
            exact ih buf1 cur1 i6 r' out'' (by omega) (by omega) hmono1.1 hmono1.2 hlp
        · obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
          rw [hi2, bind_ok] at hlp
          exact ih buf cur i2 r' out'' (by omega) (by omega) hbl hc0 hlp
    obtain ⟨out2_a, cur1, hsub, hlp⟩ := bind_eq_ok₂ hea
    obtain ⟨i3, out2', htlv, hsub⟩ := bind_eq_ok₂ hsub
    have hl2 : out2'.val.length = out1.val.length := htlv_len _ _ _ _ _ _ htlv
    have hi3v : i3.val = 243 := by
      have hch_pos : ∀ (ch : Slice U8), ch.val.length = 1 →
          dhcp.write_tlv out1 dhcp.MIN_MESSAGE 52#u8 ch = ok (i3, out2') → i3.val = 243 := by
        intro ch hchl ht
        obtain ⟨i3', out2'', htlv_sp, hi3'v, -, -, -⟩ :=
          write_tlv_spec out1 dhcp.MIN_MESSAGE 52#u8 ch (by omega) (by rw [hmin240]; omega)
        rw [htlv_sp, Result.ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; omega
      exact hch_pos _ (by simp) htlv
    obtain ⟨cur1', hcur1, hcur1v⟩ := array_update_ok initCur0 0#usize i3 (by simp)
    rw [hcur1, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hsub
    obtain ⟨rfl, rfl⟩ := hsub
    have h0u : (0#usize).val = 0 := rfl
    have ⟨e, he⟩ := hcur_mono options.val.length out2' cur1' 0#usize (.Ok alen) out2 (by simp) (by simp)
      (by omega) (by simp only [hcur1v, h0u, List.getElem_set_self]; omega) hlp
    cases he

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
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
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

end DhcpEncode
