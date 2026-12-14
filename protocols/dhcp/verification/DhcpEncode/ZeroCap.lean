import DhcpEncodeAlloc

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode


namespace DhcpEncodeInternal
theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl


end DhcpEncodeInternal
open DhcpEncodeInternal

namespace DhcpEncodeInternal
theorem bind_eq_ok₂ {α β γ : Type} {x : Result (α × β)} {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  obtain ⟨⟨a, b⟩, hx, hf⟩ := bind_eq_ok (x := x) (f := fun p => f p.1 p.2) h
  exact ⟨a, b, hx, hf⟩


end DhcpEncodeInternal

namespace DhcpEncodeInternal
theorem bind_eq_ok₃ {α β γ δ : Type} {x : Result (α × β × γ)} {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  obtain ⟨⟨a, b, c⟩, hx, hf⟩ := bind_eq_ok (x := x) (f := fun p => f p.1 p.2.1 p.2.2) h
  exact ⟨a, b, c, hx, hf⟩


end DhcpEncodeInternal

namespace DhcpEncodeInternal
theorem bind_eq_ok₄ {α β γ δ ε : Type} {x : Result (α × β × γ × δ)} {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  obtain ⟨⟨a, b, c, d⟩, hx, hf⟩ := bind_eq_ok (x := x) (f := fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) h
  exact ⟨a, b, c, d, hx, hf⟩

/-! ## Soundness of `encode_message_padded` and `encode_message` -/


end DhcpEncodeInternal

namespace DhcpEncodeInternal
/-- Helper: zero-padding `[len .. min_len)` preserves `[0 .. len)` and extends the
options area's trailing zero-pad list cleanly. -/
theorem pad_tail_spec (out : Slice U8) (len min_len : Usize)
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


end DhcpEncodeInternal
/-- Helper: preserving `HeaderWritten` across modifications that only touch indices `≥ 240`
or overloaded `file`/`sname` regions. -/
theorem headerWritten_of_preserved (fixed : dhcp.Fixed) (sname file : Slice U8)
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


namespace DhcpEncodeInternal
theorem greedy_fill_zero_cap (options : Slice dhcp.OptionEntry) :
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


end DhcpEncodeInternal

namespace DhcpEncodeInternal
theorem expand_long_zero_cap (options : Slice dhcp.OptionEntry) :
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


end DhcpEncodeInternal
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


namespace DhcpEncodeInternal
theorem try_pack_loop_zero_cap (options : Slice dhcp.OptionEntry) (skip f_cap s_cap : Usize) :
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


end DhcpEncodeInternal

namespace DhcpEncodeInternal
theorem find_win_bounds (dp : Array U8 32768#usize) (f_cap s_cap need : Usize)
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


end DhcpEncodeInternal

namespace DhcpEncodeInternal
theorem split_item_alloc_bounds (len rem_f rem_s : Usize) (ef es : Bool) (bf bs : Usize)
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


end DhcpEncodeInternal

end DhcpEncode
