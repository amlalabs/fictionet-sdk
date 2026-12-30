import Http1DecoderRespLines

/-! # `response_done` on a head the scanner read to its end

`Decoder::response_done` with the scanner and its rows as the reference of
the lines says (`HeadScanned (cltB lim)`): when the octets the head was read
from hold a line after the first that starts with whitespace (`folded`), the
head is copied into the buffer if it is not there yet and its obs-folds are
replaced there (`unfold`); `response_head` then reads it. Its outcome is
`ResponseHead` exactly when the octets begin with a head the client reads
(`ClientHead`), and the decoder then holds the head as the spec reads it
(`response_done_step`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)
open Http1Bridge.Field (seg)

set_option autoImplicit false

namespace Http1Rfc

/-! ## `folded` -/

theorem ws_byte (b : U8) :
    (decide ((UScalar.cast .U16 b : U16) = UScalar.cast .U16 32#u8) ||
      decide ((UScalar.cast .U16 b : U16) = UScalar.cast .U16 9#u8)) = isWsp (specByte b) := by
  have hb := Wire.val_lt b
  have ofn : ∀ (k : Nat), k < 256 → (UInt8.ofNat b.val = UInt8.ofNat k ↔ b.val = k) := by
    intro k hk
    constructor
    · intro h
      have := congrArg UInt8.toNat h
      simp at this
      omega
    · intro h; rw [h]
  have key : (decide (b.val = 32) || decide (b.val = 9)) = isWsp (UInt8.ofNat b.val) := by
    unfold isWsp
    rw [show bSP = UInt8.ofNat 32 from rfl, show bHTAB = UInt8.ofNat 9 from rfl]
    have h1 : (UInt8.ofNat b.val == UInt8.ofNat 32) = decide (b.val = 32) := by
      rw [← decide_eq_decide.mpr (ofn 32 (by omega))]; rfl
    have h2 : (UInt8.ofNat b.val == UInt8.ofNat 9) = decide (b.val = 9) := by
      rw [← decide_eq_decide.mpr (ofn 9 (by omega))]; rfl
    rw [h1, h2]
  have e1 : ((UScalar.cast .U16 b : U16) = UScalar.cast .U16 32#u8) ↔ b.val = 32 := by
    constructor
    · intro h; have := congrArg UScalar.val h; rw [Http1Bridge.cast16_val, Http1Bridge.cast16_val] at this
      simpa using this
    · intro h; apply UScalar.eq_of_val_eq; rw [Http1Bridge.cast16_val, Http1Bridge.cast16_val, h]; rfl
  have e2 : ((UScalar.cast .U16 b : U16) = UScalar.cast .U16 9#u8) ↔ b.val = 9 := by
    constructor
    · intro h; have := congrArg UScalar.val h; rw [Http1Bridge.cast16_val, Http1Bridge.cast16_val] at this
      simpa using this
    · intro h; apply UScalar.eq_of_val_eq; rw [Http1Bridge.cast16_val, Http1Bridge.cast16_val, h]; rfl
  rw [decide_eq_decide.mpr e1, decide_eq_decide.mpr e2, key]
  rfl

/-- `folded`: a line after the first starts with SP or HTAB, as the lines'
first octets say. -/
theorem folded_loop_spec (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (fls : List Bytes) (hn : fls.length = count.val)
    (hk : ∀ k, k < count.val → ∃ r, rows.val[k]? = some r ∧ r.start.val < bytes.val.length ∧
      startsWs (fls[k]?.getD []) = isWsp (specByte (bytes.val[r.start.val]?.getD 0#u8))) :
    ∀ (n : Nat) (found : Bool) (i : Usize), count.val - i.val = n → i.val ≤ count.val →
      http1.decoder.folded_loop bytes rows count found i =
        ok (found || (fls.drop i.val).any startsWs) := by
  intro n
  induction n with
  | zero =>
    intro found i hn0 hic
    rw [Http1DecoderBody.folded_loop_eq]
    have hc : ¬ (i < count) := by intro h; have : i.val < count.val := h; omega
    simp only [hc, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro found i hn0 hic
    have hi : i.val < count.val := by omega
    obtain ⟨r, hr, hrs, hws⟩ := hk i.val hi
    rw [Http1DecoderBody.folded_loop_eq]
    have hc : i < count := hi
    simp only [hc, ↓reduceIte, Http1Bridge.Head.row_eq, hr, Option.getD_some, lift, bind_ok]
    have hsv : (UScalar.cast .Usize r.start : Usize).val = r.start.val :=
      Http1Bridge.Field.cast_usize_u32 _
    rw [Http1Bridge.at_lt bytes _ (by rw [hsv]; exact hrs)]
    simp only [bind_ok]
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Http1Bridge.wadd_val _ _ (by
        have hcm : count.val ≤ Usize.max := by scalar_tac
        simp; omega)
    rw [ih _ _ (by rw [hi1]; omega) (by rw [hi1]; omega), hi1]
    congr 1
    rw [List.drop_eq_getElem_cons (i := i.val) (l := fls) (by omega), List.any_cons]
    have hb : (bytes.val[r.start.val]?.getD 0#u8) = bytes.val[(UScalar.cast .Usize r.start : Usize).val]'(by
        rw [hsv]; exact hrs) := by
      simp only [hsv, List.getElem?_eq_getElem hrs, Option.getD_some]
    have hf : fls[i.val]?.getD [] = fls[i.val]'(by omega) := by
      simp [List.getElem?_eq_getElem (show i.val < fls.length by omega)]
    rw [← hf, hws, hb, ← ws_byte]
    cases found <;> simp [Bool.or_assoc]

theorem folded_spec (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (fls : List Bytes) (hn : fls.length = count.val)
    (hk : ∀ k, k < count.val → ∃ r, rows.val[k]? = some r ∧ r.start.val < bytes.val.length ∧
      startsWs (fls[k]?.getD []) = isWsp (specByte (bytes.val[r.start.val]?.getD 0#u8))) :
    http1.decoder.folded bytes rows count = ok ((fls.drop 1).any startsWs) := by
  unfold http1.decoder.folded
  by_cases h0 : count.val = 0
  · have : fls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [Http1DecoderBody.folded_loop_eq]
    have hc : ¬ ((1#usize : Usize) < count) := by
      intro h; have : (1#usize : Usize).val < count.val := h; simp at this; omega
    simp [hc]
  · rw [folded_loop_spec bytes rows count fls hn hk _ false 1#usize rfl (by simp; omega)]
    simp

theorem startsWs_seg (l : List U8) {s e : Nat} (hse : s ≤ e) (he : e < l.length)
    (hcr : l[e]? = some 13#u8) :
    startsWs (seg l s e) = isWsp (specByte (l[s]?.getD 0#u8)) := by
  have hs : s < l.length := by omega
  rw [List.getElem?_eq_getElem hs, Option.getD_some, ← ws_byte]
  apply Bool.eq_iff_iff.mpr
  rw [← Http1Bridge.Unfold.ws_first l hse he hcr, Http1Bridge.at16_lt l s hs]
  simp

/-! ## Lines with no obs-fold -/

theorem unfoldGo_fit : ∀ (ls : List Bytes) (acc cur : Bytes),
    ((unfoldGo acc cur ls).map List.length).sum + (unfoldGo acc cur ls).length ≤
      acc.length + cur.length + 1 + (ls.map List.length).sum + ls.length
  | [], acc, cur => by simp [unfoldGo]
  | l :: ls, acc, cur => by
    by_cases hw : startsWs l = true
    · simp only [unfoldGo, hw, ↓reduceIte]
      have ih := unfoldGo_fit ls (acc ++ dropWsRight cur ++ [bSP]) (dropWsLeft l)
      have h1 := Http1Bridge.Field.dropWsRight_length cur
      have h2 := Http1Bridge.Unfold.dropWsLeft_length l
      have h3 : 1 ≤ (l.takeWhile isWsp).length := by
        cases l with
        | nil => simp [startsWs] at hw
        | cons x t =>
          simp only [startsWs] at hw
          simp [hw]
      have h4 := Http1Bridge.Field.takeWhile_length_le isWsp l
      simp only [List.length_append, List.map_cons, List.sum_cons, List.length_cons,
        List.length_nil] at ih ⊢
      omega
    · simp only [unfoldGo, hw, Bool.false_eq_true, ↓reduceIte]
      have ih := unfoldGo_fit ls [] l
      simp only [List.length_append, List.length_nil, List.map_cons, List.sum_cons,
        List.length_cons, Nat.zero_add] at ih ⊢
      omega

/-- Replacing obs-folds makes the lines, with one octet for each, no longer. -/
theorem unfoldLines_fit (fls : List Bytes) :
    ((unfoldLines fls).map List.length).sum + (unfoldLines fls).length ≤
      (fls.map List.length).sum + fls.length := by
  cases fls with
  | nil => simp [unfoldLines]
  | cons l ls =>
    have := unfoldGo_fit ls [] l
    simp only [unfoldLines, List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at this ⊢
    omega

theorem unfoldGo_plain : ∀ (ls : List Bytes) (acc cur : Bytes), (∀ l ∈ ls, startsWs l = false) →
    unfoldGo acc cur ls = (acc ++ cur) :: ls
  | [], _, _, _ => rfl
  | l :: ls, acc, cur, h => by
    have hl := h l (List.mem_cons_self ..)
    simp only [unfoldGo, hl, Bool.false_eq_true, ↓reduceIte]
    rw [unfoldGo_plain ls [] l (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- With no line after the first starting with whitespace, replacing the
obs-folds leaves the lines as they are. -/
theorem unfoldLines_plain (fls : List Bytes) (h : (fls.drop 1).any startsWs = false) :
    unfoldLines fls = fls := by
  cases fls with
  | nil => rfl
  | cons l ls =>
    simp only [List.drop_succ_cons, List.drop_zero, List.any_eq_false] at h
    simp only [unfoldLines]
    rw [unfoldGo_plain ls [] l (fun x hx => by simpa using h x hx)]
    rfl

/-! ## The scanner's rows of a response head -/

theorem specByte_cr {b : U8} (h : specByte b = bCR) : b = 13#u8 :=
  Http1ChunkLine.specByte_inj (by rw [h]; rfl)

/-- The scanner and its rows, as the reference of the lines says, once it
ended a response head after `nn` octets: the octets hold a complete head of
the start-line `st` and the field lines `fls`, the start-line row is at 0
and marked clean exactly when its octets are field-value octets, and row
`k` holds field line `k` at `|st| + 2 + off fls k`, a CR after it. -/
theorem clt_scanned (lim : Limits) (ch : Choices) (h0 : ch.emptyLinesBeforeResponse = 0)
    (bytes : Slice U8) (sc : http1.lines.Scanner) (rows : Slice http1.lines.Row) (nn : Nat)
    (hscan : HeadScanned (cltB lim) (sb bytes) sc rows)
    (hout : (ref (cltB lim) (sb bytes)).out = .done nn)
    (h32 : respMax lim < 4294967296) :
    ∃ st fls, headOf ch false (sb bytes) = .complete st fls ((sb bytes).drop nn) ∧
      nn = st.length + 2 + (joinLines fls).length + 2 ∧ nn ≤ respMax lim ∧
      nn ≤ bytes.val.length ∧
      sc.started = true ∧ sc.start.start.val = 0 ∧ sc.start.end.val = st.length ∧
      sc.start.clean = st.all valueOctet ∧ sc.count.val = fls.length ∧
      ∀ k (hk : k < fls.length), ∃ r, rows.val[k]? = some r ∧
        r.start.val = st.length + 2 + off fls k ∧ r.end.val = r.start.val + fls[k].length ∧
        r.next.val = 0 ∧ r.clean = fls[k].all valueOctet ∧
        bytes.val[r.end.val]? = some 13#u8 ∧ seg bytes.val r.start.val r.end.val = fls[k] := by
  have hlen : (sb bytes).length = bytes.val.length := sb_length bytes
  unfold cltB at hscan hout
  obtain ⟨st, hst, hc, hpos⟩ := clt_lines (respLim lim) Usize.max ch h0 (sb bytes) nn hout
  obtain ⟨hnw, hset, -⟩ := clt_done (respLim lim) Usize.max ch h0 (sb bytes) nn hout
  obtain ⟨-, hW2, -, -, -, -⟩ := srv_lines (cltLB (respLim lim) Usize.max) (sb bytes)
  -- the head ends within the limit
  obtain ⟨k, v, hfk⟩ := first_of_done (cltLB (respLim lim) Usize.max) (sb bytes) nn (Or.inl hout)
  have hks : k = nn := by rw [← settledAt_some hfk]; exact hset
  subst hks
  obtain ⟨h1, h2, -, h4⟩ := (first_some_iff _ _ _ _).mp hfk
  have hle := clt_unsettled_le (respLim lim) Usize.max (sb bytes) (k - 1) (by omega)
    (fun i hi1 hi2 => h4 i hi1 (by omega))
  have hkm : k ≤ respMax lim := by simp [respLim] at hle; unfold respMax; omega
  generalize hF : (ref (cltLB (respLim lim) Usize.max) (sb bytes)).fields = F at hc hpos hW2
  have hwl := hc
  rw [headOf_client ch h0, scanHead_complete_iff] at hwl
  obtain ⟨-, -, hw⟩ := hwl
  have hkl : k = st.length + 2 + (joinLines (F.map Prod.snd)).length + 2 := by
    have := congrArg List.length hw
    simp only [List.length_append, List.length_cons, List.length_drop] at this
    omega
  refine ⟨st, F.map Prod.snd, hc, hkl, hkm, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hscan.started (by rw [hst]; rfl)
  · obtain ⟨h, -⟩ := hscan.start 0 st hst
    rw [h]; simp [rowM]
  · obtain ⟨-, h, -⟩ := hscan.start 0 st hst
    rw [h]; simp only [rowM, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨-, -, h, -⟩ := hscan.start 0 st hst
    rw [h]; rfl
  · rw [hscan.count, hF, List.length_map]
  · intro i hi
    have hi' : i < F.length := by simpa using hi
    obtain ⟨hpo, hcr⟩ := hpos i hi'
    have hri := hscan.rows i (by rw [hF]; exact hi')
    simp only [hF] at hri hpo hcr
    obtain ⟨hix, r1, r2, r3, -, -, -, -, r8, -⟩ := hri
    have hfi : (F.map Prod.snd)[i] = F[i].2 := by simp
    have hmem : F[i] ∈ F := List.getElem_mem hi'
    have hoff : off (F.map Prod.snd) i + F[i].2.length + 2 ≤ (joinLines (F.map Prod.snd)).length := by
      have := off_succ (F.map Prod.snd) i hi
      rw [hfi] at this
      rw [← this, off_eq_join, join_take_drop (F.map Prod.snd) (i + 1)]; omega
    have hlt : st.length + 2 + off (F.map Prod.snd) i + F[i].2.length < 4294967296 := by omega
    have hseg := (hW2 F[i].1 F[i].2 (by rw [Prod.mk.eta]; exact hmem)).2
    refine ⟨rows.val[i]'(by simpa using hix), List.getElem?_eq_getElem _, ?_, ?_, r8, ?_, ?_, ?_⟩
    · rw [r1]; simp only [rowM]; rw [hpo]; simp only; exact Nat.mod_eq_of_lt (by omega)
    · rw [r2, r1]; simp only [rowM]; rw [hpo]; simp only [hfi]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [r3]; simp only [rowM, hfi]; rfl
    · rw [r2]; simp only [rowM]; rw [hpo]; simp only
      rw [Nat.mod_eq_of_lt (by omega)]
      rw [hpo] at hcr
      simp only [Http1Bridge.sb, specBytes, List.getElem?_map] at hcr
      cases hb : bytes.val[st.length + 2 + off (F.map Prod.snd) i + F[i].2.length]? with
      | none => rw [hb] at hcr; cases hcr
      | some b =>
        rw [hb] at hcr
        simp only [Option.map_some, Option.some.injEq] at hcr
        rw [specByte_cr hcr]
    · rw [r1, r2]; simp only [rowM]; rw [hpo]; simp only [hfi]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hpo] at hseg
      simp only at hseg
      rw [Http1Bridge.Field.seg_eq _ (by omega) (by rw [← hlen]; omega)]
      refine Eq.trans ?_ hseg
      rw [List.take_drop]
      simp [Http1Bridge.sb, specBytes, List.map_take]

theorem off_line_le (fls : List Bytes) (k : Nat) (hk : k < fls.length) :
    off fls k + fls[k].length + 2 ≤ (joinLines fls).length := by
  rw [← off_succ fls k hk, off_eq_join, join_take_drop fls (k + 1)]
  omega

/-- The rows `clt_scanned` gives are the lines `unfold` reads (`Lines`) in any
octets `B0` that agree with the head's octets up to its end, the last of
them ending before the head does, the first right after the start-line. -/
theorem resp_lines (B0 : List U8) (R0 : List http1.lines.Row) (count : Nat) (st : Bytes)
    (fls : List Bytes) (nn : Nat) (bytes : List U8)
    (hcnt : fls.length = count) (hR : count ≤ R0.length)
    (hrow : ∀ k (hk : k < fls.length), ∃ r, R0[k]? = some r ∧
      r.start.val = st.length + 2 + off fls k ∧ r.end.val = r.start.val + fls[k].length ∧
      r.next.val = 0 ∧ r.clean = fls[k].all valueOctet ∧
      bytes[r.end.val]? = some 13#u8 ∧ seg bytes r.start.val r.end.val = fls[k])
    (hnn : nn = st.length + 2 + (joinLines fls).length + 2) (hnb : nn ≤ bytes.length)
    (hB0 : ∀ j, j < nn → B0[j]? = bytes[j]?) (hB0l : nn ≤ B0.length)
    (hbig : nn ≤ Usize.max) :
    Http1Bridge.Unfold.Lines B0 R0 count fls ∧ (0 < count → Http1Bridge.Unfold.lastEnd R0 count < nn) ∧
      (0 < count → Http1Bridge.Unfold.firstStart R0 = st.length + 2) := by
  have hend : ∀ k (hk : k < fls.length) r, R0[k]? = some r →
      r.start.val = st.length + 2 + off fls k → r.end.val = r.start.val + fls[k].length →
      r.end.val + 2 < nn := by
    intro k hk r _ h1 h2
    have := off_line_le fls k hk
    omega
  have room : ∀ k, k < count → ∀ r, R0[k]? = some r → r.end.val + 2 ≤ Usize.max := by
    intro k hk r atRow
    obtain ⟨row, hr, hs, he, _⟩ := hrow k (by omega)
    rw [atRow] at hr
    cases hr
    exact (hend k (by omega) _ atRow hs he).le.trans hbig
  refine ⟨⟨hR, hcnt, fun k hk => ?_, fun k hk => ?_, room⟩, ?_, fun h0 => ?_⟩
  · obtain ⟨r, hr, h1, h2, h3, h4, h5, h6⟩ := hrow k (by omega)
    have he := hend k (by omega) r hr h1 h2
    have hsegB : seg B0 r.start.val r.end.val = seg bytes r.start.val r.end.val :=
      Http1Bridge.Unfold.seg_congr (by omega) (by omega) (by omega)
        (fun p _ hp => hB0 p (by omega))
    refine ⟨r, hr, by omega, by omega, by rw [hB0 _ (by omega)]; exact h5, h3, ?_, ?_⟩
    · rw [hsegB, h6, List.getElem?_eq_getElem (by omega)]
    · rw [hsegB, h6, h4]
  · obtain ⟨r, hr, h1, h2, -⟩ := hrow k (by omega)
    obtain ⟨r', hr', h1', -⟩ := hrow (k + 1) (by omega)
    refine ⟨r, r', hr, hr', ?_⟩
    rw [h2, h1, h1', off_succ fls k (by omega)]
    omega
  · intro h0
    unfold Http1Bridge.Unfold.lastEnd
    obtain ⟨r, hr, h1, h2, -⟩ := hrow (count - 1) (by omega)
    rw [hr]
    simp only [Option.getD_some]
    have := hend (count - 1) (by omega) r hr h1 h2
    omega
  · obtain ⟨r, hr, h1, -⟩ := hrow 0 (by omega)
    unfold Http1Bridge.Unfold.firstStart
    rw [hr]
    simp [h1, off]

/-! ## `response_done` -/

theorem to_from_slice {α : Type} {n : Usize} (a : Std.Array α n) (s : Slice α)
    (h : s.val.length = n.val) : Array.to_slice (Array.from_slice a s) = s :=
  Slice.ext _ _ (by rw [Array.val_to_slice, Array.from_slice_val a s h])

/-- `enter` keeps what a response head left in the decoder. -/
theorem enter_keeps {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : http1.decoder.Step)
    (P : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Prop)
    (h : ∀ d1 o1, o1.event = out.event → o1.consumed = out.consumed →
      d1.response = d.response → d1.fields = d.fields →
      d1.rows = d.rows → d1.buffer = d.buffer → d1.filled = d.filled →
      d1.buffered = d.buffered → d1.origin = d.origin → P d1 o1) :
    ∃ d1 o1, http1.decoder.Decoder.enter d kind out = ok (d1, o1) ∧ P d1 o1 := by
  cases kind <;>
    simp only [Http1DecoderBody.enter_eq, Http1DecoderBody.chunk_line_eq,
      Http1DecoderBody.chunk_line_new_eq, Std.bind_ok]
  case Length n =>
    split
    · exact ⟨_, _, rfl, h _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨_, _, rfl, h _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  all_goals exact ⟨_, _, rfl, h _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

theorem enter_eq {HEAD LINES : Usize} {d : http1.decoder.Decoder HEAD LINES}
    {kind : http1.head.BodyKind} {out : http1.decoder.Step}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.enter d kind out = ok (d1, o1)) :
    o1.event = out.event ∧ o1.consumed = out.consumed ∧ d1.response = d.response ∧
      d1.fields = d.fields ∧ d1.rows = d.rows ∧ d1.buffer = d.buffer ∧ d1.filled = d.filled ∧
      d1.buffered = d.buffered ∧ d1.origin = d.origin := by
  obtain ⟨d2, o2, he, hP⟩ := enter_keeps d kind out
    (fun d1 o1 => o1.event = out.event ∧ o1.consumed = out.consumed ∧ d1.response = d.response ∧
      d1.fields = d.fields ∧ d1.rows = d.rows ∧ d1.buffer = d.buffer ∧ d1.filled = d.filled ∧
      d1.buffered = d.buffered ∧ d1.origin = d.origin)
    (fun _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
  rw [he] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hP

theorem part_zero (l : Slice U8) (n : Usize) (hn : n.val ≤ l.val.length) :
    ∃ out, http1.class.part l 0#usize n = ok out ∧ out.val = l.val.take n.val := by
  obtain ⟨out, h, hv⟩ := Http1Bridge.part_spec l 0#usize n
  refine ⟨out, h, ?_⟩
  rw [hv]
  simp [Http1Bridge.range, hn]

/-- What `response_done` does to the head before `response_head` reads it:
`folded`, then the copy into the buffer and `unfold` when a line after the
first starts with whitespace. As the translation writes it. -/
def respFold {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (length : Usize) (b : Bool) :
    Result (Bool × Usize × Std.Array http1.lines.Row LINES × Std.Array U8 HEAD × Usize) := do
  if b
  then
    do
    let (b2, i1, a2) ←
      if self.buffered
      then ok (self.buffered, self.filled, self.buffer)
      else
        do
        let (s1, to_slice_mut_back) ←
          lift (Array.to_slice_mut self.buffer)
        let s2 ← http1.class.part rest 0#usize length
        let s3 ← http1.class.keep s1 0#usize s2
        let a3 := to_slice_mut_back s3
        ok (true, length, a3)
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
    let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut self.rows)
    let (count1, s3, s4) ← http1.head.unfold s1 s2 self.scanner.count
    let a3 := to_slice_mut_back1 s4
    let a4 := to_slice_mut_back s3
    ok (b2, i1, a3, a4, count1)
  else
    ok (self.buffered, self.filled, self.rows, self.buffer,
      self.scanner.count)

/-- What `response_head` is handed once `respFold` ran, whether the head was
unfolded or not: the start-line and the field lines with each obs-fold
replaced, as rows over the octets `Decoder::octets` names. -/
theorem resp_prep {HEAD LINES : Usize} (lim : Limits)
    (d : http1.decoder.Decoder HEAD LINES) (rest bytes bytes' : Slice U8) (nn : Usize)
    (b b1 : Bool) (i count' : Usize) (a : Std.Array http1.lines.Row LINES)
    (a1 : Std.Array U8 HEAD) (st : Bytes) (fls : List Bytes)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hfill : d.buffered = true → d.filled.val = nn.val)
    (hbv : b = (fls.drop 1).any startsWs)
    (hrest : d.buffered = false → bytes = rest)
    (hst : ((bytes.val.take d.scanner.start.end.val).drop d.scanner.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = st)
    (hcnt : d.scanner.count.val = fls.length)
    (hrow : ∀ k (hk : k < fls.length), ∃ r, (Array.to_slice d.rows).val[k]? = some r ∧
      r.start.val = st.length + 2 + off fls k ∧ r.end.val = r.start.val + fls[k].length ∧
      r.next.val = 0 ∧ r.clean = fls[k].all valueOctet ∧
      bytes.val[r.end.val]? = some 13#u8 ∧ seg bytes.val r.start.val r.end.val = fls[k])
    (hnn : nn.val = st.length + 2 + (joinLines fls).length + 2) (hnm : nn.val ≤ respMax lim)
    (hnb : nn.val ≤ bytes.val.length)
    (hse : d.scanner.start.end.val = st.length)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hbr : respFold d rest nn b = ok (b1, i, a, a1, count'))
    (hbytes' : (if b1 then http1.class.part (Array.to_slice a1) 0#usize i else ok rest) =
      ok bytes') :
    d.scanner.start.end.val ≤ bytes'.val.length ∧
    ((bytes'.val.take d.scanner.start.end.val).drop d.scanner.start.start.val).map
      (fun b : U8 => UInt8.ofNat b.val) = st ∧
    count'.val ≤ (Array.to_slice a).val.length ∧ count'.val < 2 ^ 32 ∧
    (unfoldLines fls).length = count'.val ∧
    (∀ k, k < count'.val → ∃ row, (Array.to_slice a).val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes'.val.length ∧ row.next.val = 0 ∧
      (unfoldLines fls)[k]? = some (((bytes'.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes'.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x)) ∧
    (d.buffered = true → b1 = true)  := by
  unfold respFold at hbr
  simp only [lift, bind_ok] at hbr
  cases hbb : b
  · -- no obs-fold: the scanner's rows, over the octets read
    rw [hbb] at hbr
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbr
    have hbb' : (fls.drop 1).any startsWs = false := by rw [← hbv, hbb]
    rw [unfoldLines_plain fls hbb']
    have hb' : bytes' = bytes := by
      rw [hbytes] at hbytes'
      simp only [ok.injEq] at hbytes'
      exact hbytes'.symm
    subst hb'
    have hfl : fls.length ≤ nn.val := by
      have := fields_fit fls
      have : fls.length ≤ (fls.map List.length).sum + fls.length := Nat.le_add_left _ _
      omega
    refine ⟨by omega, hst, ?_, by omega, hcnt.symm, fun k hk => ?_, fun hb => hb⟩
    · rcases Nat.eq_zero_or_pos fls.length with hz | hz
      · omega
      · obtain ⟨r, hr, -⟩ := hrow (fls.length - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp hr).1
        omega
    · obtain ⟨r, hr, h1, h2, h3, h4, h5, h6⟩ := hrow k (by omega)
      have he : r.end.val < bytes'.val.length := (List.getElem?_eq_some_iff.mp h5).1
      rw [Fold.seg_map _ (by omega) (by omega)] at h6
      refine ⟨r, hr, by omega, by omega, h3, ?_, ?_⟩
      · rw [h6, List.getElem?_eq_getElem (show k < fls.length by omega)]
      · rw [h6, h4]; rfl
  · -- an obs-fold: the head, in the buffer, unfolded there
    rw [hbb] at hbr
    simp only [↓reduceIte] at hbr
    have hbb' : (fls.drop 1).any startsWs = true := by rw [← hbv, hbb]
    have hc2 : 2 ≤ fls.length := by
      apply Nat.le_of_not_lt
      intro hlt
      rw [List.drop_eq_nil_of_le (show fls.length ≤ 1 by omega)] at hbb'
      simp at hbb'
    have hHl : (Array.to_slice d.buffer).val.length = HEAD.val := by
      simp [Array.to_slice]
    have hnH : nn.val ≤ HEAD.val := by omega
    -- the octets `unfold` is given
    rw [bind_ok_iff] at hbr
    obtain ⟨⟨b2, i1, a2⟩, hA, hbr⟩ := hbr
    have hA' : b2 = true ∧ i1 = nn ∧ ∀ j, j < nn.val → a2.val[j]? = bytes.val[j]? := by
      cases hbu : d.buffered
      · have hbr' := hrest hbu
        subst hbr'
        obtain ⟨s2', hs2', hs2v⟩ := part_zero bytes nn (by omega)
        obtain ⟨s3', hs3', hs3v⟩ := Http1Bridge.keep_spec (Array.to_slice d.buffer) 0#usize s2'
        have hs3l : s3'.val = bytes.val.take nn.val ++ d.buffer.val.drop nn.val := by
          rw [hs3v]
          unfold Http1Bridge.overwrite
          have : (0#usize : Usize).val + s2'.val.length ≤ (Array.to_slice d.buffer).val.length := by
            rw [hs2v, hHl]; simp; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true this), hs2v]
          simp [Array.to_slice]
          omega
        simp only [hbu, Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut,
          Aeneas.Std.uncurry_apply_pair] at hA
        rw [bind_ok_iff] at hA
        obtain ⟨s2'', hs2'', hA⟩ := hA
        rw [hs2'] at hs2''
        simp only [ok.injEq] at hs2''
        subst hs2''
        rw [bind_ok_iff] at hA
        obtain ⟨s3'', hs3'', hA⟩ := hA
        rw [hs3'] at hs3''
        simp only [ok.injEq] at hs3''
        subst hs3''
        simp only [ok.injEq, Prod.mk.injEq] at hA
        obtain ⟨rfl, rfl, rfl⟩ := hA
        refine ⟨rfl, rfl, fun j hj => ?_⟩
        rw [Array.from_slice_val d.buffer s3' (by rw [hs3l]; simp; omega), hs3l,
          List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
      · have hf := hfill hbu
        have hfe : d.filled = nn := UScalar.eq_of_val_eq hf
        simp only [hbu, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hA
        obtain ⟨rfl, rfl, rfl⟩ := hA
        refine ⟨rfl, hfe, fun j hj => ?_⟩
        simp only [hbu, ↓reduceIte] at hbytes
        obtain ⟨x, hx, hxv⟩ := part_zero (Array.to_slice d.buffer) d.filled (by rw [hHl]; omega)
        rw [hx] at hbytes
        simp only [ok.injEq] at hbytes
        subst hbytes
        rw [hxv, List.getElem?_take_of_lt (by omega), Array.val_to_slice]
    obtain ⟨hb2, hi1, hag⟩ := hA'
    subst b2
    subst i1
    simp only [Array.to_slice_mut, Aeneas.Std.uncurry_apply_pair] at hbr
    -- the lines `unfold` reads
    have hA2 : (Array.to_slice a2).val.length = HEAD.val := by
      simp [Array.to_slice]
    obtain ⟨hL, hlast, hfirst⟩ := resp_lines (Array.to_slice a2).val
      (Array.to_slice d.rows).val d.scanner.count.val st fls nn.val bytes.val hcnt.symm
      (by
        rcases Nat.eq_zero_or_pos fls.length with hz | hz
        · omega
        · obtain ⟨r, hr, -⟩ := hrow (fls.length - 1) (by omega)
          have := (List.getElem?_eq_some_iff.mp hr).1
          omega)
      hrow hnn hnb (fun j hj => by rw [Array.val_to_slice]; exact hag j hj)
      (by rw [hA2]; omega) (usize_le nn)
    obtain ⟨kept, bytes3, rows3, hunf, hbl3, hkept, hdone, htop, hbot, hrl3⟩ :=
      Http1Bridge.Unfold.unfold_spec (Array.to_slice a2) (Array.to_slice d.rows) d.scanner.count
        fls hL
    rw [hunf] at hbr
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbr
    have hlast' := hlast (by omega)
    have hfirst' := hfirst (by omega)
    have hb3 : bytes3.val.length = HEAD.val := by rw [hbl3, hA2]
    have hr3 : rows3.val.length = LINES.val := by
      rw [hrl3]; simp [Array.to_slice]
    have ha1 : (Array.to_slice (Array.from_slice a2 bytes3)).val = bytes3.val := by
      rw [Array.val_to_slice, Array.from_slice_val a2 bytes3 hb3]
    have ha : (Array.to_slice (Array.from_slice d.rows rows3)).val = rows3.val := by
      rw [Array.val_to_slice, Array.from_slice_val d.rows rows3 hr3]
    -- the octets `response_head` reads: the unfolded head
    simp only [↓reduceIte] at hbytes'
    obtain ⟨x, hx, hxv⟩ := part_zero (Array.to_slice (Array.from_slice a2 bytes3)) nn
      (by rw [ha1, hb3]; omega)
    rw [hx] at hbytes'
    simp only [ok.injEq] at hbytes'
    subst hbytes'
    rw [ha1] at hxv
    have hxl : x.val.length = nn.val := by rw [hxv]; simp; omega
    have hkf : kept.val ≤ fls.length := by
      rw [hkept]; exact Fold.unfoldLines_length fls
    have hfl' : fls.length ≤ nn.val := by
      have := fields_fit fls
      have : fls.length ≤ (fls.map List.length).sum + fls.length := Nat.le_add_left _ _
      omega
    refine ⟨by rw [hxl]; omega, ?_, ?_, by omega, hkept.symm, fun k hk => ?_, fun _ => rfl⟩
    · -- the start-line is before the first line, which `unfold` leaves as it was
      refine Eq.trans ?_ hst
      congr 2
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_take, List.getElem?_take]
      split_ifs with hj
      · rw [hxv, List.getElem?_take_of_lt (by omega), hbot j (by omega), Array.val_to_slice]
        exact hag j (by omega)
      · rfl
    · rw [ha, hr3]
      have := hcnt
      have : d.scanner.count.val ≤ (Array.to_slice d.rows).val.length := hL.count_le
      simp [Array.to_slice] at this
      omega
    · obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := hdone k hk
      obtain ⟨r', hr', h6⟩ := htop k hk
      rw [hr] at hr'
      simp only [Option.some.injEq] at hr'
      subst hr'
      have h6' : r.end.val ≤ nn.val := by omega
      have hseg : Http1Bridge.Field.seg bytes3.val r.start.val r.end.val =
          ((x.val.take r.end.val).drop r.start.val).map (fun b : U8 => UInt8.ofNat b.val) := by
        rw [Fold.seg_map _ h1 h2, hxv, List.take_take, Nat.min_eq_left h6']
      refine ⟨r, by rw [ha]; exact hr, h1, by rw [hxl]; exact h6', h3, ?_, ?_⟩
      · rw [h4, hseg]
      · rw [h5, hseg]; rfl

/-- `response_done` on what the scanner found in the octets `bytes`, the
first octets of `P`, with `ref` of the lines the same on both: the step
reports `ResponseHead` or `RejectedResponse`, and `ResponseHead` exactly when
`P` begins with a head the client reads; the decoder then holds that head
as the spec reads it, over the octets `Decoder::octets` names. -/
theorem response_done_step {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true) (h0 : ch.emptyLinesBeforeResponse = 0)
    (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8) (out : http1.decoder.Step)
    (found : http1.lines.Found) (P : Bytes) (m : Slice U8)
    (hout : outOf found = (ref (cltB lim) P).out)
    (hend : ∀ nn, found = .End nn → ∃ bytes k,
      (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
        else ok rest) = ok bytes ∧
      sb bytes = P.take k ∧ ref (cltB lim) (P.take k) = ref (cltB lim) P ∧
      HeadScanned (cltB lim) (sb bytes) d.scanner (Array.to_slice d.rows) ∧
      (d.buffered = true → d.filled.val = nn.val))
    (hask : http1.head.asked m = ok d.asked)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    {d' : http1.decoder.Decoder HEAD LINES} {o : http1.decoder.Step}
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d', o)) :
    (o.event = some .ResponseHead ∨ ∃ e, o.event = some (.RejectedResponse e)) ∧
    o.consumed = out.consumed ∧ d'.origin = d.origin ∧ (d.buffered = true → d'.buffered = true) ∧
    (o.event = some .ResponseHead ↔ ∃ sl fs kind ah, ClientHead lim ch (sb m) P sl fs kind ah) ∧
    (o.event = some .ResponseHead → ∀ sl fs kind ah, ClientHead lim ch (sb m) P sl fs kind ah →
      ∃ bytes', (if d'.buffered then http1.class.part (Array.to_slice d'.buffer) 0#usize d'.filled
        else ok rest) = ok bytes' ∧
        ResponseHeadReads ch bytes' d'.response (Array.to_slice d'.rows) sl fs kind ∧
        d'.fields.val = fs.length) := by
  have hU : respMax lim ≤ Usize.max := by
    have := HEAD.hBounds; scalar_tac
  rw [Http1DecoderBody.response_done_eq] at h
  cases found with
  | End nn =>
    obtain ⟨bytes, k, hbytes, hW, href, hscan, hfill⟩ := hend nn rfl
    -- the head's lines, as the reference of the lines says
    have hdn : (ref (cltB lim) (sb bytes)).out = .done nn.val := by
      rw [hW, href, ← hout]; rfl
    obtain ⟨st, fls, hc, hnn, hnm, hnb, hstarted, hs0, hse, hscl, hcnt, hrow⟩ :=
      clt_scanned lim ch h0 bytes d.scanner (Array.to_slice d.rows) nn.val hscan hdn h32
    simp only at h
    rw [bind_ok_iff] at h
    obtain ⟨rest1, hrest1, h⟩ := h
    have hr1 : rest1 = bytes := by
      cases hb : d.buffered
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrest1 hbytes
        rw [← hrest1, hbytes]
      · simp only [hb, ↓reduceIte, lift, bind_ok] at hrest1 hbytes
        rw [hrest1] at hbytes
        simp only [ok.injEq] at hbytes
        exact hbytes
    subst rest1
    simp only [lift, bind_ok] at h
    rw [bind_ok_iff] at h
    obtain ⟨b, hb, h⟩ := h
    rw [bind_ok_iff] at h
    obtain ⟨⟨b1, i, a, a1, count'⟩, hbr, h⟩ := h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    rw [bind_ok_iff] at h
    obtain ⟨bytes', hbytes', h⟩ := h
    simp only [Array.to_slice_mut, Aeneas.Std.uncurry_apply_pair] at h
    rw [bind_ok_iff] at h
    obtain ⟨⟨read, s2, rh⟩, hrh, h⟩ := h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    -- `folded`
    have hbv : b = (fls.drop 1).any startsWs := by
      rw [folded_spec bytes (Array.to_slice d.rows) d.scanner.count fls hcnt.symm (fun k hk => by
        obtain ⟨r, hr, h1, h2, -, -, h5, h6⟩ := hrow k (by omega)
        have he : r.end.val < bytes.val.length := (List.getElem?_eq_some_iff.mp h5).1
        refine ⟨r, hr, by omega, ?_⟩
        rw [List.getElem?_eq_getElem (show k < fls.length by omega), Option.getD_some, ← h6]
        exact startsWs_seg bytes.val (by omega) he h5)] at hb
      simp only [ok.injEq] at hb
      exact hb.symm
    -- the octets the head was read from
    have hbl : bytes.val.length = nn.val ∨ d.buffered = false := by
      cases hbu : d.buffered
      · exact Or.inr rfl
      · left
        simp only [hbu, ↓reduceIte] at hbytes
        obtain ⟨x, hx, hxv⟩ := part_zero (Array.to_slice d.buffer) d.filled (by
          have := hfill hbu
          simp [Array.to_slice]; have := d.buffer.property; omega)
        rw [hx] at hbytes
        simp only [ok.injEq] at hbytes
        subst hbytes
        rw [hxv, hfill hbu]
        simp [Array.to_slice]
        have := d.buffer.property
        omega
    have hrest : d.buffered = false → bytes = rest := by
      intro hbu
      simp only [hbu, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hbytes
      exact hbytes.symm
    have hst : ((bytes.val.take d.scanner.start.end.val).drop d.scanner.start.start.val).map
        (fun b : U8 => UInt8.ofNat b.val) = st := by
      rw [hs0, hse]
      have hw := hc
      rw [headOf_client ch h0, scanHead_complete_iff] at hw
      obtain ⟨-, -, hw⟩ := hw
      have := congrArg (List.take st.length) hw
      rw [List.take_left' rfl] at this
      simp only [Http1Bridge.sb, specBytes, ← List.map_take] at this
      simp only [List.drop_zero]
      exact this
    have hfitF : (fls.map List.length).sum + fls.length ≤ nn.val := by
      have := fields_fit fls
      omega
    have hUL := unfoldLines_fit fls
    -- what `response_head` is handed, whether the head was unfolded or not
    have prep := resp_prep lim d rest bytes bytes' nn b b1 i count' a a1 st fls hbytes hfill
      hbv hrest hst hcnt hrow hnn hnm hnb hse hroom h32
      (by unfold respFold; simp only [lift, bind_ok]; exact hbr) hbytes'
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := prep
    have hUs : nn.val ≤ Usize.max := by omega
    obtain ⟨res, rows', read', hres, hiff, hreads⟩ := response_head_reads ch hC hka bytes'
      d.scanner (Array.to_slice a) count' m d.asked d.response st fls hask (by rw [hs0]; omega)
      hp1 hp2 hscl hp3 hp4 hp5 hp6 (by omega)
    rw [hres] at hrh
    simp only [ok.injEq, Prod.mk.injEq] at hrh
    obtain ⟨rfl, rfl, rfl⟩ := hrh
    -- the head in the words of all of `P`
    have hnk : nn.val ≤ k := by
      have := congrArg List.length hW
      rw [sb_length, List.length_take] at this
      omega
    have hhead : headOf ch false P = .complete st fls (P.drop nn.val) := by
      have := headOf_complete_append ch false (sb bytes) (P.drop k) st fls _ hc
      rw [hW, List.take_append_drop, take_drop_append P hnk] at this
      exact this
    have hCH : ∀ sl fs kind ah, ClientHead lim ch (sb m) P sl fs kind ah ↔
        (ah = P.drop nn.val ∧ parseStatusLine st = some sl ∧ parseFieldsFold fls = some fs ∧
          framingF ch ⟨false, sb m, sl.code, fs⟩ = .ok kind ∧
          Http1Bridge.Head.overCountB kind = false) := by
      intro sl fs kind ah
      constructor
      · rintro ⟨start, fls', hc', hs, hf, hk, ho, -⟩
        rw [hhead] at hc'
        simp only [HeadScan.complete.injEq] at hc'
        obtain ⟨rfl, rfl, rfl⟩ := hc'
        exact ⟨rfl, hs, hf, hk, ho⟩
      · rintro ⟨rfl, hs, hf, hk, ho⟩
        refine ⟨st, fls, hhead, hs, hf, hk, ho, ?_⟩
        have hPl : nn.val ≤ P.length := by
          have := congrArg List.length hW
          rw [sb_length, List.length_take] at this
          omega
        rw [List.length_drop]
        omega
    cases res with
    | Ok u =>
      simp only at h
      obtain ⟨hev1, hcon1, hres1, hfi1, hro1, hbu1, hfil1, hbd1, hor1⟩ := enter_eq h
      simp only at hev1 hcon1 hres1 hfi1 hro1 hbu1 hfil1 hbd1 hor1
      obtain ⟨sl0, fs0, kind0, h1, h2, h3, h4⟩ := hiff.mp rfl
      refine ⟨Or.inl hev1, hcon1, hor1, fun hb => by rw [hbd1]; exact hp7 hb,
        ⟨fun _ => ⟨sl0, fs0, kind0, _, (hCH _ _ _ _).mpr ⟨rfl, h1, h2, h3, h4⟩⟩, fun _ => hev1⟩,
        fun _ sl fs kind ah hch => ?_⟩
      obtain ⟨-, hs, hf, hk, -⟩ := (hCH _ _ _ _).mp hch
      obtain ⟨hrd, hfl, hrl⟩ := hreads rfl sl fs kind hs hf hk
      refine ⟨bytes', by rw [hbu1, hfil1, hbd1]; exact hbytes', ?_, ?_⟩
      · rw [hres1, hro1, to_from_slice a rows' (by rw [hrl]; simp [Array.to_slice])]
        exact hrd
      · rw [hfi1, hfl]
    | Err e =>
      simp only [Http1DecoderBody.stop_eq, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Or.inr ⟨e, rfl⟩, rfl, rfl, fun hb => hp7 hb, ⟨fun hx => by simp at hx, ?_⟩,
        fun hx => by simp at hx⟩
      rintro ⟨sl, fs, kind, ah, hch⟩
      obtain ⟨-, hs, hf, hk, ho⟩ := (hCH _ _ _ _).mp hch
      have := hiff.mpr ⟨sl, fs, kind, hs, hf, hk, ho⟩
      cases this
  | _ =>
    simp only [Http1DecoderBody.stop_eq, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Or.inr ⟨_, rfl⟩, rfl, rfl, fun hb => hb, ⟨fun e => (by simp at e), ?_⟩,
      fun e => (by simp at e)⟩
    rintro ⟨sl, fs, kind, ah, hh⟩
    have := clientHead_done h0 hU hh
    rw [← hout] at this
    simp [outOf] at this

end Http1Rfc

#print axioms Http1Rfc.folded_spec
#print axioms Http1Rfc.unfoldLines_plain
#print axioms Http1Rfc.response_done_step
