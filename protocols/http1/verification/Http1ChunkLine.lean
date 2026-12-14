import Http1ChunkLine.State

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1Spec (Choices)

namespace Http1ChunkLine

/-! ## Runs

`run` takes the size digits, or the bytes that leave the reader as it is
(BWS, the rest of an extension name or value), and then a CRLF. Each part is
shown to leave the reader where feeding its bytes one at a time leaves it:
the scans by the class of bytes that keep the state, the digits by the same
pushes the byte transition makes, and the CRLF through the byte transition
itself. -/

theorem ws_has_spec (b : U8) :
    http1.chunk_line.Ws.Insts.Fictionet_codecAsciiClass.has b =
      ok (Http1Spec.isWsp (specByte b)) :=
  is_ws_spec b

theorem qdtext_has_spec (b : U8) :
    http1.chunk_line.Qdtext.Insts.Fictionet_codecAsciiClass.has b =
      ok (Http1Spec.isQdtext (specByte b)) :=
  is_qdtext_spec b

theorem zero_has_spec (b : U8) :
    http1.chunk_line.Zero.Insts.Fictionet_codecAsciiClass.has b = ok (decide (b = 48#u8)) := rfl

/-- The vectorizable hex test is the spec's HEXDIG. -/
theorem hex_has_spec (b : U8) :
    http1.chunk_line.Hex.Insts.Fictionet_codecAsciiClass.has b =
      ok (Http1NumeralFacts.isDigitOf 16 b) := by
  unfold http1.chunk_line.Hex.Insts.Fictionet_codecAsciiClass.has
  simp only [lift, bind_ok]
  congr 1
  rw [by_octet (fun b => (core.num.U8.wrapping_sub b 48#u8 < 10#u8) ||
    (core.num.U8.wrapping_sub (b ||| 32#u8) 97#u8 < 6#u8)) Http1Spec.isHexdig (by decide) b,
    ← Http1NumeralFacts.hexdig_octet, octet_specByte]

theorem settled_eq (n : http1.numeral.Numeral) :
    http1.numeral.Numeral.settled n = ok (n.seen && n.over) := rfl

theorem zeroable_eq (n : http1.numeral.Numeral) :
    http1.numeral.Numeral.zeroable n = ok (!n.over && decide (n.value = 0#u64)) := by
  unfold http1.numeral.Numeral.zeroable
  cases n.over <;> simp

theorem is_eq (o : Option U8) (w : U8) : http1.chunk_line.is o w = ok (decide (o = some w)) := by
  cases o <;> simp [http1.chunk_line.is]

theorem byte_on (st : ChunkLine) (b : U8) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b =
      http1.chunk_line.ChunkLine.on_byte st b := rfl

/-- The class of bytes that leave the reader as it is, off the size. -/
def idleClass (st : ChunkLine) : Option (U8 → Bool) :=
  match st.spot with
  | .Gap | .Semi | .NameGap | .Equals => some (fun b => Http1Spec.isWsp (specByte b))
  | .Name | .Word => some (fun b => Http1Spec.isTchar (specByte b))
  | .Quoted => some (fun b => Http1Spec.isQdtext (specByte b))
  | _ => none

theorem idle_spec (st : ChunkLine) (bytes : Slice U8) :
    ∃ n, http1.chunk_line.ChunkLine.idle st bytes = ok n ∧
      match idleClass st with
      | some pc => n.val = cnt pc bytes.val
      | none => n.val = 0 := by
  have hws := leading_spec http1.chunk_line.Ws.Insts.Fictionet_codecAsciiClass _ ws_has_spec bytes
  have htok := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass _ token_spec bytes
  have hqd := leading_spec http1.chunk_line.Qdtext.Insts.Fictionet_codecAsciiClass _
    qdtext_has_spec bytes
  cases hsp : st.spot <;>
    simp only [http1.chunk_line.ChunkLine.idle, hsp, idleClass] <;>
    first | exact hws | exact htok | exact hqd | exact ⟨_, rfl, rfl⟩

/-- Off the size, a byte whose spot stays leaves the reader as it is. -/
theorem take_keep (st : ChunkLine) (b : U8) (hb10 : ¬ b = 10#u8)
    (hadv : http1.chunk_line.advance st.spot b = ok st.spot)
    (hnb : st.spot ≠ .Bad) (hns : st.spot ≠ .Size) :
    http1.chunk_line.ChunkLine.take st b = ok st := by
  unfold http1.chunk_line.ChunkLine.take
  rw [if_f hb10, hadv]
  obtain ⟨spot, cr, cas, size, given, out⟩ := st
  simp only at hnb hns ⊢
  cases spot <;> simp_all [http1.chunk_line.is_bad]

/-- With no output and no CR waiting, a byte other than CR is taken. -/
theorem on_take (st : ChunkLine) (b : U8) (hg : st.given = false) (hc : st.cr = false)
    (h13 : ¬ b = 13#u8) :
    http1.chunk_line.ChunkLine.on_byte st b = http1.chunk_line.ChunkLine.take st b := by
  unfold http1.chunk_line.ChunkLine.on_byte
  simp only [hg, hc, Bool.false_eq_true, ↓reduceIte, h13]

/-- Off the size, a byte in the scanned class leaves the reader as it is. -/
theorem byte_idle {ch : Choices} {most : U64} {st : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most st (.running g false v)) {pc : U8 → Bool} (hpc : idleClass st = some pc)
    (b : U8) (hb : pc b = true) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b = ok st := by
  obtain ⟨_, _, hgiven, _, hspot, hcr, _, _⟩ := h
  have hsp : st.spot = spotTo g := by rw [← hspot, spotTo_of]
  have hkeep : F.adv g (specByte b) = g → specByte b ≠ Http1Spec.bCR →
      specByte b ≠ Http1Spec.bLF → g ≠ .size → g ≠ .bad →
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b = ok st := by
    intro hadv hcr' hlf hns hnb
    rw [byte_on, on_take st b hgiven hcr (by rw [lit13]; exact hcr')]
    apply take_keep st b (by rw [lit10]; exact hlf)
    · rw [advance_eq, hspot, hadv, hsp]
    · rw [hsp]; cases g <;> simp_all [spotTo]
    · rw [hsp]; cases g <;> simp_all [spotTo]
  unfold idleClass at hpc
  rw [hsp] at hpc
  cases g with
  | gap | semi | nameGap | equals =>
    simp only [spotTo, Option.some.injEq] at hpc
    subst hpc
    have hb' : Http1Spec.isWsp (specByte b) = true := hb
    refine hkeep ?_ ?_ ?_ (by simp) (by simp)
    · simp [Http1ChunkLineFacts.adv, hb']
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
  | extName | word =>
    simp only [spotTo, Option.some.injEq] at hpc
    subst hpc
    have hb' : Http1Spec.isTchar (specByte b) = true := hb
    refine hkeep ?_ ?_ ?_ (by simp) (by simp)
    · simp [Http1ChunkLineFacts.adv, Http1ChunkLineFacts.afterRun, hb']
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
  | quoted =>
    simp only [spotTo, Option.some.injEq] at hpc
    subst hpc
    have hb' : Http1Spec.isQdtext (specByte b) = true := hb
    have hq1 : (specByte b == Http1Spec.bDQUOTE) = false := by
      rw [beq_eq_false_iff_ne]; intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    have hq2 : (specByte b == Http1Spec.bBackslash) = false := by
      rw [beq_eq_false_iff_ne]; intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    refine hkeep ?_ ?_ ?_ (by simp) (by simp)
    · simp [Http1ChunkLineFacts.adv, hb', hq1, hq2]
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
  | size | start | escape | closed | bad => simp [spotTo] at hpc

/-- Feeding bytes each of which leaves the reader as it is leaves it as it is. -/
theorem feed_idle (st : ChunkLine) (hf : chunkLineParser.full st = false)
    (l : List U8) (hl : ∀ b ∈ l, chunkLineParser.byte st b = st) :
    chunkLineParser.feed st l = (st, []) := by
  induction l with
  | nil => simp [Parser.feed, CodecInputProofs.feed]
  | cons b l ih =>
    have hfeed : chunkLineParser.feed st (b :: l) =
        if chunkLineParser.full st then (st, b :: l)
        else chunkLineParser.feed (chunkLineParser.byte st b) l := by
      simp [Parser.feed, CodecInputProofs.feed]
    rw [hfeed, hf, hl b (by simp)]
    exact ih (fun x hx => hl x (by simp [hx]))

/-- A hex digit at the start or in the size moves to the size and pushes
the digit. -/
theorem on_digit (c : ChunkLine) (hg : c.given = false) (hc : c.cr = false)
    (hsp : c.spot = .Start ∨ c.spot = .Size) (b : U8)
    (hhex : Http1NumeralFacts.isDigitOf 16 b = true) (d : U8)
    (hd : http1.numeral.digit b 16#u64 = ok d) (n1 : http1.numeral.Numeral)
    (hn : http1.numeral.Numeral.push c.size (UScalar.cast .U64 d) 16#u64 = ok n1) :
    http1.chunk_line.ChunkLine.on_byte c b = ok { c with spot := .Size, size := n1 } := by
  have hx : Http1Spec.isHexdig (specByte b) = true := by
    rw [← Http1NumeralFacts.hexdig_octet, octet_specByte]; exact hhex
  have h13 : ¬ b = 13#u8 := by
    rw [lit13]; intro h; rw [h] at hx; exact absurd hx (by decide)
  have h10 : ¬ b = 10#u8 := by
    rw [lit10]; intro h; rw [h] at hx; exact absurd hx (by decide)
  rw [on_take c b hg hc h13]
  unfold http1.chunk_line.ChunkLine.take
  rw [if_f h10, advance_eq]
  have hadv : F.adv (spotOf c.spot) (specByte b) = .size := by
    rcases hsp with h | h <;> rw [h] <;>
      simp [spotOf, Http1ChunkLineFacts.adv, Http1ChunkLineFacts.afterRun, hx]
  rw [hadv]
  simp only [bind_ok, is_bad_eq, spotTo, spotOf, reduceCtorEq, decide_false, Bool.false_eq_true,
    ↓reduceIte, hd, lift, hn]

/-- The numeral's digit loop from `taken` reads the hex digits there with the
pushes the byte transition makes on them, so the reader ends where feeding
them leaves it. -/
theorem hex_feed (c : ChunkLine) (hg : c.given = false) (hc : c.cr = false)
    (hsp : c.spot = .Start ∨ c.spot = .Size) (v : Nat) (hh : Http1Numeral.Holds c.size v)
    (sl : Slice U8) (taken : Usize) (ht : taken.val ≤ sl.val.length) :
    ∃ n num, http1.numeral.Numeral.digits_loop c.size sl 16#u64 taken true = ok (n, num) ∧
      n.val = taken.val + (Http1Numeral.run 16 (sl.val.drop taken.val)).length ∧
      chunkLineParser.feed c (Http1Numeral.run 16 (sl.val.drop taken.val)) =
        (if n.val = taken.val then { c with size := num }
          else { c with spot := .Size, size := num }, []) := by
  generalize hk : sl.val.length - taken.val = k
  induction k using Nat.strong_induction_on generalizing c v taken with
  | _ k ih =>
    have hmax : sl.val.length ≤ Usize.max := by scalar_tac
    rw [http1.numeral.Numeral.digits_loop]
    by_cases hlt : taken.val < sl.val.length
    · have hget : sl.val[taken.val]? = some sl.val[taken.val] := by simp [hlt]
      have hdrop : sl.val.drop taken.val = sl.val[taken.val] :: sl.val.drop (taken.val + 1) := by
        simp
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        hget, bind_ok, ↓reduceIte]
      obtain ⟨d, hd, hdlt, hdval⟩ :=
        of_spec (Http1Numeral.digit_spec sl.val[taken.val] 16#u64 (Or.inr rfl))
      rw [hd]
      simp only [lift, bind_ok]
      by_cases hdig : Http1NumeralFacts.isDigitOf 16 sl.val[taken.val] = true
      · have hlt' : (UScalar.cast .U64 d) < 16#u64 := by
          have := hdlt.mpr hdig
          have hcast : (UScalar.cast .U64 d).val = d.val := U8.cast_U64_val_eq d
          scalar_tac
        simp only [hlt', ↓reduceIte]
        obtain ⟨n1, hn1, _, _, hh1⟩ := of_spec (Http1Numeral.push_spec c.size v
          (UScalar.cast .U64 d) 16#u64 (by decide) hh)
        rw [hn1]
        simp only [bind_ok]
        obtain ⟨t1, ht1e, ht1v⟩ := of_spec (UScalar.add_spec (x := taken) (y := 1#usize)
          (by scalar_tac))
        have ht1v : t1.val = taken.val + 1 := by simpa using ht1v
        rw [ht1e]
        simp only [bind_ok]
        have hstep := on_digit c hg hc hsp _ hdig d hd n1 hn1
        obtain ⟨n, num, hloop, hn, hfeed⟩ := ih (sl.val.length - (taken.val + 1)) (by omega)
          { c with spot := .Size, size := n1 } hg hc (Or.inr rfl) _ hh1 t1 (by omega)
          (by omega)
        refine ⟨n, num, hloop, ?_, ?_⟩
        · rw [hn, ht1v, hdrop]
          simp only [Http1Numeral.run, List.takeWhile_cons_of_pos hdig, List.length_cons]
          omega
        · rw [hdrop]
          simp only [Http1Numeral.run, List.takeWhile_cons_of_pos hdig]
          have hne : ¬ n.val = taken.val := by omega
          simp only [hne, ↓reduceIte]
          have hcons : chunkLineParser.feed c (sl.val[taken.val] ::
              (sl.val.drop (taken.val + 1)).takeWhile (Http1NumeralFacts.isDigitOf 16)) =
              chunkLineParser.feed { c with spot := .Size, size := n1 }
                ((sl.val.drop (taken.val + 1)).takeWhile (Http1NumeralFacts.isDigitOf 16)) := by
            have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
            have hb : chunkLineParser.byte c sl.val[taken.val] =
                { c with spot := .Size, size := n1 } :=
              byteMeaning_of_eq _ _ _ _ hstep
            simp [Parser.feed, CodecInputProofs.feed, hf, hb]
          rw [hcons]
          rw [ht1v] at hfeed
          rw [hfeed]
          split_ifs <;> rfl
      · have hge : ¬ (UScalar.cast .U64 d) < 16#u64 := by
          have hcast : (UScalar.cast .U64 d).val = d.val := U8.cast_U64_val_eq d
          have : ¬ d.val < 16 := fun h' => hdig (hdlt.mp h')
          scalar_tac
        simp only [hge, ↓reduceIte, Http1Numeral.digits_stop]
        refine ⟨taken, c.size, rfl, ?_, ?_⟩
        · rw [hdrop]; simp only [Http1Numeral.run, List.takeWhile_cons_of_neg hdig, List.length_nil, Nat.add_zero]
        · rw [hdrop]
          simp only [Http1Numeral.run, List.takeWhile_cons_of_neg hdig]
          simp [Parser.feed, CodecInputProofs.feed]
    · have hnone : sl.val[taken.val]? = none := by simp; omega
      have hdrop : sl.val.drop taken.val = [] := by simp; omega
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        hnone, bind_ok, ↓reduceIte, Http1Numeral.digits_stop]
      refine ⟨taken, c.size, rfl, ?_, ?_⟩
      · rw [hdrop]; simp [Http1Numeral.run]
      · rw [hdrop]; simp [Http1Numeral.run, Parser.feed, CodecInputProofs.feed]

/-- A digit leaves a size past the limit as it is. -/
theorem push_over (n : http1.numeral.Numeral) (d : U64) (hs : n.seen = true)
    (ho : n.over = true) : http1.numeral.Numeral.push n d 16#u64 = ok n := by
  unfold http1.numeral.Numeral.push
  rw [ho]
  simp only [↓reduceIte]
  obtain ⟨most', value, seen, over⟩ := n
  simp_all

/-- A zero leaves a size of zero, with a digit read, as it is. -/
theorem push_zero (n : http1.numeral.Numeral) (d : U64) (hd : d.val = 0) (ho : n.over = false)
    (hv : n.value = 0#u64) :
    ∃ n1, http1.numeral.Numeral.push n d 16#u64 = ok n1 ∧ n1 = { n with seen := true } := by
  have hh0 : Http1Numeral.Holds n 0 :=
    ⟨fun _ => ⟨ho, by rw [hv]; rfl⟩, fun h => absurd h (by omega)⟩
  obtain ⟨n', hn', hm, hs', hh⟩ := of_spec (Http1Numeral.push_spec n 0 d 16#u64 (by decide) hh0)
  refine ⟨n', hn', ?_⟩
  obtain ⟨hov', hval'⟩ := hh.1 (by omega)
  rw [hd] at hval'
  obtain ⟨most', value, seen, over⟩ := n
  obtain ⟨most'', value', seen', over'⟩ := n'
  simp only at hm hs' hov' hval' hv ho ⊢
  subst hm hs' hov' ho hv
  have : value' = 0#u64 := UScalar.eq_of_val_eq (by rw [hval']; rfl)
  rw [this]

/-- In the size, a digit that cannot change the size leaves the reader as it
is. -/
theorem byte_size_keep (c : ChunkLine) (hg : c.given = false) (hc : c.cr = false)
    (hsp : c.spot = .Size) (b : U8) (hhex : Http1NumeralFacts.isDigitOf 16 b = true)
    (hkeep : ∀ d : U8, http1.numeral.digit b 16#u64 = ok d →
      http1.numeral.Numeral.push c.size (UScalar.cast .U64 d) 16#u64 = ok c.size) :
    chunkLineParser.byte c b = c := by
  obtain ⟨d, hd, _, _⟩ := of_spec (Http1Numeral.digit_spec b 16#u64 (Or.inr rfl))
  apply byteMeaning_of_eq
  show http1.chunk_line.ChunkLine.on_byte c b = ok c
  rw [on_digit c hg hc (Or.inr hsp) b hhex d hd c.size (hkeep d hd)]
  obtain ⟨spot, cr, cas, size, given, out⟩ := c
  simp only at hsp ⊢
  rw [hsp]

theorem take_takeWhile (p : U8 → Bool) (l : List U8) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

/-- The digit `0` is the digit zero. -/
theorem digit_zero : http1.numeral.digit 48#u8 16#u64 = ok 0#u8 := by
  obtain ⟨d, hd, _, hdv⟩ := of_spec (Http1Numeral.digit_spec 48#u8 16#u64 (Or.inr rfl))
  rw [hd]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hdv (by decide)]
  rfl

/-- The size digits `digits` takes leave the reader where feeding them one
at a time does. -/
theorem digits_spec {ch : Choices} {most : U64} {c : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most c (.running g false v)) (hsp : c.spot = .Start ∨ c.spot = .Size)
    (r : Slice U8) :
    ∃ k c', http1.chunk_line.ChunkLine.digits c r = ok (k, c') ∧ k.val ≤ r.val.length ∧
      chunkLineParser.feed c (r.val.take k.val) = (c', []) := by
  obtain ⟨_, _, hg, _, hspot, hc, hh, hseen⟩ := h
  have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
  unfold http1.chunk_line.ChunkLine.digits
  simp only [settled_eq, zeroable_eq, bind_ok]
  by_cases hset : (c.size.seen && c.size.over) = true
  · -- past the limit: the hex digits are scanned
    simp only [hset, ↓reduceIte]
    obtain ⟨n, hn, hv⟩ := leading_spec http1.chunk_line.Hex.Insts.Fictionet_codecAsciiClass _
      hex_has_spec r
    rw [hn]
    simp only [bind_ok]
    refine ⟨n, c, rfl, by rw [hv]; exact cnt_le _ r.val, ?_⟩
    simp only [Bool.and_eq_true] at hset
    have hsz : c.spot = .Size := by
      rcases hsp with h1 | h1
      · rw [h1] at hspot; simp [spotOf] at hspot; subst hspot; simp [hset.1] at hseen
      · exact h1
    apply feed_idle c hf
    intro b hb
    exact byte_size_keep c hg hc hsz b (cnt_take_mem _ r.val n.val (by omega) b hb)
      (fun d _ => push_over c.size _ hset.1 hset.2)
  · simp only [hset, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n, num, hloop, hn, hfeed⟩ := hex_feed c hg hc hsp v hh r 0#usize (by simp)
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0] at hn hfeed
    simp only [List.drop_zero, Nat.zero_add] at hn hfeed
    have hhexr : http1.numeral.Numeral.hex c.size r = ok (n, num) := by
      unfold http1.numeral.Numeral.hex http1.numeral.Numeral.digits
      exact hloop
    have htake : r.val.take n.val = Http1Numeral.run 16 r.val := by
      rw [hn]; exact take_takeWhile _ r.val
    -- the hex branch, as both the zeroable and the plain case end in it
    have hhexcase : ∃ k c', (do
          let (taken, n) ← http1.numeral.Numeral.hex c.size r
          if taken != 0#usize then ok (taken, { c with spot := .Size, size := n })
          else ok (taken, { c with size := n })) = ok (k, c') ∧ k.val ≤ r.val.length ∧
          chunkLineParser.feed c (r.val.take k.val) = (c', []) := by
      rw [hhexr]
      simp only [bind_ok]
      refine ⟨n, if n.val = 0 then { c with size := num } else { c with spot := .Size, size := num },
        ?_, ?_, ?_⟩
      · by_cases h0 : n.val = 0
        · have : n = 0#usize := UScalar.eq_of_val_eq (by rw [h0]; rfl)
          simp [this]
        · have : n ≠ 0#usize := fun h => h0 (by rw [h]; rfl)
          simp [h0]
      · rw [hn]; exact (List.takeWhile_prefix _).length_le
      · rw [htake, hfeed]
    by_cases hz : (!c.size.over && decide (c.size.value = 0#u64)) = true
    · simp only [hz, ↓reduceIte]
      obtain ⟨z, hzr, hzv⟩ := leading_spec http1.chunk_line.Zero.Insts.Fictionet_codecAsciiClass _
        zero_has_spec r
      rw [hzr]
      simp only [bind_ok]
      by_cases hz0 : z = 0#usize
      · simp only [hz0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hhexcase
      · simp only [bne_iff_ne, ne_eq, hz0, not_false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hz
        obtain ⟨n1, hn1, hn1e⟩ := push_zero c.size 0#u64 rfl hz.1 hz.2
        rw [hn1]
        simp only [bind_ok]
        refine ⟨z, { c with spot := .Size, size := n1 }, rfl, by rw [hzv]; exact cnt_le _ r.val, ?_⟩
        -- the first zero is a pushed digit, the rest leave the reader as it is
        have hzpos : 0 < z.val := by
          have : z.val ≠ 0 := fun h => hz0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        have hall : ∀ b ∈ r.val.take z.val, b = 48#u8 := by
          intro b hb
          have := cnt_take_mem (fun b => decide (b = 48#u8)) r.val z.val (by omega) b hb
          simpa using this
        obtain ⟨b0, rest, hsplit⟩ : ∃ b0 rest, r.val.take z.val = b0 :: rest := by
          cases hl : r.val.take z.val with
          | nil =>
            have hzle : z.val ≤ r.val.length := by rw [hzv]; exact cnt_le _ r.val
            have hlen := congrArg List.length hl
            simp only [List.length_take, List.length_nil] at hlen
            omega
          | cons b0 rest => exact ⟨b0, rest, rfl⟩
        have hb0 : b0 = 48#u8 := hall b0 (by rw [hsplit]; simp)
        have hrest : ∀ b ∈ rest, b = 48#u8 := fun b hb => hall b (by rw [hsplit]; simp [hb])
        rw [hsplit, hb0]
        have hstep : chunkLineParser.byte c 48#u8 = { c with spot := .Size, size := n1 } :=
          byteMeaning_of_eq _ _ _ _ (by
            exact on_digit c hg hc hsp 48#u8 (by decide) 0#u8 digit_zero n1
              (by rw [show (UScalar.cast .U64 (0#u8) : U64) = 0#u64 from rfl]; exact hn1))
        have hcons : chunkLineParser.feed c (48#u8 :: rest) =
            chunkLineParser.feed { c with spot := .Size, size := n1 } rest := by
          simp [Parser.feed, CodecInputProofs.feed, hf, hstep]
        rw [hcons]
        apply feed_idle _ (by rw [parser_full]; exact hg)
        intro b hb
        rw [hrest b hb]
        apply byte_size_keep { c with spot := .Size, size := n1 } hg hc rfl 48#u8 (by decide)
        intro d hd
        rw [digit_zero] at hd
        obtain rfl : d = 0#u8 := by simpa using hd.symm
        rw [hn1e]
        obtain ⟨n2, hn2, hn2e⟩ := push_zero { c.size with seen := true } 0#u64 rfl hz.1 hz.2
        rw [show (UScalar.cast .U64 (0#u8) : U64) = 0#u64 from rfl, hn2, hn2e]
    · simp only [Bool.not_eq_true] at hz
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact hhexcase

/-- The part of a run before a CRLF leaves the reader where feeding its bytes
does. -/
theorem lead_spec {ch : Choices} {most : U64} {c : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most c (.running g false v)) (r : Slice U8) :
    ∃ k c', http1.chunk_line.ChunkLine.lead c r = ok (k, c') ∧ k.val ≤ r.val.length ∧
      chunkLineParser.feed c (r.val.take k.val) = (c', []) := by
  have hg := h.2.2.1
  have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
  have hidle : ∃ k, http1.chunk_line.ChunkLine.idle c r = ok k ∧ k.val ≤ r.val.length ∧
      chunkLineParser.feed c (r.val.take k.val) = (c, []) := by
    obtain ⟨n, hn, hv⟩ := idle_spec c r
    refine ⟨n, hn, ?_, ?_⟩
    · revert hv
      cases hic : idleClass c with
      | none => intro hv; omega
      | some pc => intro hv; rw [hv]; exact cnt_le pc r.val
    · revert hv
      cases hic : idleClass c with
      | none => intro hv; rw [hv]; simp [Parser.feed, CodecInputProofs.feed]
      | some pc =>
        intro hv
        apply feed_idle c hf
        intro b hb
        have hpb := cnt_take_mem pc r.val n.val (by omega) b hb
        exact byteMeaning_of_eq _ _ _ _ (byte_idle h hic b hpb)
  obtain ⟨k, hk, hkl, hkf⟩ := hidle
  unfold http1.chunk_line.ChunkLine.lead
  cases hsp : c.spot <;>
    first
    | exact digits_spec h (Or.inl hsp) r
    | exact digits_spec h (Or.inr hsp) r
    | (rw [hk, bind_ok]; exact ⟨k, c, rfl, hkl, hkf⟩)

/-- A CRLF after the leading part is taken through the byte transition. -/
theorem close_spec {ch : Choices} {most : U64} {c : ChunkLine} {a : F.St}
    (h : Rel ch most c a) (r : Slice U8) (k : Usize) (hk : k.val ≤ r.val.length) :
    ∃ j c', http1.chunk_line.ChunkLine.close c r k = ok (j, c') ∧ k.val + j.val ≤ r.val.length ∧
      chunkLineParser.feed c ((r.val.drop k.val).take j.val) = (c', []) := by
  unfold http1.chunk_line.ChunkLine.close
  by_cases hg : c.given = true
  · simp only [hg, ↓reduceIte]
    exact ⟨0#usize, c, rfl, by simp; omega, by simp [Parser.feed, CodecInputProofs.feed]⟩
  · simp only [Bool.not_eq_true] at hg
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      bind_ok, is_eq]
    by_cases h1 : r.val[k.val]? = some 13#u8
    · simp only [h1, decide_true, ↓reduceIte, lift, bind_ok]
      have hk1 : k.val < r.val.length := (List.getElem?_eq_some_iff.mp h1).1
      have hw : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize]
        have h1v : (1#usize : Usize).val = 1 := rfl
        rw [h1v]
        apply Nat.mod_eq_of_lt
        have hm : r.val.length ≤ Usize.max := by scalar_tac
        rw [Usize.max_def] at hm
        rw [Usize.size_def]
        have : 0 < 2 ^ Usize.numBits := Nat.pow_pos (by decide)
        omega
      simp only [hw]
      by_cases h2 : r.val[k.val + 1]? = some 10#u8
      · simp only [h2, decide_true, ↓reduceIte]
        have hk2 : k.val + 1 < r.val.length := (List.getElem?_eq_some_iff.mp h2).1
        have e1 : r.val[k.val] = 13#u8 := by simpa [List.getElem?_eq_getElem hk1] using h1
        have e2 : r.val[k.val + 1] = 10#u8 := by simpa [List.getElem?_eq_getElem hk2] using h2
        have hdrop2 : r.val.drop k.val = 13#u8 :: 10#u8 :: r.val.drop (k.val + 2) := by
          rw [List.drop_eq_getElem_cons hk1, List.drop_eq_getElem_cons hk2, e1, e2]
        have hdrop : (r.val.drop k.val).take 2 = [13#u8, 10#u8] := by rw [hdrop2]; rfl
        obtain ⟨c1, hc1, hr1⟩ := byte_spec h 13#u8
        rw [← byte_on, hc1]
        simp only [bind_ok]
        have hb1 : chunkLineParser.byte c 13#u8 = c1 := byteMeaning_of_eq _ _ _ _ hc1
        by_cases hg1 : c1.given = true
        · simp only [hg1, ↓reduceIte]
          refine ⟨1#usize, c1, rfl, by simp; omega, ?_⟩
          have : (r.val.drop k.val).take 1 = [13#u8] := by rw [hdrop2]; rfl
          rw [show (1#usize : Usize).val = 1 from rfl, this]
          simp [Parser.feed, CodecInputProofs.feed, hf, hb1]
        · simp only [Bool.not_eq_true] at hg1
          simp only [hg1, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c2, hc2, _⟩ := byte_spec hr1 10#u8
          rw [← byte_on, hc2]
          simp only [bind_ok]
          refine ⟨2#usize, c2, rfl, by simp; omega, ?_⟩
          have hb2 : chunkLineParser.byte c1 10#u8 = c2 := byteMeaning_of_eq _ _ _ _ hc2
          have hf1 : chunkLineParser.full c1 = false := by rw [parser_full]; exact hg1
          rw [show (2#usize : Usize).val = 2 from rfl, hdrop]
          simp [Parser.feed, CodecInputProofs.feed, hf, hb1, hf1, hb2]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨0#usize, c, rfl, by simp; omega, by simp [Parser.feed, CodecInputProofs.feed]⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0#usize, c, rfl, by simp; omega, by simp [Parser.feed, CodecInputProofs.feed]⟩

/-- The translated run takes bytes that feeding them one at a time takes, and
leaves the reader where they do. -/
theorem run_eq_feed {ch : Choices} {most : U64} {st : ChunkLine} {a : F.St}
    (h : Rel ch most st a) (hf : chunkLineParser.full st = false) (r : Slice U8) :
    ∃ n t1, http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run st r = ok (n, t1) ∧
      n.val ≤ r.val.length ∧ chunkLineParser.feed st (r.val.take n.val) = (t1, []) := by
  rw [parser_full] at hf
  unfold http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  cases hcr : st.cr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    match a, h with
    | .running g false v, h =>
      obtain ⟨k, c1, hl, hkl, hkf⟩ := lead_spec h r
      obtain ⟨a1, ha1⟩ : ∃ a1, Rel ch most c1 a1 := by
        have := (feed_rel (r.val.take k.val) st _ h).1
        rw [hkf] at this
        exact ⟨_, this⟩
      obtain ⟨j, c2, hc, hjl, hjf⟩ := close_spec ha1 r k hkl
      simp only [hl, bind_ok]
      show ∃ n t1, (do
          let (i, self2) ← http1.chunk_line.ChunkLine.close c1 r k
          let i1 ← k + i
          ok (i1, self2)) = ok (n, t1) ∧ n.val ≤ r.val.length ∧
        chunkLineParser.feed st (r.val.take n.val) = (t1, [])
      simp only [hc, bind_ok]
      show ∃ n t1, (do
          let i1 ← k + j
          ok (i1, c2)) = ok (n, t1) ∧ n.val ≤ r.val.length ∧
        chunkLineParser.feed st (r.val.take n.val) = (t1, [])
      obtain ⟨s, hs, hsv⟩ := of_spec (UScalar.add_spec (x := k) (y := j) (by scalar_tac))
      rw [hs]
      simp only [bind_ok]
      refine ⟨s, c2, rfl, by omega, ?_⟩
      rw [hsv, List.take_add]
      unfold Parser.feed
      rw [feed_cut]
      have hkf' : CodecInputProofs.feed chunkLineParser.full chunkLineParser.byte st
          (r.val.take k.val) = (c1, []) := hkf
      rw [hkf']
      simp only [↓reduceIte]
      exact hjf
    | .running g true v, h => exact absurd h.2.2.2.2.2.1 (by rw [hcr]; simp)
    | .done v, h => exact absurd h.1 (by rw [hf]; simp)
    | .failed, h => exact absurd h.1 (by rw [hf]; simp)
  · simp only [↓reduceIte]
    exact ⟨0#usize, st, rfl, by simp, by simp [Parser.feed, CodecInputProofs.feed]⟩

/-- What the reader reads, in the spec's terms (`Http1ChunkLineFacts.outcome`):
the first chunk size line and its size, exact up to `most` and otherwise
`TooLarge`; `Malformed` at the first byte after which no line can follow; or
every byte taken, ending there refusing with `Cut` unless no byte came. -/
noncomputable def chunkLineReads (ch : Choices) (most : U64) (l : List U8) :
    Verdict ChunkSize ChunkLineError :=
  match F.outcome ch (specBytes l) with
  | .line n v => .last (sizeOf most v) n
  | .broken n => .refuse .Malformed n
  | .viable => .short (if l = [] then .nothing else .refuse .Cut)

theorem next_none {st : ChunkLine} (h : st.out = none) :
    chunkLineParser.next st = ok (none, st) := by
  show http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.next st
    = _
  rw [next_eq]
  obtain ⟨spot, cr, cas, size, given, out⟩ := st
  simp only at h
  subst h
  rfl

/-- RFC 9112 7.1, 7.1.1, 2.2: from `ChunkLine::new most mode`, with `mode`
the recipient's bare-CR choice, the translated reader reads
`chunkLineReads`: on every input it gives what the spec's `RecvChunk` size line
gives, and its byte transitions are lawful on every state it reaches. -/
theorem chunk_line_reads (ch : Choices) (most : U64) (mode : Bool) (hm : F.isReplace ch = mode)
    (s : ChunkLine) (hs : http1.chunk_line.ChunkLine.new most mode = ok s) :
    chunkLineParser.ReadsFrom s (chunkLineReads ch most) := by
  obtain ⟨s0, hs0, hrel⟩ := new_spec ch most mode hm
  rw [hs0] at hs
  have hss : s0 = s := by simpa using hs
  subst hss
  refine ⟨?_, fun l => ?_⟩
  · refine chunkLineParser.lawfulFrom_of_inv (fun t => ∃ a, Rel ch most t a) ⟨_, hrel⟩
      (fun t b ⟨a, ha⟩ => ⟨_, parser_byte ha b⟩) (fun t t' v ⟨a, ha⟩ hn => ?_)
      (fun t _ => by rw [parser_full]; exact full_eq t)
      (fun t ⟨a, ha⟩ b => by
        obtain ⟨t', h1, _⟩ := byte_spec ha b
        rw [show chunkLineParser.byte t b = t' from byteMeaning_of_eq _ _ _ _ h1]
        exact h1)
      (fun t ⟨a, ha⟩ hf r => run_eq_feed ha hf r)
    exfalso
    have hn' : (t.out, { t with out := none }) = (some (.Ok (.More v)), t') := by
      have := hn
      simp only [chunkLineParser, Parser.ofParse] at this
      rw [next_eq] at this
      simpa using this
    have ho := (Prod.mk.inj hn').1
    match a, ha with
    | .running _ _ _, ha => rw [ha.2.2.2.1] at ho; cases ho
    | .done _, ha => rw [ha.2] at ho; cases ho
    | .failed, ha => rw [ha.2] at ho; cases ho
  · have ho := F.afeed_outcome ch (specBytes l)
    have ht := F.trace (Http1ChunkLineFacts.inv_init ch) (specBytes l)
    obtain ⟨hr1, hr2⟩ := feed_rel l s0 F.init hrel
    obtain ⟨k, hk, hsuf⟩ := Http1ChunkLineFacts.afeed_suffix ch F.init (specBytes l)
    unfold chunkLineReads
    rw [ho]
    cases hf : F.afeed ch F.init (specBytes l) with
    | mk a rest =>
      rw [hf] at hr1 hr2 hsuf ht
      simp only at hsuf
      have hrest : (chunkLineParser.feed s0 l).2 = l.drop k := by
        apply specBytes_inj
        rw [hr2, hsuf, specBytes_drop]
      rw [specBytes_length] at hk
      have hlen : (specBytes l).length - rest.length = k := by
        rw [hsuf, List.length_drop, specBytes_length]; omega
      cases a with
      | done v =>
        dsimp only
        rw [hlen]
        refine ⟨hk, (chunkLineParser.feed s0 l).1,
          { (chunkLineParser.feed s0 l).1 with out := none }, ?_, ?_, ?_⟩
        · rw [← hrest]
        · rw [parser_full]; exact hr1.1
        · show http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.next _
            = _
          rw [next_eq, hr1.2]
      | failed =>
        dsimp only
        rw [hlen]
        refine ⟨hk, (chunkLineParser.feed s0 l).1,
          { (chunkLineParser.feed s0 l).1 with out := none }, ?_, ?_, ?_⟩
        · rw [← hrest]
        · rw [parser_full]; exact hr1.1
        · show http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.next _
            = _
          rw [next_eq, hr1.2]
      | running g cr v =>
        dsimp only
        simp only [Http1ChunkLineFacts.Trace] at ht
        obtain ⟨hrest0, hinv⟩ := ht
        obtain ⟨_, _, hgiven, hout, hspot, hcr, _, _⟩ := hr1
        have hr : (chunkLineParser.feed s0 l).2 = [] := by
          apply specBytes_inj; rw [hr2, hrest0]; rfl
        refine ⟨(chunkLineParser.feed s0 l).1, by rw [← hr], by rw [parser_full]; exact hgiven,
          next_none hout, ?_⟩
        have hstop : ∀ t : ChunkLine, chunkLineParser.stop t =
            http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.end t :=
          fun _ => rfl
        by_cases hl : l = []
        · subst hl
          simp only [↓reduceIte]
          refine ⟨(chunkLineParser.feed s0 []).1, (chunkLineParser.feed s0 []).1, ?_, next_none hout⟩
          rw [hstop, end_eq, hgiven, hcr, hspot]
          simp only [Http1ChunkLineFacts.afeed, specBytes, List.map_nil] at hf
          cases hf
          rfl
        · simp only [hl, ↓reduceIte]
          refine ⟨(chunkLineParser.feed s0 l).1, ?_⟩
          rw [hstop, end_eq, hgiven, hcr, hspot]
          have hne : specBytes l ≠ [] := fun h => hl ((specBytes_nil l).mp h)
          rcases Http1ChunkLineFacts.inv_start hinv hne with h | h
          · simp [h]
          · simp [h]



/-! ## Derived impls, one theorem each -/

/-- `m` returns, and returns `true` exactly when `p` holds. -/
def Decides (m : Result Bool) (p : Prop) : Prop := ∃ r, m = ok r ∧ (r = true ↔ p)

theorem chunk_size_clone (a : ChunkSize) :
    http1.chunk_line.ChunkSize.Insts.CoreCloneClone.clone a = ok a := rfl

theorem chunk_size_assert_fields (a : ChunkSize) :
    http1.chunk_line.ChunkSize.Insts.CoreCmpEq.assert_fields_are_eq a = ok () := rfl

theorem chunk_size_eq (a b : ChunkSize) :
    Decides (http1.chunk_line.ChunkSize.Insts.CoreCmpPartialEqChunkSize.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, http1.chunk_line.ChunkSize.Insts.CoreCmpPartialEqChunkSize.eq,
      http1.chunk_line.ChunkSize.read_discriminant, lift]

theorem chunk_line_error_clone (a : ChunkLineError) :
    http1.chunk_line.ChunkLineError.Insts.CoreCloneClone.clone a = ok a := rfl

theorem chunk_line_error_eq (a b : ChunkLineError) :
    Decides (http1.chunk_line.ChunkLineError.Insts.CoreCmpPartialEqChunkLineError.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, http1.chunk_line.ChunkLineError.Insts.CoreCmpPartialEqChunkLineError.eq,
      http1.chunk_line.ChunkLineError.read_discriminant]

theorem spot_clone (a : TSpot) : http1.chunk_line.Spot.Insts.CoreCloneClone.clone a = ok a := rfl

theorem chunk_line_clone (a : ChunkLine) :
    http1.chunk_line.ChunkLine.Insts.CoreCloneClone.clone a = ok a := rfl

theorem amount_clone (a : http1.numeral.Amount) :
    http1.numeral.Amount.Insts.CoreCloneClone.clone a = ok a := rfl

theorem amount_assert_fields (a : http1.numeral.Amount) :
    http1.numeral.Amount.Insts.CoreCmpEq.assert_fields_are_eq a = ok () := rfl

theorem amount_eq (a b : http1.numeral.Amount) :
    Decides (http1.numeral.Amount.Insts.CoreCmpPartialEqAmount.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, http1.numeral.Amount.Insts.CoreCmpPartialEqAmount.eq,
      http1.numeral.Amount.read_discriminant, lift]

theorem numeral_clone (a : http1.numeral.Numeral) :
    http1.numeral.Numeral.Insts.CoreCloneClone.clone a = ok a := rfl

#print axioms run_eq_feed
#print axioms chunk_line_reads

end Http1ChunkLine
