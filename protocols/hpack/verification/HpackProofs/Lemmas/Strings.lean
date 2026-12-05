module

public import HpackProofs.Lemmas.Fields
public import HuffmanProofs.Lemmas.DecodeCodec
public import HpackProofs.Lemmas.ParserWork
public import HpackProofs.Lemmas.Static

@[expose] public section

set_option autoImplicit false

/-! # String literals

`decoder::drain` moves the symbols the Huffman decoder holds into the
arena, `decoder::put_huffman` decodes Huffman-coded data into it, and
`decoder::read_string` reads a whole string literal (RFC 7541 section 5.2).
Each is proved against `Hpack.Reference.readStr` and the Huffman spec's
`huffmanDecode`, through the Huffman proof's `Ready`, `byte_spec`,
`next_spec` and `end_spec`. A full arena is reported only when the decoded
string, if the data decodes at all, would not fit: the symbols decoded so far
are a prefix of the whole decoding (`ready_prefix`). -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open PrefixIntRefines (oct)
open HuffmanRefines (Ready pend byte_spec next_spec end_spec feed drain feed_spec nativeByte)

namespace HpackRefines

/-! ## The decoded symbols so far are a prefix of the decoding -/

theorem drain_prefix : ∀ (k : Nat) (d d' : huffman.Decode) (acc o : List UInt8),
    drain k d acc = .ok (o, d') → acc <+: o
  | 0, d, d', acc, o, h => by
    simp only [drain, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | k + 1, d, d', acc, o, h => by
    simp only [drain] at h
    split at h
    · exact (List.prefix_append acc _).trans (drain_prefix k _ d' _ o h)
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]

theorem feed_prefix : ∀ (bs : List UInt8) (d d' : huffman.Decode) (acc o : List UInt8),
    feed bs d acc = .ok (o, d') → acc <+: o
  | [], d, d', acc, o, h => by
    simp only [feed, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | b :: bs, d, d', acc, o, h => by
    simp only [feed] at h
    split at h
    · split at h
      · rename_i acc' d'' hd
        exact (drain_prefix 3 _ _ _ _ hd).trans (feed_prefix bs _ d' _ o h)
      · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]

/-- The symbols a ready decoder holds after some data are a prefix of what
the data and anything after it decode to. -/
theorem ready_prefix {data out : List UInt8} {d : huffman.Decode} (hd : Ready data out d)
    (rest s : List UInt8) (hs : HuffmanDecodesTo (data ++ rest) s) : out <+: s := by
  rcases feed_spec rest data out d hd with ⟨o, e, hf, hr⟩ | ⟨_, o, r, m, hb⟩
  · have := holds_decodes hr.2.2.2.2 hs
    rw [← this.1]
    exact feed_prefix rest d e out o hf
  · exact absurd hs (eos_not_decodes r m hb)

/-! ## `drain` -/

/-- `drain` moves the held symbols into the arena. With no EOS seen it ends
with nothing held, or reports a full arena when the symbols do not fit; after
EOS it reports an error. -/
theorem drain_spec : ∀ (k : Nat) (d : huffman.Decode) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8}, d.count.val = k → k ≤ 2 →
    Arena out done cur →
    ∃ r d' out', decoder.drain_loop d out = ok (r, d', out') ∧ out'.budget = out.budget ∧
      (∃ c', Arena out' done c') ∧
      (d.error = false →
        (r = .Ok () ∧ Arena out' done (cur ++ pend d) ∧ d'.count.val = 0 ∧ d'.error = false ∧
          d'.state = d.state ∧ d'.failed = d.failed ∧ d'.ended = d.ended) ∨
        (r = .Err .TooLarge ∧ out.budget.val < (flat done).length + cur.length + (pend d).length)) ∧
      (d.error = true → r = .Err .Compression ∨ r = .Err .TooLarge)
  | k, d, out, done, cur, hk, hk2, h => by
    obtain ⟨r, d', hn, hs, hf, hend, cases⟩ := next_spec d (by omega)
    rw [decoder.drain_loop, hn]
    simp only [bind_ok, uncurry_apply_pair]
    rcases cases with ⟨h0, rfl, hc', hp, he'⟩ | ⟨h0, he, rfl, _, _⟩ | ⟨h0, he, rfl, rfl⟩
    · obtain ⟨r1, out1, hpush, hb1, hcase⟩ := push_spec out d.first h
      simp only [hpush, bind_ok]
      rcases hcase with ⟨hlt, rfl, h1⟩ | ⟨hge, rfl, rfl⟩
      · obtain ⟨r2, d2, out2, hl, hb2, ha2, hok, herr⟩ :=
          drain_spec (k - 1) d' out1 (by omega) (by omega) h1
        refine ⟨r2, d2, out2, hl, hb2.trans hb1, ha2, ?_, ?_⟩
        · intro he
          rcases hok (he' ▸ he) with ⟨hr, ha, hc, hee, hst, hfl, hen⟩ | ⟨hr, hov⟩
          · refine Or.inl ⟨hr, ?_, hc, hee, hst.trans hs, hfl.trans hf, hen.trans hend⟩
            rw [hp]; simp only [List.append_assoc, List.singleton_append] at ha; exact ha
          · refine Or.inr ⟨hr, ?_⟩
            rw [hb1] at hov; rw [hp]; simp only [List.length_append, List.length_cons, List.length_nil] at hov ⊢; omega
        · intro he; exact herr (he' ▸ he)
      · refine ⟨_, _, _, rfl, rfl, ⟨cur, h⟩, fun _ => Or.inr ⟨rfl, ?_⟩, fun _ => Or.inr rfl⟩
        rw [hp]; simp only [List.length_cons]; omega
    · refine ⟨_, _, _, rfl, rfl, ⟨cur, h⟩, fun he' => ?_, fun _ => Or.inl rfl⟩
      rw [he] at he'; cases he'
    · refine ⟨_, _, _, rfl, rfl, ⟨cur, h⟩, fun he' => Or.inl ⟨rfl, ?_, h0, he', rfl, rfl, rfl⟩,
        fun he' => ?_⟩
      · simp [pend, h0, h]
      · rw [he] at he'; cases he'
  termination_by k => k
  decreasing_by omega

/-! ## `put_huffman` -/

/-- The block's octets `[start, pos)`. -/
def coded (block : Slice U8) (start pos : Nat) : List UInt8 :=
  octs ((block.val.drop start).take (pos - start))

theorem coded_split (block : Slice U8) (start p e : Nat) (h1 : start ≤ p) (h2 : p ≤ e) :
    coded block start e = coded block start p ++ coded block p e := by
  simp only [coded, octs, ← List.map_append]
  congr 1
  have : e - start = (p - start) + (e - p) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3
  omega

theorem coded_succ (block : Slice U8) (start pos : Nat) (h1 : start ≤ pos)
    (h2 : pos < block.val.length) :
    coded block start (pos + 1) = coded block start pos ++ [oct block.val[pos]] := by
  rw [coded_split block start pos (pos + 1) h1 (by omega)]
  congr 1
  simp only [coded, octs, Nat.add_sub_cancel_left, List.take_one, List.drop_eq_getElem_cons h2,
    List.head?_cons, Option.toList_some, List.map_cons, List.map_nil]

/-- What decoding Huffman-coded `data` into the arena may end with: the
decoding, written after `cur`; the decoding error, when the data does not
decode; or a full arena, when the data does not decode or its decoding does
not fit. -/
def HuffResult (data : List UInt8) (budget used : Nat) (cur : List UInt8) (done : List Hpack.Decoded)
    (out' : decoder.Fields) : core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => ∃ s, huffmanDecode data = some s ∧ Arena out' done (cur ++ s)
  | .Err .Compression => huffmanDecode data = none
  | .Err .TooLarge => huffmanDecode data = none ∨
      ∃ s, huffmanDecode data = some s ∧ budget < used + cur.length + s.length

theorem none_of_eos {data out rest : List UInt8} (r more : Bits)
    (h : octetsBits data = huffBits out ++ (symBits eos ++ r) ++ more) :
    huffmanDecode (data ++ rest) = none := by
  cases hd : huffmanDecode (data ++ rest) with
  | none => rfl
  | some s =>
    have := (huffmanDecode_iff _ _).mp hd
    refine absurd this (eos_not_decodes (out := out) r (more ++ octetsBits rest) ?_)
    rw [octetsBits_append, h]; simp [List.append_assoc]

theorem put_huffman_loop_spec (block : Slice U8) (start e : Usize) (he : e.val ≤ block.length) :
    ∀ (k : Nat) (pos : Usize) (dec : huffman.Decode) (out : decoder.Fields)
      {done : List Hpack.Decoded} {cur syms : List UInt8},
      e.val - pos.val = k → start.val ≤ pos.val → pos.val ≤ e.val →
      Ready (coded block start.val pos.val) syms dec → Arena out done (cur ++ syms) →
      ∃ r out', decoder.put_huffman_loop block e out dec pos = ok (r, out') ∧
        out'.budget = out.budget ∧ (∃ c', Arena out' done c') ∧
        HuffResult (coded block start.val e.val) out.budget.val (flat done).length cur done out' r
  | k, pos, dec, out, done, cur, syms, hk, hs, hpe, hd, ha => by
    rw [decoder.put_huffman_loop]
    by_cases hlt : pos.val < e.val
    · have c : pos < e := (UScalar.lt_equiv _ _).mpr hlt
      simp only [c, ↓reduceIte]
      have hlb : pos.val < block.val.length := by simp only [Slice.length] at he; omega
      obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec block pos hlb)
      obtain ⟨d1, hd1, hend, hc1, hbr⟩ := byte_spec _ syms dec b hd
      simp only [hb, hd1, bind_ok, decoder.drain]
      obtain ⟨r1, d2, out1, hdr, hb1, ha1, hok, herr⟩ := drain_spec d1.count.val d1 out rfl hc1 ha
      simp only [hdr, bind_ok]
      have hnext : coded block start.val (pos.val + 1) =
          coded block start.val pos.val ++ [HuffmanRefines.oct b] := by
        rw [coded_succ block _ _ hs hlb, hbv]; rfl
      have hsplit := coded_split block start.val (pos.val + 1) e.val (by omega) (by omega)
      rcases hbr with ⟨he1, hf1, hh1⟩ | ⟨he1, hf1, rr, more, hbits⟩
      · rcases hok he1 with ⟨rfl, ha1', hc2, he2, hst, hf2, hen2⟩ | ⟨rfl, hov⟩
        · obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
            (by have := block.property; simp only [Slice.length] at he; scalar_tac))
          have h1 : (1#usize).val = 1 := rfl
          rw [h1] at hp1v
          simp only [hp1, bind_ok]
          have hready : Ready (coded block start.val p1.val) (syms ++ pend d1) d2 := by
            refine ⟨hc2, he2, hf2.trans hf1, hen2.trans hend, ?_⟩
            rw [hp1v, hnext, hst]; exact hh1
          obtain ⟨r, out', hl, hb', ha', hres⟩ := put_huffman_loop_spec block start e he (k - 1) p1 d2
            out1 (cur := cur) (by omega) (by omega) (by omega) hready
            (by simpa only [List.append_assoc] using ha1')
          refine ⟨r, out', hl, hb'.trans hb1, ha', ?_⟩
          rw [hb1] at hres
          exact hres
        · refine ⟨_, _, rfl, hb1, ha1, ?_⟩
          show huffmanDecode _ = none ∨ _
          cases hdec : huffmanDecode (coded block start.val e.val) with
          | none => exact Or.inl rfl
          | some s =>
            refine Or.inr ⟨s, rfl, ?_⟩
            have hready : Ready (coded block start.val pos.val ++ [HuffmanRefines.oct b])
                (syms ++ pend d1) { d1 with count := 0#u8 } :=
              ⟨rfl, he1, hf1, hend, hh1⟩
            have hpre := ready_prefix hready (coded block (pos.val + 1) e.val) s
              (by rw [← hnext, ← hsplit]; exact (huffmanDecode_iff _ _).mp hdec)
            have := hpre.length_le
            simp only [List.length_append] at this hov
            omega
      · refine ⟨r1, out1, ?_, hb1, ha1, ?_⟩
        · rcases herr he1 with rfl | rfl <;> rfl
        · have hnone : huffmanDecode (coded block start.val e.val) = none := by
            rw [hsplit, hnext]; exact none_of_eos rr more hbits
          rcases herr he1 with rfl | rfl
          · exact hnone
          · exact Or.inl hnone
    · have c : ¬ pos < e := fun c => hlt ((UScalar.lt_equiv _ _).mp c)
      have hpos : pos.val = e.val := by omega
      simp only [c, ↓reduceIte]
      obtain ⟨d', hend⟩ := end_spec _ syms dec hd
      simp only [hend, bind_ok]
      rw [hpos] at hd
      by_cases hp : Padded dec.state.val
      · simp only [hp, ↓reduceIte]
        refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, syms, ?_, ha⟩
        exact (huffmanDecode_iff _ _).mpr (holds_accept hd.2.2.2.2 hp)
      · simp only [hp, ↓reduceIte]
        refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, ?_⟩
        show huffmanDecode _ = none
        cases hdec : huffmanDecode (coded block start.val e.val) with
        | none => rfl
        | some s =>
          exact absurd (holds_decodes hd.2.2.2.2 ((huffmanDecode_iff _ _).mp hdec)).2 hp
  termination_by k => k
  decreasing_by omega

theorem put_huffman_spec (block : Slice U8) (start e : Usize) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8} (h1 : start.val ≤ e.val)
    (he : e.val ≤ block.length) (ha : Arena out done cur) :
    ∃ r out', decoder.put_huffman block start e out = ok (r, out') ∧
      out'.budget = out.budget ∧ (∃ c', Arena out' done c') ∧
      HuffResult (coded block start.val e.val) out.budget.val (flat done).length cur done out' r := by
  obtain ⟨d0, hn, h0⟩ := HuffmanRefines.new_spec
  unfold decoder.put_huffman
  simp only [hn, bind_ok]
  exact put_huffman_loop_spec block start e he _ start d0 out rfl (Nat.le_refl _) h1
    (by simpa [coded, octs] using h0) (by simpa using ha)

/-! ## `read_string` -/

theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

/-- The flag bits of a representation's first octet. -/
theorem bits_high : ∀ n, n < 256 → ((n &&& 128 ≠ 0 ↔ 128 ≤ n) ∧
    (n < 128 → (n &&& 64 ≠ 0 ↔ 64 ≤ n)) ∧ (n < 64 → (n &&& 32 ≠ 0 ↔ 32 ≤ n)) ∧
    (n < 32 → (n &&& 16 ≠ 0 ↔ 16 ≤ n))) := by decide +kernel

theorem and_flag (x m : U8) : (x &&& m != 0#u8) = decide (x.val &&& m.val ≠ 0) := by
  have : (x &&& m).val = x.val &&& m.val := UScalar.val_and x m
  by_cases h : x.val &&& m.val = 0
  · have e : x &&& m = 0#u8 := by
      apply UScalar.val_eq_imp; rw [this, h]; rfl
    simp [e, h]
  · have e : x &&& m ≠ 0#u8 := by
      intro e; apply h; rw [← this, e]; rfl
    simp [e, h]

theorem u8_lt (x : U8) : x.val < 256 := by have := x.hmax; simp at this; omega

theorem coded_flag (x : U8) : (x &&& 128#u8 != 0#u8) = decide (128 ≤ x.val) := by
  rw [and_flag]
  have := (bits_high x.val (u8_lt x)).1
  show decide (x.val &&& 128 ≠ 0) = _
  exact decide_eq_decide.mpr this

/-- What reading a string literal into the arena may end with: the string,
written after `cur`, and the position after it; the decoding error, when no
string literal is there; or a full arena, when none is there or it does not
fit. -/
def StrResult (L : Hpack.Limits) (here : List UInt8) (block : Slice U8) (start : Nat) (budget used : Nat)
    (cur : List UInt8) (done : List Hpack.Decoded) (out' : decoder.Fields) :
    core.result.Result Usize decoder.DecodeError → Prop
  | .Ok e => ∃ s, Hpack.Reference.readStr L here = some (s, octs (block.val.drop e.val)) ∧
      Arena out' done (cur ++ s) ∧ start < e.val ∧ e.val ≤ block.length
  | .Err .Compression => Hpack.Reference.readStr L here = none
  | .Err .TooLarge => Hpack.Reference.readStr L here = none ∨
      ∃ s r', Hpack.Reference.readStr L here = some (s, r') ∧ budget < used + cur.length + s.length

theorem octs_drop_cons (block : Slice U8) (pos : Nat) (h : pos < block.val.length) :
    octs (block.val.drop pos) = oct block.val[pos] :: octs (block.val.drop (pos + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem read_string_spec (L : Hpack.Limits) (block : Slice U8) (here : Usize) (bound : decoder.Bound)
    (hv : bound.value_max.val = L.maxValue .stringLength)
    (ho : bound.octets_max.val = L.maxOctets .stringLength) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8} (hat : here.val ≤ block.length)
    (ha : Arena out done cur) :
    ∃ r out', decoder.read_string block here bound out = ok (r, out') ∧
      out'.budget = out.budget ∧ (∃ c', Arena out' done c') ∧
      StrResult L (octs (block.val.drop here.val)) block here.val out.budget.val (flat done).length
        cur done out' r := by
  unfold decoder.read_string
  by_cases hend : block.length ≤ here.val
  · have c : here ≥ Slice.len block := (UScalar.le_equiv _ _).mpr (by simpa using hend)
    simp only [c, ↓reduceIte]
    refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, ?_⟩
    show Hpack.Reference.readStr L _ = none
    rw [List.drop_eq_nil_of_le (by simpa using hend)]
    rfl
  have c : ¬ here ≥ Slice.len block := fun c => hend (by simpa using (UScalar.le_equiv _ _).mp c)
  simp only [c, ↓reduceIte]
  have hlt : here.val < block.val.length := by simp only [Slice.length] at hend; omega
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec block here hlt)
  simp only [hb, bind_ok, lift]
  have hcons := octs_drop_cons block here.val hlt
  rw [← hbv] at hcons
  obtain ⟨ri, hri, hres⟩ := read_integer_spec L .stringLength block here 7#u8
    Hpack.Reference.N7 rfl bound hv ho (by simpa using hat)
  simp only [hri, bind_ok]
  have hread : Hpack.Reference.readStr L (octs (block.val.drop here.val)) =
      (match Hpack.Reference.readInt L .stringLength Hpack.Reference.N7.n (octs (block.val.drop here.val)) with
      | none => none
      | some (len, rest) =>
        if len ≤ rest.length then
          if 128 ≤ b.val then (huffmanDecode (rest.take len)).map fun s => (s, rest.drop len)
          else some (rest.take len, rest.drop len)
        else none) := by
    rw [hcons, Hpack.Reference.readStr_cons, ← hcons, PrefixIntRefines.oct_toNat]
    rfl
  cases ri with
  | Err e =>
    obtain ⟨rfl, hnone⟩ := hres
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, ?_⟩
    show Hpack.Reference.readStr L _ = none
    rw [hread, hnone]
  | Ok p =>
    obtain ⟨v, next⟩ := p
    obtain ⟨hint, hnx, hnl⟩ := hres
    simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair]
    rw [hint] at hread
    simp only at hread
    obtain ⟨i5, hi5, hi5v, -⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len block) (y := next)
      (by simpa using hnl))
    simp only [hi5, bind_ok]
    have hrl : (octs (block.val.drop next.val)).length = block.val.length - next.val := by
      simp [octs]
    have hi6 : (UScalar.cast .U64 i5).val = block.val.length - next.val := by
      rw [cast_u64_usize, hi5v]; simp
    by_cases big : v.val > block.val.length - next.val
    · have c : v > UScalar.cast .U64 i5 := (UScalar.lt_equiv _ _).mpr (by rw [hi6]; exact big)
      simp only [c, ↓reduceIte]
      refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, ?_⟩
      show Hpack.Reference.readStr L _ = none
      rw [hread, ite_eq_right (by rw [hrl]; omega)]
    have c : ¬ v > UScalar.cast .U64 i5 := fun c => big (by
      have := (UScalar.lt_equiv _ _).mp c; rw [hi6] at this; exact this)
    simp only [c, ↓reduceIte]
    have hi7 : (UScalar.cast .Usize v).val = v.val :=
      HpackParserWork.checked_length_cast v i5 (by
        apply (UScalar.le_equiv _ _).mpr; rw [hi6]; omega)
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := next) (y := UScalar.cast .Usize v)
      (by rw [hi7]; have := block.property; scalar_tac))
    rw [hi7] at hev
    simp only [he, bind_ok]
    have hfits : v.val ≤ (octs (block.val.drop next.val)).length := by rw [hrl]; omega
    rw [ite_eq_left hfits] at hread
    have htake : (octs (block.val.drop next.val)).take v.val = coded block next.val e.val := by
      simp only [coded, octs, List.map_take]; congr 2; omega
    have hdrop : (octs (block.val.drop next.val)).drop v.val = octs (block.val.drop e.val) := by
      simp only [octs, ← List.map_drop, List.drop_drop]; congr 2; omega
    rw [htake, hdrop] at hread
    have hel : e.val ≤ block.length := by simp only [Slice.length]; omega
    rw [coded_flag b]
    by_cases hc : 128 ≤ b.val
    · simp only [hc, decide_true, ↓reduceIte] at hread ⊢
      obtain ⟨r1, out1, hph, hb1, ha1, hres1⟩ := put_huffman_spec block next e out
        (by omega) hel ha
      simp only [hph, bind_ok, uncurry_apply_pair]
      rcases r1 with ⟨⟩ | e1
      · obtain ⟨s, hs, has⟩ := hres1
        refine ⟨_, _, rfl, hb1, ha1, s, ?_, has, by omega, hel⟩
        rw [hread, hs]; rfl
      · cases e1 with
        | Compression =>
          refine ⟨_, _, rfl, hb1, ha1, ?_⟩
          show Hpack.Reference.readStr L _ = none
          rw [hread, hres1]; rfl
        | TooLarge =>
          refine ⟨_, _, rfl, hb1, ha1, ?_⟩
          rcases hres1 with hn | ⟨s, hs, hov⟩
          · exact Or.inl (by rw [hread, hn]; rfl)
          · exact Or.inr ⟨s, _, by rw [hread, hs]; rfl, hov⟩
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hread ⊢
      obtain ⟨s, hs, hs1, -⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := next, «end» := e }
          block (by show next.val ≤ e.val; omega) (by show e.val ≤ block.length; exact hel))
      simp only [core.slice.index.Slice.index, hs,
        bind_ok]
      have hsv : octs s.val = coded block next.val e.val := by
        rw [hs1]; simp only [coded, List.slice]
      obtain ⟨r1, out1, hext, hb1, hcase⟩ := extend_spec out s ha
      simp only [hext, bind_ok, uncurry_apply_pair]
      rcases hcase with ⟨_, rfl, has⟩ | ⟨hov, rfl, rfl⟩
      · refine ⟨_, _, rfl, hb1, ⟨_, has⟩, octs s.val, ?_, has, by omega, hel⟩
        · rw [hread, hsv]
      · refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, Or.inr ⟨_, _, hread, ?_⟩⟩
        have : (coded block next.val e.val).length = s.length := by
          rw [← hsv]; simp [octs]
        rw [this]; omega

/-! ## Indexed entries -/

/-- What writing the entry an index names may end with: its name, and its
value too when `whole`, written after `cur`, with the name's length; the
decoding error, when the index names nothing; or a full arena, when the
entry does not fit. -/
def IdxResult (look : Option Hpack.Field) (whole : Bool) (budget used : Nat) (cur : List UInt8)
    (done : List Hpack.Decoded) (out' : decoder.Fields) :
    core.result.Result Usize decoder.DecodeError → Prop
  | .Ok n => ∃ e, look = some e ∧ n.val = e.name.length ∧
      Arena out' done (cur ++ e.name ++ (if whole then e.value else []))
  | .Err .Compression => look = none
  | .Err .TooLarge => ∃ e, look = some e ∧
      budget < used + cur.length + e.name.length + (if whole then e.value.length else 0)

theorem put_static_spec (i : U64) (whole : Bool) (dyn : List Hpack.Field) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8} (hi : i.val ≤ 61) (ha : Arena out done cur) :
    ∃ r out', decoder.put_static i whole out = ok (r, out') ∧ out'.budget = out.budget ∧
      (∃ c', Arena out' done c') ∧
      IdxResult (Hpack.lookup dyn i.val) whole out.budget.val (flat done).length cur done out' r := by
  unfold decoder.put_static
  by_cases h0 : i.val = 0
  · rw [static_entry_none i (Or.inl h0)]
    simp only [bind_ok]
    refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, ?_⟩
    show Hpack.lookup dyn i.val = none
    simp [Hpack.lookup, h0]
  obtain ⟨n, v, hs, hl⟩ := static_entry_some i (by omega) hi
  rw [hs]
  simp only [bind_ok, uncurry_apply_pair]
  rw [lookup_static dyn i.val (by omega) hi, hl]
  have hnl : (octs n.val).length = n.length := by simp [octs]
  have hvl : (octs v.val).length = v.length := by simp [octs]
  obtain ⟨r1, out1, he1, hb1, hc1⟩ := extend_spec out n ha
  simp only [he1, bind_ok, uncurry_apply_pair]
  rcases hc1 with ⟨hfit1, rfl, ha1⟩ | ⟨hov1, rfl, rfl⟩
  · cases whole with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r2, out2, he2, hb2, hc2⟩ := extend_spec out1 v ha1
      simp only [he2, bind_ok, uncurry_apply_pair]
      rcases hc2 with ⟨hfit2, rfl, ha2⟩ | ⟨hov2, rfl, rfl⟩
      · refine ⟨_, _, rfl, hb2.trans hb1, ⟨_, ha2⟩, _, rfl, by simp [hnl], ?_⟩
        simpa [List.append_assoc] using ha2
      · refine ⟨_, _, rfl, hb1, ⟨_, ha1⟩, _, rfl, ?_⟩
        simp only [↓reduceIte, List.length_append] at hov2 ⊢
        rw [hb1] at hov2
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, rfl, hb1, ⟨_, ha1⟩, _, rfl, by simp [hnl], ?_⟩
      simpa using ha1
  · refine ⟨_, _, rfl, rfl, ⟨_, ha⟩, _, rfl, ?_⟩
    cases whole <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end HpackRefines
