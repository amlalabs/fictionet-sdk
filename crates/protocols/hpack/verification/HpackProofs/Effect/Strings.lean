module

public import HpackProofs.Lemmas.Strings
import all FictionetProtoHpack.Groups.decoder_drain_loop
import all FictionetProtoHpack.Groups.decoder_put_huffman_loop
import all FictionetProtoHpack.Groups.decoder_put_static
import all FictionetProtoHpack.Groups.decoder_read_string

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for HPACK string literals and static index writes

Single owning `Effect` module for `decoder.drain_loop`, `decoder.drain`,
`decoder.put_huffman_loop`, `decoder.put_huffman`, `decoder.read_string`,
and `decoder.put_static`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open PrefixIntRefines (oct)
open HuffmanRefines (Ready pend byte_spec next_spec end_spec)

namespace HpackRefines

/-! ## Named adapters for external Huffman step lemmas -/

private structure HufNextOut (d : huffman.Decode) where
  res : Option (core.result.Result U8 huffman.Error)
  dec' : huffman.Decode
  next_eq : huffman.Decode.symbol d = ok (res, dec')
  state_eq : dec'.state = d.state
  failed_eq : dec'.failed = d.failed
  ended_eq : dec'.ended = d.ended
  cases :
    (d.count.val ≠ 0 ∧ res = some (.Ok d.first) ∧ dec'.count.val + 1 = d.count.val ∧
      pend d = HuffmanRefines.oct d.first :: pend dec' ∧ dec'.error = d.error) ∨
    (d.count.val = 0 ∧ d.error = true ∧ res = some (.Err .Code) ∧ dec'.count.val = 0 ∧ dec'.error = false) ∨
    (d.count.val = 0 ∧ d.error = false ∧ res = none ∧ dec' = d)

private theorem huf_next_out (d : huffman.Decode) (hc : d.count.val ≤ 2) :
    Nonempty (HufNextOut d) := by
  have h := next_spec d hc
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    res := _
    dec' := _
    next_eq := by assumption
    state_eq := by assumption
    failed_eq := by assumption
    ended_eq := by assumption
    cases := by assumption
  }⟩

private structure HufByteOut (data out : List UInt8) (d : huffman.Decode) (b : U8) where
  dec' : huffman.Decode
  byte_eq : huffman.Decode.Insts.Fictionet_codecParseBytewise.byte d b = ok dec'
  ended_eq : dec'.ended = false
  count_le : dec'.count.val ≤ 2
  branch :
    (dec'.error = false ∧ dec'.failed = false ∧
      Holds (data ++ [HuffmanRefines.oct b]) (out ++ pend dec') dec'.state.val) ∨
    (dec'.error = true ∧ dec'.failed = true ∧
      ∃ r more, octetsBits (data ++ [HuffmanRefines.oct b]) =
        huffBits (out ++ pend dec') ++ (symBits eos ++ r) ++ more)

private theorem huf_byte_out (data out : List UInt8) (d : huffman.Decode) (b : U8)
    (hd : Ready data out d) : Nonempty (HufByteOut data out d b) := by
  have h := byte_spec data out d b hd
  unfold HuffmanRefines.ByteResult at h
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    dec' := _
    byte_eq := by assumption
    ended_eq := by assumption
    count_le := by assumption
    branch := by assumption
  }⟩

/-! ## `drain` -/

/-- Named result when `decoder.drain_loop` succeeds with no prior Huffman error. -/
structure DrainOk (d d' : huffman.Decode) (out' : decoder.Fields)
    (done : List Hpack.Decoded) (cur : List UInt8) : Prop where
  arena : Arena out' done (cur ++ pend d)
  count_zero : d'.count.val = 0
  error_false : d'.error = false
  state_eq : d'.state = d.state
  failed_eq : d'.failed = d.failed
  ended_eq : d'.ended = d.ended

/-- Named result of `decoder.drain_loop`. -/
structure DrainOut (d : huffman.Decode) (out : decoder.Fields)
    (done : List Hpack.Decoded) (cur : List UInt8) where
  res : core.result.Result Unit decoder.DecodeError
  dec' : huffman.Decode
  out' : decoder.Fields
  loop_eq : decoder.drain_loop d out = ok (res, dec', out')
  budget_eq : out'.budget = out.budget
  arena_any : ∃ c', Arena out' done c'
  no_err : d.error = false →
    (res = .Ok () ∧ DrainOk d dec' out' done cur) ∨
    (res = .Err .TooLarge ∧ out.budget.val < (flat done).length + cur.length + (pend d).length)
  on_err : d.error = true → res = .Err .Compression ∨ res = .Err .TooLarge

/-- `drain` moves the held symbols into the arena. With no EOS seen it ends
with nothing held, or reports a full arena when the symbols do not fit; after
EOS it reports an error. -/
theorem drain_spec : ∀ (k : Nat) (d : huffman.Decode) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8}, d.count.val = k → k ≤ 2 →
    Arena out done cur → Nonempty (DrainOut d out done cur)
  | k, d, out, done, cur, hk, hk2, h => by
    obtain ⟨hn⟩ := huf_next_out d (by omega)
    rcases hn.cases with hsym | herr | hnone
    · casesm* _ ∧ _
      rename_i h0 hres hc' hp he'
      obtain ⟨pu⟩ := push_spec out d.first h
      rcases pu.outcome with ⟨hlt, hr1, h1⟩ | ⟨hge, hr1, hf1⟩
      · obtain ⟨dr⟩ := drain_spec (k - 1) hn.dec' pu.fields' (by omega) (by omega) h1
        refine ⟨{
          res := dr.res
          dec' := dr.dec'
          out' := dr.out'
          loop_eq := by
            rw [decoder.drain_loop, hn.next_eq, hres]
            simp only [bind_ok, uncurry_apply_pair, pu.eq, hr1, dr.loop_eq]
          budget_eq := dr.budget_eq.trans pu.budget_eq
          arena_any := dr.arena_any
          no_err := fun he => by
            rcases dr.no_err (he' ▸ he) with ⟨hr, dok⟩ | ⟨hr, hov⟩
            · refine Or.inl ⟨hr, {
                arena := by
                  have ha := dok.arena
                  rw [hp]; simp only [List.append_assoc, List.singleton_append] at ha; exact ha
                count_zero := dok.count_zero
                error_false := dok.error_false
                state_eq := dok.state_eq.trans hn.state_eq
                failed_eq := dok.failed_eq.trans hn.failed_eq
                ended_eq := dok.ended_eq.trans hn.ended_eq
              }⟩
            · refine Or.inr ⟨hr, ?_⟩
              rw [pu.budget_eq] at hov
              rw [hp]; simp only [List.length_append, List.length_cons, List.length_nil] at hov ⊢; omega
          on_err := fun he => dr.on_err (he' ▸ he)
        }⟩
      · refine ⟨{
          res := .Err .TooLarge
          dec' := hn.dec'
          out' := out
          loop_eq := by
            rw [decoder.drain_loop, hn.next_eq, hres]
            simp only [bind_ok, uncurry_apply_pair, pu.eq, hr1, hf1]
          budget_eq := rfl
          arena_any := ⟨cur, h⟩
          no_err := fun _ => Or.inr ⟨rfl, by rw [hp]; simp only [List.length_cons]; omega⟩
          on_err := fun _ => Or.inr rfl
        }⟩
    · casesm* _ ∧ _
      rename_i h0 he hres hc0 he0
      refine ⟨{
        res := .Err .Compression
        dec' := hn.dec'
        out' := out
        loop_eq := by
          rw [decoder.drain_loop, hn.next_eq, hres]
          simp only [bind_ok, uncurry_apply_pair]
        budget_eq := rfl
        arena_any := ⟨cur, h⟩
        no_err := fun he' => by rw [he] at he'; cases he'
        on_err := fun _ => Or.inl rfl
      }⟩
    · obtain ⟨h0, he, hres, hd'⟩ := hnone
      refine ⟨{
        res := .Ok ()
        dec' := hn.dec'
        out' := out
        loop_eq := by
          rw [decoder.drain_loop, hn.next_eq, hres]
          simp only [bind_ok, uncurry_apply_pair]
        budget_eq := rfl
        arena_any := ⟨cur, h⟩
        no_err := fun he' => Or.inl ⟨rfl, {
          arena := by simp [pend, h0, h]
          count_zero := by rw [hd']; exact h0
          error_false := by rw [hd']; exact he'
          state_eq := hn.state_eq
          failed_eq := hn.failed_eq
          ended_eq := hn.ended_eq
        }⟩
        on_err := fun he' => by rw [he] at he'; cases he'
      }⟩
  termination_by k => k
  decreasing_by omega

/-! ## `put_huffman` -/

/-- Named result of `decoder.put_huffman_loop`. -/
structure PutHuffLoopOut (block : Slice U8) (start e pos : Usize) (dec : huffman.Decode)
    (out : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8) where
  res : core.result.Result Unit decoder.DecodeError
  out' : decoder.Fields
  loop_eq : decoder.put_huffman_loop block e out dec pos = ok (res, out')
  budget_eq : out'.budget = out.budget
  arena_any : ∃ c', Arena out' done c'
  huff_res : HuffResult (coded block start.val e.val) out.budget.val (flat done).length cur done out' res

theorem put_huffman_loop_spec (block : Slice U8) (start e : Usize) (he : e.val ≤ block.length) :
    ∀ (k : Nat) (pos : Usize) (dec : huffman.Decode) (out : decoder.Fields)
      {done : List Hpack.Decoded} {cur syms : List UInt8},
      e.val - pos.val = k → start.val ≤ pos.val → pos.val ≤ e.val →
      Ready (coded block start.val pos.val) syms dec → Arena out done (cur ++ syms) →
      Nonempty (PutHuffLoopOut block start e pos dec out done cur)
  | k, pos, dec, out, done, cur, syms, hk, hs, hpe, hd, ha => by
    by_cases hlt : pos.val < e.val
    · have c : pos < e := (UScalar.lt_equiv _ _).mpr hlt
      have hlb : pos.val < block.val.length := by simp only [Slice.length] at he; omega
      obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec block pos hlb)
      obtain ⟨by_out⟩ := huf_byte_out _ syms dec b hd
      obtain ⟨dr⟩ := drain_spec by_out.dec'.count.val by_out.dec' out rfl by_out.count_le ha
      have hnext : coded block start.val (pos.val + 1) =
          coded block start.val pos.val ++ [HuffmanRefines.oct b] := by
        rw [coded_succ block _ _ hs hlb, hbv]; rfl
      have hsplit := coded_split block start.val (pos.val + 1) e.val (by omega) (by omega)
      rcases by_out.branch with ⟨he1, hf1, hh1⟩ | hbad
      swap
      · have he1 := hbad.1
        obtain ⟨rr, more, hbits⟩ := hbad.2.2
        have hnone : huffmanDecode (coded block start.val e.val) = none := by
          rw [hsplit, hnext]; exact none_of_eos rr more hbits
        rcases dr.on_err he1 with hr1 | hr1
        · exact ⟨{
            res := .Err .Compression
            out' := dr.out'
            loop_eq := by
              rw [decoder.put_huffman_loop]
              simp only [c, ↓reduceIte, hb, by_out.byte_eq, bind_ok, decoder.drain, dr.loop_eq,
                hr1, uncurry_apply_pair]
            budget_eq := dr.budget_eq
            arena_any := dr.arena_any
            huff_res := hnone
          }⟩
        · exact ⟨{
            res := .Err .TooLarge
            out' := dr.out'
            loop_eq := by
              rw [decoder.put_huffman_loop]
              simp only [c, ↓reduceIte, hb, by_out.byte_eq, bind_ok, decoder.drain, dr.loop_eq,
                hr1, uncurry_apply_pair]
            budget_eq := dr.budget_eq
            arena_any := dr.arena_any
            huff_res := Or.inl hnone
          }⟩
      · rcases dr.no_err he1 with ⟨hr1, dok⟩ | ⟨hr1, hov⟩
        · obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
            (by have := block.property; simp only [Slice.length] at he; scalar_tac))
          have h1 : (1#usize).val = 1 := rfl
          rw [h1] at hp1v
          have hready : Ready (coded block start.val p1.val) (syms ++ pend by_out.dec') dr.dec' :=
            ready_mk (UScalar.eq_of_val_eq dok.count_zero) dok.error_false
              (dok.failed_eq.trans hf1) (dok.ended_eq.trans by_out.ended_eq)
              (by rw [hp1v, hnext, dok.state_eq]; exact hh1)
          obtain ⟨rec_out⟩ := put_huffman_loop_spec block start e he (k - 1) p1 dr.dec'
            dr.out' (cur := cur) (by omega) (by omega) (by omega) hready
            (by simpa only [List.append_assoc] using dok.arena)
          exact ⟨{
            res := rec_out.res
            out' := rec_out.out'
            loop_eq := by
              rw [decoder.put_huffman_loop]
              simp only [c, ↓reduceIte, hb, by_out.byte_eq, bind_ok, decoder.drain, dr.loop_eq,
                hr1, uncurry_apply_pair, hp1, rec_out.loop_eq]
            budget_eq := rec_out.budget_eq.trans dr.budget_eq
            arena_any := rec_out.arena_any
            huff_res := by have := rec_out.huff_res; rw [dr.budget_eq] at this; exact this
          }⟩
        · refine ⟨{
            res := .Err .TooLarge
            out' := dr.out'
            loop_eq := by
              rw [decoder.put_huffman_loop]
              simp only [c, ↓reduceIte, hb, by_out.byte_eq, bind_ok, decoder.drain, dr.loop_eq,
                hr1, uncurry_apply_pair]
            budget_eq := dr.budget_eq
            arena_any := dr.arena_any
            huff_res := ?_
          }⟩
          show huffmanDecode _ = none ∨ _
          cases hdec : huffmanDecode (coded block start.val e.val) with
          | none => exact Or.inl rfl
          | some s =>
            refine Or.inr ⟨s, rfl, ?_⟩
            have hready : Ready (coded block start.val pos.val ++ [HuffmanRefines.oct b])
                (syms ++ pend by_out.dec') { by_out.dec' with count := 0#u8 } :=
              ready_mk rfl he1 hf1 by_out.ended_eq hh1
            have hpre := ready_prefix hready (coded block (pos.val + 1) e.val) s
              (by rw [← hnext, ← hsplit]; exact (huffmanDecode_iff _ _).mp hdec)
            have := hpre.length_le
            simp only [List.length_append] at this hov
            omega
    · have c : ¬ pos < e := fun c => hlt ((UScalar.lt_equiv _ _).mp c)
      have hpos : pos.val = e.val := by omega
      obtain ⟨d', hend⟩ := HuffmanRefines.end_spec (coded block start.val pos.val) syms dec hd
      rw [hpos] at hd
      by_cases hp : Padded dec.state.val
      · exact ⟨{
          res := .Ok ()
          out' := out
          loop_eq := by
            rw [decoder.put_huffman_loop]
            simp only [c, ↓reduceIte, hend, bind_ok, hp, uncurry_apply_pair]
          budget_eq := rfl
          arena_any := ⟨_, ha⟩
          huff_res := ⟨syms, (huffmanDecode_iff _ _).mpr (holds_accept (ready_holds hd) hp), ha⟩
        }⟩
      · exact ⟨{
          res := .Err .Compression
          out' := out
          loop_eq := by
            rw [decoder.put_huffman_loop]
            simp only [c, ↓reduceIte, hend, bind_ok, hp, uncurry_apply_pair]
          budget_eq := rfl
          arena_any := ⟨_, ha⟩
          huff_res := by
            show huffmanDecode _ = none
            cases hdec : huffmanDecode (coded block start.val e.val) with
            | none => rfl
            | some s =>
              exact absurd (holds_decodes (ready_holds hd) ((huffmanDecode_iff _ _).mp hdec)).2 hp
        }⟩
  termination_by k => k
  decreasing_by omega

/-- Named result of `decoder.put_huffman`. -/
structure PutHuffOut (block : Slice U8) (start e : Usize)
    (out : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8) where
  res : core.result.Result Unit decoder.DecodeError
  out' : decoder.Fields
  eq : decoder.put_huffman block start e out = ok (res, out')
  budget_eq : out'.budget = out.budget
  arena_any : ∃ c', Arena out' done c'
  huff_res : HuffResult (coded block start.val e.val) out.budget.val (flat done).length cur done out' res

theorem put_huffman_spec (block : Slice U8) (start e : Usize) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8} (h1 : start.val ≤ e.val)
    (he : e.val ≤ block.length) (ha : Arena out done cur) :
    Nonempty (PutHuffOut block start e out done cur) := by
  obtain ⟨d0, hn, h0⟩ := HuffmanRefines.new_spec
  obtain ⟨lo⟩ := put_huffman_loop_spec block start e he _ start d0 out rfl (Nat.le_refl _) h1
    (by simpa [coded, octs] using h0) (by simpa using ha)
  exact ⟨{
    res := lo.res
    out' := lo.out'
    eq := by unfold decoder.put_huffman; simp only [hn, bind_ok, lo.loop_eq]
    budget_eq := lo.budget_eq
    arena_any := lo.arena_any
    huff_res := lo.huff_res
  }⟩

/-! ## `read_string` -/

/-- Named result of `decoder.read_string`. -/
structure ReadStrOut (L : Hpack.Limits) (block : Slice U8) (here : Usize) (bound : decoder.Bound)
    (out : decoder.Fields) (done : List Hpack.Decoded) (cur : List UInt8) where
  res : core.result.Result Usize decoder.DecodeError
  out' : decoder.Fields
  eq : decoder.read_string block here bound out = ok (res, out')
  budget_eq : out'.budget = out.budget
  arena_any : ∃ c', Arena out' done c'
  str_res : StrResult L (octs (block.val.drop here.val)) block here.val out.budget.val
    (flat done).length cur done out' res

theorem read_string_spec (L : Hpack.Limits) (block : Slice U8) (here : Usize) (bound : decoder.Bound)
    (hv : bound.value_max.val = L.maxValue .stringLength)
    (ho : bound.octets_max.val = L.maxOctets .stringLength) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8} (hat : here.val ≤ block.length)
    (ha : Arena out done cur) :
    Nonempty (ReadStrOut L block here bound out done cur) := by
  by_cases hend : block.length ≤ here.val
  · have c : here ≥ Slice.len block := (UScalar.le_equiv _ _).mpr (by simpa using hend)
    exact ⟨{
      res := .Err .Compression
      out' := out
      eq := by unfold decoder.read_string; simp only [c, ↓reduceIte]
      budget_eq := rfl
      arena_any := ⟨_, ha⟩
      str_res := by
        show Hpack.Reference.readStr L _ = none
        rw [List.drop_eq_nil_of_le (by simpa using hend)]
        rfl
    }⟩
  have c : ¬ here ≥ Slice.len block := fun c => hend (by simpa using (UScalar.le_equiv _ _).mp c)
  have hlt : here.val < block.val.length := by simp only [Slice.length] at hend; omega
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec block here hlt)
  have hcons := octs_drop_cons block here.val hlt
  rw [← hbv] at hcons
  obtain ⟨ri, hri, hres⟩ := read_integer_spec L .stringLength block here 7#u8
    Hpack.Reference.N7 rfl bound hv ho (by simpa using hat)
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
    exact ⟨{
      res := .Err .Compression
      out' := out
      eq := by
        unfold decoder.read_string
        simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_err,
          Library.result_residual_same]
      budget_eq := rfl
      arena_any := ⟨_, ha⟩
      str_res := by show Hpack.Reference.readStr L _ = none; rw [hread, hnone]
    }⟩
  | Ok p =>
    obtain ⟨v, next⟩ := p
    obtain ⟨hint, hnx, hnl⟩ := hres
    rw [hint] at hread
    simp only at hread
    obtain ⟨i5, hi5, hi5v, -⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len block) (y := next)
      (by simpa using hnl))
    have hrl : (octs (block.val.drop next.val)).length = block.val.length - next.val := by
      simp [octs]
    have hi6 : (UScalar.cast .U64 i5).val = block.val.length - next.val := by
      rw [cast_u64_usize, hi5v]; simp
    by_cases big : v.val > block.val.length - next.val
    · have c1 : v > UScalar.cast .U64 i5 := (UScalar.lt_equiv _ _).mpr (by rw [hi6]; exact big)
      exact ⟨{
        res := .Err .Compression
        out' := out
        eq := by
          unfold decoder.read_string
          simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_ok,
            uncurry_apply_pair, hi5, c1]
        budget_eq := rfl
        arena_any := ⟨_, ha⟩
        str_res := by
          show Hpack.Reference.readStr L _ = none
          rw [hread, ite_eq_right (by rw [hrl]; omega)]
      }⟩
    have c1 : ¬ v > UScalar.cast .U64 i5 := fun c1 => big (by
      have := (UScalar.lt_equiv _ _).mp c1; rw [hi6] at this; exact this)
    have hi7 : (UScalar.cast .Usize v).val = v.val :=
      HpackParserWork.checked_length_cast v i5 (by
        apply (UScalar.le_equiv _ _).mpr; rw [hi6]; omega)
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := next) (y := UScalar.cast .Usize v)
      (by rw [hi7]; have := block.property; scalar_tac))
    rw [hi7] at hev
    have hfits : v.val ≤ (octs (block.val.drop next.val)).length := by rw [hrl]; omega
    rw [ite_eq_left hfits] at hread
    have htake : (octs (block.val.drop next.val)).take v.val = coded block next.val e.val := by
      simp only [coded, octs, List.map_take]; congr 2; omega
    have hdrop : (octs (block.val.drop next.val)).drop v.val = octs (block.val.drop e.val) := by
      simp only [octs, ← List.map_drop, List.drop_drop]; congr 2; omega
    rw [htake, hdrop] at hread
    have hel : e.val ≤ block.length := by simp only [Slice.length]; omega
    by_cases hc : 128 ≤ b.val
    · simp only [hc, ↓reduceIte] at hread
      obtain ⟨ph⟩ := put_huffman_spec block next e out (by omega) hel ha
      have hres1 := ph.huff_res
      cases hpr : ph.res with
      | Ok u =>
        cases u
        rw [hpr] at hres1
        obtain ⟨s, hs, has⟩ := hres1
        exact ⟨{
          res := .Ok e
          out' := ph.out'
          eq := by
            unfold decoder.read_string
            simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_ok,
              uncurry_apply_pair, hi5, c1, he, coded_flag b, hc, decide_true, ph.eq, hpr]
          budget_eq := ph.budget_eq
          arena_any := ph.arena_any
          str_res := ⟨{
            str := s, read_eq := by rw [hread, hs]; rfl, arena := has,
            start_lt := by omega, e_le := hel }⟩
        }⟩
      | Err e1 =>
        rw [hpr] at hres1
        cases e1 with
        | Compression =>
          exact ⟨{
            res := .Err .Compression
            out' := ph.out'
            eq := by
              unfold decoder.read_string
              simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_ok,
                uncurry_apply_pair, hi5, c1, he, coded_flag b, hc, decide_true, ph.eq, hpr]
            budget_eq := ph.budget_eq
            arena_any := ph.arena_any
            str_res := by show Hpack.Reference.readStr L _ = none; rw [hread, hres1]; rfl
          }⟩
        | TooLarge =>
          exact ⟨{
            res := .Err .TooLarge
            out' := ph.out'
            eq := by
              unfold decoder.read_string
              simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_ok,
                uncurry_apply_pair, hi5, c1, he, coded_flag b, hc, decide_true, ph.eq, hpr]
            budget_eq := ph.budget_eq
            arena_any := ph.arena_any
            str_res := by
              rcases hres1 with hn | ⟨s, hs, hov⟩
              · exact Or.inl (by rw [hread, hn]; rfl)
              · exact Or.inr ⟨s, _, by rw [hread, hs]; rfl, hov⟩
          }⟩
    · simp only [hc, ↓reduceIte] at hread
      obtain ⟨s, hs, hs1, -⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := next, «end» := e }
          block (by show next.val ≤ e.val; omega) (by show e.val ≤ block.length; exact hel))
      have hsv : octs s.val = coded block next.val e.val := by
        rw [hs1]; simp only [coded, List.slice]
      obtain ⟨ex⟩ := extend_spec out s ha
      rcases ex.outcome with ⟨_, hr1, has⟩ | ⟨hov, hr1, hf1⟩
      · exact ⟨{
          res := .Ok e
          out' := ex.fields'
          eq := by
            unfold decoder.read_string
            simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_ok,
              uncurry_apply_pair, hi5, c1, he, coded_flag b, hc, decide_false, Bool.false_eq_true,
              core.slice.index.Slice.index, hs, ex.eq, hr1]
          budget_eq := ex.budget_eq
          arena_any := ⟨_, has⟩
          str_res := ⟨{
            str := octs s.val, read_eq := by rw [hread, hsv], arena := has,
            start_lt := by omega, e_le := hel }⟩
        }⟩
      · exact ⟨{
          res := .Err .TooLarge
          out' := out
          eq := by
            unfold decoder.read_string
            simp only [c, ↓reduceIte, hb, bind_ok, lift, hri, Library.result_branch_ok,
              uncurry_apply_pair, hi5, c1, he, coded_flag b, hc, decide_false, Bool.false_eq_true,
              core.slice.index.Slice.index, hs, ex.eq, hr1, hf1]
          budget_eq := rfl
          arena_any := ⟨_, ha⟩
          str_res := Or.inr ⟨_, _, hread, by
            have : (coded block next.val e.val).length = s.length := by rw [← hsv]; simp [octs]
            rw [this]; omega⟩
        }⟩

/-! ## `put_static` -/

/-- Named result of `decoder.put_static` (and `decoder.Decoder.put_indexed`). -/
structure PutIdxOut (look : Option Hpack.Field) (whole : Bool) (out : decoder.Fields)
    (done : List Hpack.Decoded) (cur : List UInt8)
    (call : Result (core.result.Result Usize decoder.DecodeError × decoder.Fields)) where
  res : core.result.Result Usize decoder.DecodeError
  out' : decoder.Fields
  eq : call = ok (res, out')
  budget_eq : out'.budget = out.budget
  arena_any : ∃ c', Arena out' done c'
  idx_res : IdxResult look whole out.budget.val (flat done).length cur done out' res

theorem put_static_spec (i : U64) (whole : Bool) (dyn : List Hpack.Field) (out : decoder.Fields)
    {done : List Hpack.Decoded} {cur : List UInt8} (hi : i.val ≤ 61) (ha : Arena out done cur) :
    Nonempty (PutIdxOut (Hpack.lookup dyn i.val) whole out done cur (decoder.put_static i whole out)) := by
  by_cases h0 : i.val = 0
  · exact ⟨{
      res := .Err .Compression
      out' := out
      eq := by
        unfold decoder.put_static
        rw [static_entry_none i (Or.inl h0)]
        simp only [bind_ok]
      budget_eq := rfl
      arena_any := ⟨_, ha⟩
      idx_res := by show Hpack.lookup dyn i.val = none; simp [Hpack.lookup, h0]
    }⟩
  obtain ⟨n, v, hs, hl⟩ := static_entry_some i (by omega) hi
  have hlook : Hpack.lookup dyn i.val = some ⟨octs n.val, octs v.val⟩ := by
    rw [lookup_static dyn i.val (by omega) hi, hl]
  have hnl : (octs n.val).length = n.length := by simp [octs]
  have hvl : (octs v.val).length = v.length := by simp [octs]
  obtain ⟨e1⟩ := extend_spec out n ha
  rcases e1.outcome with ⟨hfit1, hr1, ha1⟩ | ⟨hov1, hr1, hf1⟩
  · cases whole with
    | true =>
      obtain ⟨e2⟩ := extend_spec e1.fields' v ha1
      rcases e2.outcome with ⟨hfit2, hr2, ha2⟩ | ⟨hov2, hr2, hf2⟩
      · exact ⟨{
          res := .Ok (Slice.len n)
          out' := e2.fields'
          eq := by
            unfold decoder.put_static
            simp only [hs, bind_ok, uncurry_apply_pair, e1.eq, hr1, ↓reduceIte, e2.eq, hr2]
          budget_eq := e2.budget_eq.trans e1.budget_eq
          arena_any := ⟨_, ha2⟩
          idx_res := ⟨_, hlook, by simp [hnl], by simpa [List.append_assoc] using ha2⟩
        }⟩
      · exact ⟨{
          res := .Err .TooLarge
          out' := e1.fields'
          eq := by
            unfold decoder.put_static
            simp only [hs, bind_ok, uncurry_apply_pair, e1.eq, hr1, ↓reduceIte, e2.eq, hr2, hf2]
          budget_eq := e1.budget_eq
          arena_any := ⟨_, ha1⟩
          idx_res := ⟨_, hlook, by
            simp only [↓reduceIte, List.length_append] at hov2 ⊢
            rw [e1.budget_eq] at hov2; omega⟩
        }⟩
    | false =>
      exact ⟨{
        res := .Ok (Slice.len n)
        out' := e1.fields'
        eq := by
          unfold decoder.put_static
          simp only [hs, bind_ok, uncurry_apply_pair, e1.eq, hr1, Bool.false_eq_true, ↓reduceIte]
        budget_eq := e1.budget_eq
        arena_any := ⟨_, ha1⟩
        idx_res := ⟨_, hlook, by simp [hnl], by simpa using ha1⟩
      }⟩
  · exact ⟨{
      res := .Err .TooLarge
      out' := out
      eq := by
        unfold decoder.put_static
        simp only [hs, bind_ok, uncurry_apply_pair, e1.eq, hr1, hf1]
      budget_eq := rfl
      arena_any := ⟨_, ha⟩
      idx_res := ⟨_, hlook, by cases whole <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    }⟩

/-! ## Loop work characterizations (`drain_loop`, `put_huffman_loop`) -/

namespace Work

abbrev hnext := huffman.Decode.symbol
abbrev hbyte := huffman.Decode.Insts.Fictionet_codecParseBytewise.byte
abbrev Status := core.result.Result Unit decoder.DecodeError

/-- The iterations of `drain_loop`, the final one included. -/
inductive DrainRun : huffman.Decode → decoder.Fields → Nat →
    Status × huffman.Decode × decoder.Fields → Prop
  | stop {d d1 : huffman.Decode} (out : decoder.Fields) (hn : hnext d = ok (none, d1)) :
      DrainRun d out 1 (.Ok (), d1, out)
  | bad {d d1 : huffman.Decode} (out : decoder.Fields) {e : huffman.Error}
      (hn : hnext d = ok (some (.Err e), d1)) :
      DrainRun d out 1 (.Err .Compression, d1, out)
  | full {d d1 : huffman.Decode} {out out1 : decoder.Fields} {sym : U8} {x : decoder.DecodeError}
      (hn : hnext d = ok (some (.Ok sym), d1)) (hp : decoder.Fields.push out sym = ok (.Err x, out1)) :
      DrainRun d out 1 (.Err x, d1, out1)
  | step {d d1 : huffman.Decode} {out out1 : decoder.Fields} {sym : U8} {n : Nat}
      {r : Status × huffman.Decode × decoder.Fields}
      (hn : hnext d = ok (some (.Ok sym), d1)) (hp : decoder.Fields.push out sym = ok (.Ok (), out1))
      (rest : DrainRun d1 out1 n r) : DrainRun d out (n + 1) r

theorem DrainRun.realizes {d : huffman.Decode} {out : decoder.Fields} {n : Nat}
    {r : Status × huffman.Decode × decoder.Fields} (run : DrainRun d out n r) :
    decoder.drain_loop d out = ok r := by
  induction run with
  | stop out hn => rw [decoder.drain_loop]; simp [hn]
  | bad out hn => rw [decoder.drain_loop]; simp [hn]
  | full hn hp => rw [decoder.drain_loop]; simp [hn, hp]
  | step hn hp rest ih => rw [decoder.drain_loop]; simp [hn, hp, ih]

/-- Each iteration but the last takes one held symbol. -/
theorem DrainRun.count {d : huffman.Decode} {out : decoder.Fields} {n : Nat}
    {r : Status × huffman.Decode × decoder.Fields} (run : DrainRun d out n r) :
    n ≤ d.count.val + 1 := by
  induction run with
  | stop => omega
  | bad => omega
  | full => omega
  | step hn hp rest ih =>
    have := HpackParserWork.symbol_decreases hn
    omega

theorem DrainRun.of_ok : ∀ (k : Nat) (d : huffman.Decode) (out : decoder.Fields)
    (r : Status × huffman.Decode × decoder.Fields),
    d.count.val = k → decoder.drain_loop d out = ok r → ∃ n, DrainRun d out n r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d out r hk h
    obtain ⟨o, d1, hn, hcase⟩ := HuffmanRefines.next_progress d
    rw [decoder.drain_loop, hn] at h
    simp only [bind_ok, uncurry_apply_pair] at h
    rcases hcase with ⟨rfl, hc⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp only at h
      obtain ⟨q, hp, h⟩ := bind_ok_inv h
      obtain ⟨r1, out1⟩ := q
      rcases r1 with ⟨⟩ | x
      · simp only [uncurry_apply_pair] at h
        obtain ⟨n, run⟩ := ih d1.count.val (by omega) d1 out1 r rfl h
        exact ⟨n + 1, DrainRun.step hn hp run⟩
      · simp only [uncurry_apply_pair] at h
        exact ⟨1, Result.ok_injective h ▸ DrainRun.full hn hp⟩
    · simp only at h
      exact ⟨1, Result.ok_injective h ▸ DrainRun.bad out hn⟩
    · simp only at h
      exact ⟨1, Result.ok_injective h ▸ DrainRun.stop out hn⟩

/-- The iterations of `put_huffman_loop` and of the drains it runs, the
final check included. -/
inductive HufRun (block : Slice U8) (e : Usize) : decoder.Fields → huffman.Decode → Usize → Nat →
    Status × decoder.Fields → Prop
  | ended {out : decoder.Fields} {dec d1 : huffman.Decode} {pos : Usize}
      (h : ¬ pos < e) (he : huffman.Decode.end dec = ok (.Ok (), d1)) :
      HufRun block e out dec pos 1 (.Ok (), out)
  | unpadded {out : decoder.Fields} {dec d1 : huffman.Decode} {pos : Usize} {x : huffman.Error}
      (h : ¬ pos < e) (he : huffman.Decode.end dec = ok (.Err x, d1)) :
      HufRun block e out dec pos 1 (.Err .Compression, out)
  | bad {out out1 : decoder.Fields} {dec d1 d2 : huffman.Decode} {pos : Usize} {b : U8} {m : Nat}
      {x : decoder.DecodeError} (h : pos < e) (hb : Slice.index_usize block pos = ok b)
      (hy : hbyte dec b = ok d1) (hd : DrainRun d1 out m (.Err x, d2, out1)) :
      HufRun block e out dec pos (m + 1) (.Err x, out1)
  | step {out out1 : decoder.Fields} {dec d1 d2 : huffman.Decode} {pos p1 : Usize} {b : U8}
      {m n : Nat} {r : Status × decoder.Fields} (h : pos < e)
      (hb : Slice.index_usize block pos = ok b) (hy : hbyte dec b = ok d1)
      (hd : DrainRun d1 out m (.Ok (), d2, out1)) (hp : pos + 1#usize = ok p1)
      (rest : HufRun block e out1 d2 p1 n r) : HufRun block e out dec pos (m + 1 + n) r

theorem HufRun.realizes {block : Slice U8} {e : Usize} {out : decoder.Fields} {dec : huffman.Decode}
    {pos : Usize} {n : Nat} {r : Status × decoder.Fields} (run : HufRun block e out dec pos n r) :
    decoder.put_huffman_loop block e out dec pos = ok r := by
  induction run with
  | ended h he => rw [decoder.put_huffman_loop]; simp [h, he]
  | unpadded h he => rw [decoder.put_huffman_loop]; simp [h, he]
  | bad h hb hy hd => rw [decoder.put_huffman_loop]; simp [h, hb, hy, hd.realizes]
  | step h hb hy hd hp rest ih =>
    rw [decoder.put_huffman_loop]; simp [h, hb, hy, hd.realizes, hp, ih]

/-- At most 258 iterations per coded octet (one, and at most 257 of a drain),
plus one. -/
theorem HufRun.count {block : Slice U8} {e : Usize} {out : decoder.Fields} {dec : huffman.Decode}
    {pos : Usize} {n : Nat} {r : Status × decoder.Fields} (run : HufRun block e out dec pos n r) :
    n ≤ 258 * (e.val - pos.val) + 1 := by
  induction run with
  | ended => omega
  | unpadded => omega
  | @bad out out1 dec d1 d2 pos b m x h hb hy hd =>
    have := hd.count
    have := u8_lt d1.count
    have := (UScalar.lt_equiv _ _).mp h
    omega
  | @step out out1 dec d1 d2 pos p1 b m n r h hb hy hd hp rest ih =>
    have := hd.count
    have := u8_lt d1.count
    have hlt := (UScalar.lt_equiv _ _).mp h
    obtain ⟨p1', hp1, hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
      (by have := e.hmax; scalar_tac))
    rw [hp1] at hp
    have := Result.ok_injective hp
    subst this
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hv
    omega

theorem HufRun.of_ok (block : Slice U8) (e : Usize) : ∀ (k : Nat) (out : decoder.Fields)
    (dec : huffman.Decode) (pos : Usize) (r : Status × decoder.Fields),
    e.val - pos.val = k → decoder.put_huffman_loop block e out dec pos = ok r →
    ∃ n, HufRun block e out dec pos n r := by
  intro k
  induction k with
  | zero =>
    intro out dec pos r hk h
    have c : ¬ pos < e := fun c => by have := (UScalar.lt_equiv _ _).mp c; omega
    rw [decoder.put_huffman_loop] at h
    simp only [c, ↓reduceIte] at h
    obtain ⟨q, he, h⟩ := bind_ok_inv h
    obtain ⟨st, d1⟩ := q
    rcases st with ⟨⟩ | x
    · simp only [uncurry_apply_pair] at h
      exact ⟨1, Result.ok_injective h ▸ HufRun.ended c he⟩
    · simp only [uncurry_apply_pair] at h
      exact ⟨1, Result.ok_injective h ▸ HufRun.unpadded c he⟩
  | succ k ih =>
    intro out dec pos r hk h
    have c : pos < e := (UScalar.lt_equiv _ _).mpr (by omega)
    rw [decoder.put_huffman_loop] at h
    simp only [c, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    obtain ⟨d1, hy, h⟩ := bind_ok_inv h
    obtain ⟨q, hd, h⟩ := bind_ok_inv h
    obtain ⟨st, d2, out1⟩ := q
    obtain ⟨m, drun⟩ := DrainRun.of_ok d1.count.val d1 out _ rfl hd
    rcases st with ⟨⟩ | x
    · simp only [uncurry_apply_pair] at h
      obtain ⟨p1, hp, h⟩ := bind_ok_inv h
      obtain ⟨p1', hp1, hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have := e.hmax; have := (UScalar.lt_equiv _ _).mp c; scalar_tac))
      rw [hp1] at hp
      have := Result.ok_injective hp
      subst this
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hv
      obtain ⟨n, run⟩ := ih out1 d2 p1' r (by omega) h
      exact ⟨m + 1 + n, HufRun.step c hb hy drun hp1 run⟩
    · simp only [uncurry_apply_pair] at h
      exact ⟨m + 1, Result.ok_injective h ▸ HufRun.bad c hb hy drun⟩

end Work

end HpackRefines
