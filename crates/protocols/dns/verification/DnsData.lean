import FictionetProtoDns
import Library
import Dns.Witnesses.Fixtures
import DnsName
import DnsChars
import DnsNameRun

/-! # Character-string RDATA through the reader: `ReadMessage::run`

Once a record's fixed octets are in, the reader is in its data stage with
the record's `DataRule`, and `ReadMessage::run` takes the RDATA: each move
passes the octets the rule needs no look at (`DataRule::skip`) and checks
the last of them (`ReadMessage::byte`, through `DataRule::byte`); at the
end of RDATA it checks the rule's end (`record_done`, `DataRule::finish`)
and completes the record. This file proves that for the character-string
types, TXT and HINFO, `ReadMessage::run` over the RDATA completes the
record exactly when the RFC spec's `Dns.decodeRData` decodes it, and
refuses it otherwise (RFC 1035 3.3.2, 3.3.14). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsChars (St step)

abbrev RM := dns_message.ReadMessage

abbrev full := dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full
abbrev rbyte := dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
abbrev runLoop := dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop

/-! ## The reader between moves -/

theorem full_data (m : RM) (ho : m.out = none) (hs : m.stage = .Data) : full m = ok false := by
  simp [full, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, ho, hs,
    core.option.Option.is_some]

theorem full_out (m : RM) (v : core.result.Result (fictionet_codec.parse.Fed dns_message.Event)
    dns_message.Error) (ho : m.out = some v) : full m = ok true := by
  simp [full, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, ho,
    core.option.Option.is_some]

/-- Once the reader has an outcome, its loop stops. -/
theorem loop_out (m : RM) (bytes : Slice U8) (taken : Usize)
    (v : core.result.Result (fictionet_codec.parse.Fed dns_message.Event) dns_message.Error)
    (ho : m.out = some v) : runLoop m bytes taken true = ok (taken, m) := by
  rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
  have := full_out m v ho
  simp only [full] at this
  simp [this]

/-! ## Completing a record -/

/-- `advance` always returns: it walks past the sections with no items
left. -/
theorem advance_loop_ok : ∀ (n : Nat) (m : RM), 4 - m.section.val = n →
    ∃ r, dns_message.ReadMessage.advance_loop m = ok r ∧ r.2.2.2.2.2.2.2.2.2.2 = m.out := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hn
  rw [dns_message.ReadMessage.advance_loop]
  by_cases hlt : m.section.val < 4
  · obtain ⟨c, hc, -⟩ := Library.ok_of_spec (Array.index_usize_spec m.counts m.section (by simp; omega))
    by_cases h0 : c = 0#u16
    · have hsat : (core.num.Usize.saturating_add m.section 1#usize).val = m.section.val + 1 := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
        have : m.section.val + 1 ≤ Usize.max := by scalar_tac
        simp; omega
      obtain ⟨r, hr, hro⟩ := ih (4 - (m.section.val + 1)) (by omega)
        { m with «section» := core.num.Usize.saturating_add m.section 1#usize } (by rw [← hsat])
      refine ⟨r, ?_, hro⟩
      simp [lift, Array.to_slice, Slice.len, hlt, hc, h0, hr]
    · exact ⟨(m.lengths, m.offset, m.counts, m.section, m.name, m.labels, m.fixed, m.record, m.data,
        m.opt_seen, m.out), by simp [lift, Array.to_slice, Slice.len, hlt, hc, h0], rfl⟩
  · exact ⟨(m.lengths, m.offset, m.counts, m.section, m.name, m.labels, m.fixed, m.record, m.data,
        m.opt_seen, m.out), by simp [lift, Array.to_slice, Slice.len, hlt], rfl⟩

theorem advance_ok (m : RM) : ∃ m', dns_message.ReadMessage.advance m = ok m' := by
  obtain ⟨⟨a, i, a1, i1, nm, a2, a3, r, dr, b, o⟩, hr, -⟩ := advance_loop_ok _ m rfl
  refine ⟨⟨a, i, (if 4 ≤ i1.val then dns_message.Stage.Done else dns_message.Stage.Name), a1, i1,
    nm, ⟨.Ok false, i, 0#u8, 0#u8, none, 0#usize, .Allowed⟩, a2, a3, 0#usize, r, dr, b, o⟩, ?_⟩
  by_cases h4 : 4 ≤ i1.val <;> simp [dns_message.ReadMessage.advance, hr, h4, DnsName.nameScan_new_eq]

/-- What `advance` returns. -/
noncomputable def adv (m : RM) : RM := Classical.choose (advance_ok m)

theorem advance_adv (m : RM) : dns_message.ReadMessage.advance m = ok (adv m) :=
  Classical.choose_spec (advance_ok m)

theorem u16_sub_some (a b : U16) (h : b.val ≤ a.val) :
    ∃ z : U16, U16.checked_sub a b = some z ∧ z.val = a.val - b.val := by
  have hs := U16.checked_sub_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · omega

/-- An item of a section with items left completes: the reader has its
event. -/
theorem complete_ok (m : RM) (ev : dns_message.Event) (hs : m.section.val < 4)
    (hc : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ m', dns_message.ReadMessage.complete m ev = ok (.Ok (), m') ∧
      ∃ f, m'.out = some (.Ok f) := by
  have hlt : m.section.val < m.counts.val.length := by simp; omega
  have hget : m.counts.val[m.section.val]! = m.counts.val[m.section.val]'hlt := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  have hpos : 1 ≤ (m.counts.val[m.section.val]'hlt).val := by
    rw [← hget]
    rcases Nat.eq_zero_or_pos (m.counts.val[m.section.val]!).val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hc
    · exact h
  obtain ⟨z, hz, -⟩ := u16_sub_some (m.counts.val[m.section.val]'hlt) 1#u16 (by simpa using hpos)
  simp [dns_message.ReadMessage.complete, lift, Array.to_slice_mut, core.slice.Slice.get_mut,
    Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val, List.getElem?_eq_getElem hlt, bind_ok,
    hz, core.option.Option.ok_or, Library.result_branch_ok, advance_adv]
  split <;> simp_all

/-- The end of RDATA: the rule's end decides; a rule that ends well
completes the record. -/
theorem record_done_eq (m : RM) (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hc : m.counts.val[m.section.val]! ≠ 0#u16)
    (fr : core.result.Result Unit dns_message.Error)
    (hf : dns_message.DataRule.finish m.data = ok fr) :
    ∃ res m', dns_message.ReadMessage.record_done m = ok (res, m') ∧
      (fr = .Ok () → res = .Ok () ∧ ∃ f, m'.out = some (.Ok f)) ∧
      (∀ e, fr = .Err e → res = .Err e) := by
  rcases fr with u | e
  · have hsec : m.section.val = 1 ∨ m.section.val = 2 ∨ m.section.val = 3 := by omega
    obtain ⟨m', hm', f, hf'⟩ := complete_ok m
      (.Record (if m.section.val = 1 then .Answer else if m.section.val = 2 then .Authority
        else .Additional) m.record) (by omega) hc
    refine ⟨.Ok (), m', ?_, fun _ => ⟨rfl, f, hf'⟩, fun e h => by cases h⟩
    rcases hsec with h | h | h <;>
      simp [dns_message.ReadMessage.record_done, hf, Library.result_branch_ok, h] at hm' ⊢ <;>
      exact hm'
  · refine ⟨.Err e, m, ?_, ?_, ?_⟩
    · simp [dns_message.ReadMessage.record_done, hf, Library.result_branch_err,
        Library.result_residual_same]
    · intro h; cases h
    · intro e' h; cases h; rfl

/-! ## Slices -/

theorem get_to (z : Slice U8) (n : Usize) (h : n.val ≤ z.val.length) :
    ∃ p : Slice U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) z
      { «end» := n } = ok (some p) ∧ p.val = z.val.take n.val := by
  have h' : n ≤ z.length := by scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice]
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get, h', ↓reduceIte]
  exact ⟨_, rfl, by simp [List.slice]⟩

theorem get_from (z : Slice U8) (n : Usize) (h : n.val ≤ z.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) z
      { start := n } = ok (some (z.drop n)) := by
  have h' : n ≤ z.length := by scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice]
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get, h', ↓reduceIte]

theorem get_at (z : Slice U8) (i : Usize) (h : i.val < z.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) z i =
      ok (some (z.val[i.val]'h)) := by
  simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem usize_sat_sub_val (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hb := x.hBounds
  have h : (core.num.Usize.saturating_sub x y).val =
      (max 0 (x.val - y.val)) % 2 ^ UScalarTy.Usize.numBits := by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat]
  rw [h, Nat.mod_eq_of_lt (by omega)]
  omega

theorem usize_sub_some (a b : Usize) (h : b.val ≤ a.val) :
    ∃ z : Usize, Usize.checked_sub a b = some z ∧ z.val = a.val - b.val := by
  have hs := Usize.checked_sub_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · omega

/-! ## One RDATA octet through `ReadMessage::byte` -/

theorem usize_succ_some (o : Usize) (h : o.val + 1 ≤ Usize.max) :
    ∃ v : Usize, Usize.checked_add o 1#usize = some v ∧ v.val = o.val + 1 := by
  obtain ⟨v, hv, hvv⟩ := DnsName.usize_add_some o 1#usize (by simpa using h)
  exact ⟨v, hv, by simpa using hvv⟩

/-- An octet the rule refuses: the reader fails with the rule's error. -/
theorem rbyte_failed (m : RM) (b : U8) (e : dns_message.Error) (hs : m.stage = .Data)
    (ho : m.out = none) (hmax : m.offset.val + 1 ≤ Usize.max)
    (hb : dns_message.DataRule.byte m.data b m.offset m.lengths m.labels =
      ok (.Failed e, m.lengths, m.labels)) :
    ∃ m', rbyte m b = ok m' ∧ m'.out = some (.Err e) := by
  obtain ⟨v, hv, -⟩ := usize_succ_some m.offset hmax
  refine ⟨{ m with offset := v, data := .Failed e, stage := .Done, out := some (.Err e) }, ?_, rfl⟩
  simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
    full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv, core.option.Option.ok_or,
    Library.result_branch_ok, hs, hb, dns_message.ReadMessage.settle]

/-- A character-string octet the rule takes, before the end of RDATA: the
reader moves on with the new rule. -/
theorem rbyte_chars_more (m : RM) (b : U8) (l : U8) (c : Usize) (p : Bool) (hs : m.stage = .Data)
    (ho : m.out = none) (hmax : m.offset.val + 1 ≤ Usize.max)
    (hend : m.offset.val + 1 ≠ m.record.data.end.val)
    (hb : dns_message.DataRule.byte m.data b m.offset m.lengths m.labels =
      ok (.Characters l c p, m.lengths, m.labels)) :
    ∃ v : Usize, v.val = m.offset.val + 1 ∧
      rbyte m b = ok { m with offset := v, data := .Characters l c p } := by
  obtain ⟨v, hv, hvv⟩ := usize_succ_some m.offset hmax
  have hne : v ≠ m.record.data.end := fun h => hend (by rw [← hvv, h])
  refine ⟨v, hvv, ?_⟩
  simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
    full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv, core.option.Option.ok_or,
    Library.result_branch_ok, hs, hb, dns_message.ReadMessage.settle, hne]

/-- A character-string octet the rule takes, at the end of RDATA: the
rule's end decides, and a rule that ends well completes the record. -/
theorem rbyte_chars_end (m : RM) (b : U8) (l : U8) (c : Usize) (p : Bool) (hs : m.stage = .Data)
    (ho : m.out = none) (hmax : m.offset.val + 1 ≤ Usize.max)
    (hend : m.offset.val + 1 = m.record.data.end.val)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hc : m.counts.val[m.section.val]! ≠ 0#u16)
    (fr : core.result.Result Unit dns_message.Error)
    (hf : dns_message.DataRule.finish (.Characters l c p) = ok fr)
    (hb : dns_message.DataRule.byte m.data b m.offset m.lengths m.labels =
      ok (.Characters l c p, m.lengths, m.labels)) :
    ∃ m', rbyte m b = ok m' ∧
      (fr = .Ok () → ∃ f, m'.out = some (.Ok f)) ∧
      (∀ e, fr = .Err e → m'.out = some (.Err e)) := by
  obtain ⟨v, hv, hvv⟩ := usize_succ_some m.offset hmax
  have heq : v = m.record.data.end := UScalar.eq_of_val_eq (by rw [hvv, hend])
  obtain ⟨res, m1, hrd, hok, herr⟩ := record_done_eq { m with offset := v, data := .Characters l c p }
    hs1 hs3 hc fr hf
  rcases fr with u | e
  · obtain ⟨hres, f, hf1⟩ := hok rfl
    subst hres
    refine ⟨m1, ?_, fun _ => ⟨f, hf1⟩, fun e h => by cases h⟩
    rw [heq] at hrd
    rw [hs] at hrd
    simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
      full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv, core.option.Option.ok_or,
      Library.result_branch_ok, hs, hb, dns_message.ReadMessage.settle, heq, hrd]
  · have hres := herr e rfl
    subst hres
    refine ⟨{ m1 with stage := .Done, out := some (.Err e) }, ?_, ?_, ?_⟩
    rotate_left
    · intro h; cases h
    · intro e' h; cases h; rfl
    rw [heq] at hrd
    rw [hs] at hrd
    simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
      full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv, core.option.Option.ok_or,
      Library.result_branch_ok, hs, hb, dns_message.ReadMessage.settle, heq, hrd,
      Library.result_branch_err, Library.result_residual_same]

/-! ## One move of the data stage -/

/-- Where one move of the data stage leaves the reader, for a
character-string rule: still in the RDATA, with the rule the octet-at-a-time
fold has after the octets taken; or with an outcome that the fold's rule
end decides. -/
def Moved (m m' : RM) (y : List U8) (c : Usize) (pair : Bool) (cnt : Usize) (st : St) : Prop :=
  (m'.out = none ∧ m'.stage = .Data ∧ m'.record = m.record ∧ m'.section = m.section ∧
    m'.counts = m.counts ∧ m'.offset.val = m.offset.val + cnt.val ∧ cnt.val < y.length ∧
    ∃ (left' : U8) (c' : Usize), m'.data = .Characters left' c' pair ∧ c'.val ≤ c.val + 1 ∧
      List.foldlM step (m'.data, m'.lengths, m'.labels, m'.offset) (y.drop cnt.val) = ok st) ∨
  ((∃ v, m'.out = some v) ∧
    (dns_message.DataRule.finish st.1 = ok (.Ok ()) → cnt.val = y.length) ∧
    (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔ ∃ f, m'.out = some (.Ok f)))

theorem fold_split (st0 st : St) (y : List U8) (k : Nat)
    (h : List.foldlM step st0 y = ok st) :
    ∃ st1, List.foldlM step st0 (y.take k) = ok st1 ∧ List.foldlM step st1 (y.drop k) = ok st := by
  rw [← List.take_append_drop k y, List.foldlM_append] at h
  obtain ⟨st1, h1, h2⟩ := DnsNameRun.bind_ok_inv h
  exact ⟨st1, h1, h2⟩

/-- **One move of the data stage over character-strings.** The reader in
its data stage, with the rule `Characters`, the RDATA `y` still to come
and `z` in view: `run_stage` takes at least one octet and at most `y`, and
leaves the reader as `Moved` says. -/
theorem stage_chars (m : RM) (y rest : List U8) (z : Slice U8) (left : U8) (c : Usize)
    (pair : Bool) (hz : z.val = y ++ rest) (hy : 0 < y.length) (hs : m.stage = .Data)
    (ho : m.out = none) (hd : m.data = .Characters left c pair)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hc : c.val + y.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (st : St) (hfold : List.foldlM step (m.data, m.lengths, m.labels, m.offset) y = ok st) :
    ∃ (cnt : Usize) (m' : RM), dns_message.ReadMessage.run_stage m z = ok (cnt, m') ∧
      0 < cnt.val ∧ cnt.val ≤ y.length ∧ Moved m m' y c pair cnt st := by
  -- The values `run_data` computes.
  let rlN := if left.val = 0 then 1 else left.val
  let cnt := min rlN y.length
  have hcnt0 : 0 < cnt := by simp only [cnt, rlN]; split <;> omega
  have hcnty : cnt ≤ y.length := by simp only [cnt]; omega
  have hleft255 : left.val ≤ 255 := by scalar_tac
  have hen : (core.num.Usize.saturating_sub m.record.data.end m.offset).val = y.length := by
    rw [usize_sat_sub_val, hE]; omega
  obtain ⟨rl, hrl, hrlv⟩ : ∃ rl : Usize, dns_message.DataRule.run_length (.Characters left c pair) =
      ok rl ∧ rl.val = rlN := by
    by_cases h0 : left.val = 0
    · have hcast : UScalar.cast .Usize left = 0#usize := UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq, h0]; rfl)
      exact ⟨1#usize, by simp [DnsChars.dataRule_run_length_eq, hcast], by simp [rlN, h0]⟩
    · have hcast : UScalar.cast .Usize left ≠ 0#usize := fun h => h0 (by
        have := congrArg UScalar.val h
        rw [UScalar.cast_val_eq] at this
        have h256 : left.val < 2 ^ UScalarTy.Usize.numBits := by
          have : (256 : Nat) ≤ 2 ^ UScalarTy.Usize.numBits := by
            cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
          omega
        rw [Nat.mod_eq_of_lt h256] at this
        simpa using this)
      refine ⟨UScalar.cast .Usize left, by simp [DnsChars.dataRule_run_length_eq, hcast], ?_⟩
      have h256 : left.val < 2 ^ UScalarTy.Usize.numBits := by
        have : (256 : Nat) ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
        omega
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt h256]
      simp [rlN, h0]
  generalize hen' : core.num.Usize.saturating_sub m.record.data.end m.offset = en at hen
  generalize hi2 : core.cmp.impls.OrdUsize.min (Slice.len z) rl = i2
  have hi2v : i2.val = min z.val.length rlN := by rw [← hi2, ← hrlv]; simp [Slice.len]
  generalize hcount : core.cmp.impls.OrdUsize.min i2 en = count
  have hcountv : count.val = cnt := by
    rw [← hcount]; simp only [core.cmp.impls.OrdUsize.min]
    have hzl : y.length ≤ z.val.length := by rw [hz]; simp
    split <;> rename_i h <;> simp only [UScalar.le_equiv, UScalar.lt_equiv] at h <;>
      simp only [cnt] <;> omega
  obtain ⟨part, hpart, hpartv⟩ := get_to z count (by
    rw [hcountv, hz]; simp; omega)
  have hpartv' : part.val = y.take cnt := by
    rw [hpartv, hcountv, hz, List.take_append_of_le_length hcnty]
  obtain ⟨sk, hsk, hskv⟩ := usize_sub_some count 1#usize (by rw [hcountv]; simp; omega)
  have hskv' : sk.val = cnt - 1 := by rw [hskv, hcountv]; rfl
  have hlastlt : sk.val < part.val.length := by rw [hpartv', hskv']; simp; omega
  have hlast := get_at part sk hlastlt
  have hlast' : part.val[sk.val]'hlastlt = y[cnt - 1]'(by omega) := by
    simp only [hpartv', hskv', List.getElem_take]
  generalize hb : y[cnt - 1]'(by omega) = b at hlast'
  have hi3v : (core.num.Usize.saturating_add m.offset sk).val = m.offset.val + (cnt - 1) := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hskv']
    exact Nat.min_eq_right (by omega)
  generalize hi3 : core.num.Usize.saturating_add m.offset sk = i3 at hi3v
  have hskc : (UScalar.cast .U8 sk).val = cnt - 1 := by
    rw [UScalar.cast_val_eq, hskv']
    have : cnt - 1 < 2 ^ UScalarTy.U8.numBits := by
      simp only [cnt, rlN]; split <;> (simp; try omega)
    exact Nat.mod_eq_of_lt this
  generalize hl1 : core.num.U8.saturating_sub left (UScalar.cast .U8 sk) = left1
  have hl1v : left1.val = left.val - (cnt - 1) := by rw [← hl1, DnsName.u8_sat_sub_val, hskc]
  have hskip : dns_message.DataRule.skip (.Characters left c pair) sk =
      ok (.Characters left1 c pair) := by
    simp [DnsChars.dataRule_skip_eq, hl1]
  -- `run_stage` is the octet `b` through `ReadMessage::byte`, after the skip.
  have hstage : ∀ m1, rbyte { m with offset := i3, data := .Characters left1 c pair } b = ok m1 →
      dns_message.ReadMessage.run_stage m z = ok (count, m1) := by
    intro m1 hm1
    have hc0 : count ≠ 0#usize := fun h => by
      have := congrArg UScalar.val h; rw [hcountv] at this; simp at this; omega
    have hc0' : ¬ count.val = 0 := by rw [hcountv]; omega
    simp only [rbyte] at hm1
    rw [hs] at hm1
    simp [hc0', dns_message.ReadMessage.run_stage, hs, dns_message.ReadMessage.run_data, lift, hen', hd,
      DnsChars.dataRule_at_name_eq, hrl, hi2, hcount, hpart, hsk, hlast, hlast', hi3, hskip, hm1,
      hc0]
  -- The state `ReadMessage::byte` gets.
  have hcount_eq : count.val = cnt := hcountv
  rw [hd] at hfold
  obtain ⟨st1, hst1, hrest⟩ := fold_split _ st y cnt hfold
  have hi3max : i3.val + 1 ≤ Usize.max := by rw [hi3v]; omega
  have hc1 : c.val + 1 ≤ Usize.max := by omega
  by_cases hl0 : left.val = 0
  · -- A length octet: one octet, `cnt = 1`.
    have hcnt1 : cnt = 1 := by simp only [cnt, rlN, hl0, ↓reduceIte]; omega
    have hl1z : left1.val = 0 := by rw [hl1v, hl0]; omega
    obtain ⟨c1, hc1v, hb1⟩ := DnsChars.byte_chars left1 c pair b i3 m.lengths m.labels hc1
    rw [ite_eq_right_iff.mpr (fun h => absurd hl1z h)] at hb1
    obtain ⟨c1', hc1v', hb1'⟩ := DnsChars.byte_chars left c pair b m.offset m.lengths m.labels hc1
    rw [ite_eq_right_iff.mpr (fun h => absurd hl0 h)] at hb1'
    have hcc : c1' = c1 := UScalar.eq_of_val_eq (by rw [hc1v, hc1v'])
    rw [hcc] at hb1'
    have hy1 : y.take cnt = [b] := by
      rw [hcnt1]
      obtain ⟨y0, ys, rfl⟩ : ∃ y0 ys, y = y0 :: ys := by
        cases y with
        | nil => simp at hy
        | cons y0 ys => exact ⟨y0, ys, rfl⟩
      simp only [hcnt1, Nat.sub_self, List.getElem_cons_zero] at hb
      simp [hb]
    rw [hy1] at hst1
    obtain ⟨o1, ho1, hstep⟩ := DnsChars.step_eq _ b m.offset m.lengths m.labels _ hb1' (by omega)
    rw [List.foldlM_cons, hstep, bind_tc_ok, List.foldlM_nil] at hst1
    simp only [pure, ok.injEq] at hst1
    subst hst1
    by_cases hf : pair = true ∧ 2 < c.val + 1
    · -- HINFO with a third string: the rule fails, and so does the reader.
      obtain ⟨hp, h2⟩ := hf
      subst hp
      simp only [h2, and_self, ↓reduceIte] at hb1 hrest
      obtain ⟨m1, hm1, hout1⟩ := rbyte_failed { m with offset := i3, data := .Characters left1 c true }
        b .Rdata hs ho hi3max hb1
      obtain ⟨o', hfail⟩ := DnsChars.fold_failed .Rdata m.lengths m.labels (y.drop cnt) o1
        (by simp; omega)
      rw [hfail, ok.injEq] at hrest
      subst hrest
      refine ⟨count, m1, hstage m1 hm1, by omega, by omega, Or.inr ⟨⟨_, hout1⟩, ?_, ?_⟩⟩
      · intro h; simp [DnsChars.dataRule_finish_eq] at h
      · constructor
        · intro h; simp [DnsChars.dataRule_finish_eq] at h
        · rintro ⟨f, hf⟩; rw [hout1] at hf; cases hf
    · simp only [hf, ↓reduceIte] at hb1 hrest
      by_cases hlast : cnt < y.length
      · obtain ⟨v, hvv, hm1⟩ := rbyte_chars_more { m with offset := i3, data := .Characters left1 c pair }
          b b c1 pair hs ho hi3max (by simp only; rw [hi3v, hE]; omega) hb1
        refine ⟨count, _, hstage _ hm1, by omega, by omega, Or.inl ⟨ho, hs, rfl, rfl, rfl, ?_, ?_,
          b, c1, rfl, by rw [hc1v], ?_⟩⟩
        · simp only; rw [hvv, hi3v, hcount_eq]; omega
        · rw [hcount_eq]; exact hlast
        · have hvo : v = o1 := UScalar.eq_of_val_eq (by rw [hvv, ho1, hi3v]; omega)
          rw [hcount_eq, hvo]; exact hrest
      · have hcy : cnt = y.length := by omega
        have hnil : y.drop cnt = [] := by rw [hcy]; simp
        rw [hnil, List.foldlM_nil] at hrest
        simp only [pure, ok.injEq] at hrest
        subst hrest
        obtain ⟨fr, hfr⟩ : ∃ fr, dns_message.DataRule.finish (.Characters b c1 pair) = ok fr :=
          ⟨_, DnsChars.finish_chars b c1 pair⟩
        obtain ⟨m1, hm1, hok, herr⟩ := rbyte_chars_end
          { m with offset := i3, data := .Characters left1 c pair } b b c1 pair hs ho hi3max
          (by simp only; rw [hi3v, hE]; omega) hs1 hs3 hcnt fr hfr hb1
        refine ⟨count, m1, hstage m1 hm1, by omega, by omega, Or.inr ⟨?_, ?_, ?_⟩⟩
        · rcases fr with u | e
          · exact (hok rfl).elim fun f h => ⟨_, h⟩
          · exact ⟨_, herr e rfl⟩
        · intro h
          rw [hcount_eq]; exact hcy
        · constructor
          · intro h
            simp only [hfr, ok.injEq] at h
            subst h
            exact hok rfl
          · rintro ⟨f, hf⟩
            rcases fr with u | e
            · cases u; exact hfr
            · rw [herr e rfl] at hf; cases hf
  · -- Inside a character-string: `cnt` octets, all of the string's that are in RDATA.
    have hcntl : cnt ≤ left.val := by simp only [cnt, rlN, hl0, ↓reduceIte]; omega
    have hl1nz : left1.val ≠ 0 := by rw [hl1v]; omega
    obtain ⟨c1, -, hb1⟩ := DnsChars.byte_chars left1 c pair b i3 m.lengths m.labels hc1
    rw [ite_eq_left hl1nz] at hb1
    generalize hl2 : core.num.U8.saturating_sub left1 1#u8 = l2 at hb1
    have hl2v : l2.val = left.val - cnt := by
      rw [← hl2, DnsName.u8_sat_sub_val, hl1v]; simp; omega
    obtain ⟨left', o', hlv', hpay, hov'⟩ := DnsChars.chars_payload c pair m.lengths m.labels hc1
      (y.take cnt) left m.offset (by simp; omega) (by simp; omega)
    rw [hpay, ok.injEq] at hst1
    subst hst1
    have hll : left' = l2 := UScalar.eq_of_val_eq (by rw [hlv', hl2v]; simp; omega)
    rw [hll] at hrest
    by_cases hlast : cnt < y.length
    · obtain ⟨v, hvv, hm1⟩ := rbyte_chars_more { m with offset := i3, data := .Characters left1 c pair }
        b l2 c pair hs ho hi3max (by simp only; rw [hi3v, hE]; omega) hb1
      refine ⟨count, _, hstage _ hm1, by omega, by omega, Or.inl ⟨ho, hs, rfl, rfl, rfl, ?_, ?_,
        l2, c, rfl, by omega, ?_⟩⟩
      · simp only; rw [hvv, hi3v, hcount_eq]; omega
      · rw [hcount_eq]; exact hlast
      · have hvo : v = o' := UScalar.eq_of_val_eq (by rw [hvv, hov', hi3v]; simp; omega)
        rw [hcount_eq, hvo]; exact hrest
    · have hcy : cnt = y.length := by omega
      have hnil : y.drop cnt = [] := by rw [hcy]; simp
      rw [hnil, List.foldlM_nil] at hrest
      simp only [pure, ok.injEq] at hrest
      subst hrest
      obtain ⟨fr, hfr⟩ : ∃ fr, dns_message.DataRule.finish (.Characters l2 c pair) = ok fr :=
        ⟨_, DnsChars.finish_chars l2 c pair⟩
      obtain ⟨m1, hm1, hok, herr⟩ := rbyte_chars_end
        { m with offset := i3, data := .Characters left1 c pair } b l2 c pair hs ho hi3max
        (by simp only; rw [hi3v, hE]; omega) hs1 hs3 hcnt fr hfr hb1
      refine ⟨count, m1, hstage m1 hm1, by omega, by omega, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rcases fr with u | e
        · exact (hok rfl).elim fun f h => ⟨_, h⟩
        · exact ⟨_, herr e rfl⟩
      · intro h
        rw [hcount_eq]; exact hcy
      · constructor
        · intro h
          simp only [hfr, ok.injEq] at h
          subst h
          exact hok rfl
        · rintro ⟨f, hf⟩
          rcases fr with u | e
          · cases u; exact hfr
          · rw [herr e rfl] at hf; cases hf

/-! ## The reader's loop over the RDATA -/

/-- **`ReadMessage::run`'s loop over character-string RDATA.** From the
data stage with the RDATA `y` still to come at `taken` octets into
`bytes`, the loop reaches an outcome; the record completes exactly when the
octet-at-a-time fold's rule ends well, and then all of `y` was taken. -/
theorem loop_chars (bytes : Slice U8) (rest : List U8) :
    ∀ (n : Nat) (m : RM) (taken : Usize) (y : List U8) (left : U8) (c : Usize) (pair : Bool)
      (st : St), y.length = n → 0 < y.length → bytes.val.drop taken.val = y ++ rest →
      m.stage = .Data → m.out = none → m.data = .Characters left c pair →
      m.record.data.end.val = m.offset.val + y.length →
      m.offset.val + y.length + 1 ≤ Usize.max → c.val + y.length + 1 ≤ Usize.max →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      List.foldlM step (m.data, m.lengths, m.labels, m.offset) y = ok st →
      ∃ (t : Usize) (m' : RM), runLoop m bytes taken true = ok (t, m') ∧
        (∃ v, m'.out = some v) ∧
        (dns_message.DataRule.finish st.1 = ok (.Ok ()) → t.val = taken.val + y.length) ∧
        (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔ ∃ f, m'.out = some (.Ok f)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m taken y left c pair st hn hy hdrop hs ho hd hE hmax hc hs1 hs3 hcnt hfold
  have htl : taken.val + y.length ≤ bytes.val.length := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append] at this
    omega
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨cnt, m', hstage, hcnt0, hcnty, hmoved⟩ := stage_chars m y rest (bytes.drop taken) left c
    pair (by rw [Slice.getElem!_val_drop, hdrop]) hy hs ho hd hE hmax hc hs1 hs3 hcnt st hfold
  have hsat : (core.num.Usize.saturating_add taken cnt).val = taken.val + cnt.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    exact Nat.min_eq_right (by omega)
  have hcnt0' : (cnt != 0#usize) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h; rw [h] at hcnt0; simp at hcnt0
  have hstep : runLoop m bytes taken true =
      runLoop m' bytes (core.num.Usize.saturating_add taken cnt) true := by
    conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    have hf := full_data m ho hs
    simp only [full] at hf
    simp [hf, get_from bytes taken (by omega), hstage, lift, hcnt0', runLoop]
  rcases hmoved with ⟨ho', hs', hrec, hsec, hcounts, hoff, hlt, left', c', hd', hc', hfold'⟩ |
    ⟨⟨v, hv⟩, hfin, hiff⟩
  · obtain ⟨t, m'', hloop, hout, hfin', hiff'⟩ := ih (y.length - cnt.val) (by omega) m'
      (core.num.Usize.saturating_add taken cnt) (y.drop cnt.val) left' c' pair st (by simp)
      (by simp; omega) (by rw [hsat, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)])
      hs' ho' hd' (by rw [hrec, hE, hoff]; simp; omega) (by rw [hoff]; simp; omega)
      (by simp; omega) (by rw [hsec]; exact hs1) (by rw [hsec]; exact hs3)
      (by rw [hsec, hcounts]; exact hcnt) hfold'
    refine ⟨t, m'', by rw [hstep, hloop], hout, fun h => ?_, hiff'⟩
    rw [hfin' h, hsat]; simp; omega
  · refine ⟨_, m', by rw [hstep, loop_out m' bytes _ v hv], ⟨v, hv⟩, fun h => ?_, hiff⟩
    rw [hsat, hfin h]

/-- The outcome for a character-string type, from the reader in its data
stage with the rule `DataRule::new` gives. -/
theorem read_chars (kind : U16) (hk : kind = 16#u16 ∨ kind = 13#u16) (x : List U8) (cls : U16)
    (len : Usize) (m : RM) (rest : List U8) (bytes : Slice U8)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hnew : dns_message.DataRule.new kind cls len m.offset = ok (.Ok m.data))
    (hE : m.record.data.end.val = m.offset.val + x.length) (hx : 0 < x.length)
    (hmax : m.offset.val + x.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (hb : bytes.val = x ++ rest) (st : St)
    (hfold : List.foldlM step (m.data, m.lengths, m.labels, m.offset) x = ok st) :
    ∃ (t : Usize) (m' : RM),
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m bytes = ok (t, m') ∧
      (∃ v, m'.out = some v) ∧
      (dns_message.DataRule.finish st.1 = ok (.Ok ()) → t.val = x.length) ∧
      (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔ ∃ f, m'.out = some (.Ok f)) := by
  rw [DnsChars.new_chars kind cls len m.offset hk, ok.injEq, core.result.Result.Ok.injEq] at hnew
  obtain ⟨t, m', hloop, hout, hfin, hiff⟩ := loop_chars bytes rest x.length m 0#usize x 0#u8 0#usize
    _ st rfl hx (by simp [hb]) hs ho hnew.symm hE hmax (by simp; omega) hs1 hs3 hcnt hfold
  refine ⟨t, m', hloop, hout, fun h => by rw [hfin h]; simp, hiff⟩

/-- **TXT RDATA through the reader: `ReadMessage::run` completes the record
exactly when the spec's `decodeRData` decodes it** (RFC 1035 3.3.14: one or
more character-strings). The reader is in its data stage at offset
`m.offset`, with the rule `DataRule::new(16, class, ..)` gives there, the
record's RDATA `x` ending at `m.record.data.end`, an item of a section with
items left; `bytes` holds the RDATA and whatever follows. Wherever `x` sits
in the message (`msg.drop s` starts with it), `ReadMessage::run` reaches an
outcome: the record (an `Ok` event) exactly when the spec decodes
`[s, s + x.length)` as type 16, having taken the RDATA and no more; a
failure otherwise. -/
theorem txt_read (x : List U8) (msg : Dns.Bytes) (s : Nat) (post : Dns.Bytes)
    (hm : msg.drop s = wire(x) ++ post) (cls : U16) (len : Usize) (opq : Bool) (tbl : Dns.Table)
    (m : dns_message.ReadMessage) (rest : List U8) (bytes : Slice U8)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hnew : dns_message.DataRule.new 16#u16 cls len m.offset = ok (.Ok m.data))
    (hE : m.record.data.end.val = m.offset.val + x.length) (hx : 0 < x.length)
    (hmax : m.offset.val + x.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (hb : bytes.val = x ++ rest) :
    ∃ (t : Usize) (m' : dns_message.ReadMessage),
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m bytes = ok (t, m') ∧
      (∃ v, m'.out = some v) ∧
      ((∃ v, Dns.decodeRData msg opq tbl (Dns.rdataFormat 16 cls.val) s (s + x.length) = .ok v) ↔
        ∃ f, m'.out = some (.Ok f)) ∧
      ((∃ v, Dns.decodeRData msg opq tbl (Dns.rdataFormat 16 cls.val) s (s + x.length) = .ok v) →
        t.val = x.length) := by
  obtain ⟨rule, hrule, st, hfold, hacc⟩ := DnsChars.txt_rfc x msg s post hm cls len m.offset m.lengths
    m.labels opq tbl (by omega) (by omega)
  rw [hnew, ok.injEq, core.result.Result.Ok.injEq] at hrule
  subst hrule
  obtain ⟨t, m', hrun, hout, hfin, hiff⟩ := read_chars 16#u16 (Or.inl rfl) x cls len m rest bytes
    hs ho hnew hE hx hmax hs1 hs3 hcnt hb st (by rw [← DnsChars.step_eq_fun] at hfold; exact hfold)
  exact ⟨t, m', hrun, hout, by rw [← hacc, hiff], fun h => hfin (hacc.mpr h)⟩

/-- **HINFO RDATA through the reader: `ReadMessage::run` completes the
record exactly when the spec's `decodeRData` decodes it** (RFC 1035 3.3.2:
CPU and OS, two character-strings filling RDATA). As `txt_read`, for type
13. -/
theorem hinfo_read (x : List U8) (msg : Dns.Bytes) (s : Nat) (post : Dns.Bytes)
    (hm : msg.drop s = wire(x) ++ post) (cls : U16) (len : Usize) (opq : Bool) (tbl : Dns.Table)
    (m : dns_message.ReadMessage) (rest : List U8) (bytes : Slice U8)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hnew : dns_message.DataRule.new 13#u16 cls len m.offset = ok (.Ok m.data))
    (hE : m.record.data.end.val = m.offset.val + x.length) (hx : 0 < x.length)
    (hmax : m.offset.val + x.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (hb : bytes.val = x ++ rest) :
    ∃ (t : Usize) (m' : dns_message.ReadMessage),
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m bytes = ok (t, m') ∧
      (∃ v, m'.out = some v) ∧
      ((∃ v, Dns.decodeRData msg opq tbl (Dns.rdataFormat 13 cls.val) s (s + x.length) = .ok v) ↔
        ∃ f, m'.out = some (.Ok f)) ∧
      ((∃ v, Dns.decodeRData msg opq tbl (Dns.rdataFormat 13 cls.val) s (s + x.length) = .ok v) →
        t.val = x.length) := by
  obtain ⟨rule, hrule, st, hfold, hacc⟩ := DnsChars.hinfo_rfc x msg s post hm cls len m.offset
    m.lengths m.labels opq tbl (by omega) (by omega)
  rw [hnew, ok.injEq, core.result.Result.Ok.injEq] at hrule
  subst hrule
  obtain ⟨t, m', hrun, hout, hfin, hiff⟩ := read_chars 13#u16 (Or.inr rfl) x cls len m rest bytes
    hs ho hnew hE hx hmax hs1 hs3 hcnt hb st (by rw [← DnsChars.step_eq_fun] at hfold; exact hfold)
  exact ⟨t, m', hrun, hout, by rw [← hacc, hiff], fun h => hfin (hacc.mpr h)⟩

private theorem bind_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : (do let a ← x; f a) = (do let a ← x; g a) := by
  congr 1; funext a; exact h a

theorem full_eq (m : RM) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m =
      ok (core.option.Option.is_some m.out || match m.stage with | .Done => true | _ => false) := by
  unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full
  cases m.out with
  | some _ => rfl
  | none => cases m.stage <;> rfl

theorem settle_eq (m : RM) (res : core.result.Result Unit dns_message.Error) :
    dns_message.ReadMessage.settle m res = match res with
      | .Ok _ => ok m
      | .Err err => ok { m with stage := .Done, out := some (.Err err) } := by
  cases res <;> rfl

theorem byte_eq (m : RM) (byte : U8) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte m byte = (do
      let b ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m
      if b then ok m
      else
        let (result, self1) ← dns_message.ReadMessage.advance_byte m byte
        dns_message.ReadMessage.settle self1 result) := rfl

theorem run_eq (m : RM) (bytes : Slice U8) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run m bytes =
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop m bytes 0#usize true := rfl

theorem run_loop_eq (m : RM) (bytes : Slice U8) (taken : Usize) (going : Bool) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop m bytes taken going =
      if going then (do
        let b ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m
        if b then ok (taken, m)
        else
          let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := taken }
          match o with
          | none => ok (taken, m)
          | some rest =>
            let (step, self1) ← dns_message.ReadMessage.run_stage m rest
            let taken1 := core.num.Usize.saturating_add taken step
            dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop self1 bytes taken1 (step != 0#usize))
      else ok (taken, m) := by
  rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
  cases going with
  | false => rfl
  | true =>
    simp only [↓reduceIte, lift, bind_ok]
    apply bind_congr; intro b; cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply bind_congr; intro o; cases o with
      | none => rfl
      | some rest =>
        apply bind_congr; intro p; rcases p with ⟨step, self1⟩
        simp only [lift, bind_ok]

theorem run_stage_eq (m : RM) (bytes : Slice U8) :
    dns_message.ReadMessage.run_stage m bytes =
      match m.stage with
      | .Done => ok (0#usize, m)
      | st => (do
        let (taken, self1) ← match st with
          | .Header => dns_message.ReadMessage.run_fixed m bytes
          | .Name => dns_message.ReadMessage.run_name m bytes
          | .Question => dns_message.ReadMessage.run_fixed m bytes
          | .Record => dns_message.ReadMessage.run_fixed m bytes
          | .Data => dns_message.ReadMessage.run_data m bytes
          | .Done => ok (0#usize, m)
        if taken != 0#usize then ok (taken, self1)
        else
          let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes 0#usize
          match o with
          | none => ok (0#usize, self1)
          | some byte =>
            let self2 ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte self1 byte
            ok (1#usize, self2)) := by
  rcases m with ⟨lengths, offset, stage, counts, sec, nm, scan, labels, fixed, hv, rec, data, opt, out⟩
  cases stage <;> rfl

theorem run_data_eq (m : RM) (bytes : Slice U8) :
    dns_message.ReadMessage.run_data m bytes = (do
      let endRem := core.num.Usize.saturating_sub m.record.data.end m.offset
      let b ← dns_message.DataRule.at_name m.data
      if b then
        let i1 := core.cmp.impls.OrdUsize.min (Slice.len bytes) endRem
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := i1 }
        match o with
        | none => ok (0#usize, m)
        | some part =>
          let (taken, dr, a, a1) ← dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels
          let i2 := core.num.Usize.saturating_add m.offset taken
          let (self1, result) ← match dr with
            | .Failed err => ok ({ m with lengths := a, offset := i2, labels := a1, data := dr }, core.result.Result.Err err)
            | other =>
              if i2 = m.record.data.end then
                let (r1, s2) ← dns_message.ReadMessage.record_done
                  { m with lengths := a, offset := i2, labels := a1, data := other }
                ok (s2, r1)
              else ok ({ m with lengths := a, offset := i2, labels := a1, data := other }, core.result.Result.Ok ())
          let self2 ← dns_message.ReadMessage.settle self1 result
          ok (taken, self2)
      else
        let i1 ← dns_message.DataRule.run_length m.data
        let count := core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len bytes) i1) endRem
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := count }
        match o with
        | none => ok (0#usize, m)
        | some part =>
          match Usize.checked_sub count 1#usize with
          | none => ok (0#usize, m)
          | some skipped =>
            let o2 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) part skipped
            match o2 with
            | none => ok (0#usize, m)
            | some last =>
              let i3 := core.num.Usize.saturating_add m.offset skipped
              let dr ← dns_message.DataRule.skip m.data skipped
              let self1 ← dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
                { m with offset := i3, data := dr } last
              ok (count, self1)) := by
  unfold dns_message.ReadMessage.run_data
  simp only [lift, bind_ok]
  apply bind_congr; intro b; cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_congr; intro i1
    apply bind_congr; intro o; cases o with
    | none => rfl
    | some part =>
      cases Usize.checked_sub (core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len bytes) i1) (core.num.Usize.saturating_sub m.record.data.end m.offset)) 1#usize with
      | none => rfl
      | some skipped =>
        apply bind_congr; intro o2; cases o2 with
        | none => rfl
        | some last => rfl
  | true =>
    simp only [↓reduceIte, lift, bind_ok]
    apply bind_congr; intro o; cases o with
    | none => rfl
    | some part =>
      apply bind_congr; intro p; rcases p with ⟨taken, dr, a, a1⟩
      simp [lift]
      cases dr with
      | Failed err => rfl
      | _ =>
        by_cases he : core.num.Usize.saturating_add m.offset taken = m.record.data.end <;> simp [he]

theorem advance_loop_eq (m : RM) :
    dns_message.ReadMessage.advance_loop m =
      if m.section < Slice.len (Array.to_slice m.counts) then (do
        let i1 ← Array.index_usize m.counts m.section
        if i1 = 0#u16 then
          dns_message.ReadMessage.advance_loop
            { m with «section» := core.num.Usize.saturating_add m.section 1#usize }
        else ok (m.lengths, m.offset, m.counts, m.section, m.name, m.labels, m.fixed, m.record, m.data, m.opt_seen, m.out))
      else ok (m.lengths, m.offset, m.counts, m.section, m.name, m.labels, m.fixed, m.record, m.data, m.opt_seen, m.out) := by
  rw [dns_message.ReadMessage.advance_loop]
  simp only [lift, bind_ok]

theorem advance_eq (m : RM) :
    dns_message.ReadMessage.advance m = (do
      let (a, i, a1, i1, n, a2, a3, r, dr, b, o) ← dns_message.ReadMessage.advance_loop m
      let s := if i1 ≥ 4#usize then dns_message.Stage.Done else dns_message.Stage.Name
      let ns ← dns_message.NameScan.new i .Allowed
      ok { lengths := a, offset := i, stage := s, counts := a1, «section» := i1, «name» := n,
           scan := ns, labels := a2, fixed := a3, «have» := 0#usize, record := r, data := dr,
           opt_seen := b, out := o }) := by
  unfold dns_message.ReadMessage.advance
  apply bind_congr; intro p; rcases p with ⟨a, i, a1, i1, n, a2, a3, r, dr, b, o⟩
  by_cases h : 4 ≤ i1.val <;> simp [h, lift]

theorem complete_eq (m : RM) (event : dns_message.Event) :
    dns_message.ReadMessage.complete m event = (do
      let (s, to_slice_mut_back) := Array.to_slice_mut m.counts
      let (o, get_mut_back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice U16) s m.section
      match o with
      | none => ok (core.result.Result.Err dns_message.Error.Length, { m with counts := to_slice_mut_back (get_mut_back none) })
      | some left =>
        let r ← core.option.Option.ok_or (U16.checked_sub left 1#u16) dns_message.Error.Length
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let self1 ← dns_message.ReadMessage.advance
            { m with counts := to_slice_mut_back (get_mut_back (some val)) }
          match self1.stage with
          | .Done => ok (core.result.Result.Ok (), { self1 with out := some (core.result.Result.Ok (.Last event)) })
          | _ => ok (core.result.Result.Ok (), { self1 with out := some (core.result.Result.Ok (.More event)) })
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame dns_message.Error) residual
          ok (r1, { m with counts := to_slice_mut_back (get_mut_back (some left)) })) := by
  unfold dns_message.ReadMessage.complete
  simp only [lift, bind_ok]
  apply bind_congr; intro p; rcases p with ⟨o, get_mut_back⟩
  cases o with
  | none => rfl
  | some left =>
    apply bind_congr; intro r; apply bind_congr; intro cf
    cases cf with
    | Break => rfl
    | Continue val =>
      apply bind_congr; intro self1
      rcases self1 with ⟨lengths, offset, stage, counts, sec, nm, scan, labels, fixed, hv, rec, data, opt, out⟩
      cases stage <;> simp

theorem record_done_body (m : RM) :
    dns_message.ReadMessage.record_done m = (do
      let r ← dns_message.DataRule.finish m.data
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        match m.section.val with
        | 1 => dns_message.ReadMessage.complete m (.Record .Answer m.record)
        | 2 => dns_message.ReadMessage.complete m (.Record .Authority m.record)
        | 3 => dns_message.ReadMessage.complete m (.Record .Additional m.record)
        | _ => ok (.Err .Length, m)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame dns_message.Error) residual
        ok (r1, m)) := rfl

theorem advance_byte_data (m : RM) (byte : U8) (val : Usize)
    (hs : m.stage = .Data) (ho : Usize.checked_add m.offset 1#usize = some val) :
    dns_message.ReadMessage.advance_byte m byte = (do
      let (dr, a, a1) ← dns_message.DataRule.byte m.data byte m.offset m.lengths m.labels
      match dr with
      | .Failed err => ok (.Err err, { m with lengths := a, offset := val, labels := a1, data := .Failed err })
      | other =>
        if val = m.record.data.end then
          let (r1, self1) ← dns_message.ReadMessage.record_done
            { m with lengths := a, offset := val, labels := a1, data := other }
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue _ => ok (.Ok (), self1)
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame dns_message.Error) residual
            ok (r2, self1)
        else ok (.Ok (), { m with lengths := a, offset := val, labels := a1, data := other })) := by
  unfold dns_message.ReadMessage.advance_byte
  simp only [lift, bind_ok, ho, core.option.Option.ok_or, Library.result_branch_ok, hs]
  apply bind_congr; intro p; rcases p with ⟨dr, a, a1⟩
  cases dr with
  | Failed err => simp
  | _ =>
    by_cases he : val = m.record.data.end
    · simp [he]
      apply bind_congr; intro p1; rcases p1 with ⟨r1, self1⟩
      apply bind_congr; intro cf1; cases cf1 <;> rfl
    · simp [he]

theorem advance_byte_fixed_short (m : RM) (byte : U8) (o1 h1 needU : Usize)
    (hs : m.stage = .Header ∨ m.stage = .Question ∨ m.stage = .Record)
    (ho1 : Usize.checked_add m.offset 1#usize = some o1)
    (hh1 : Usize.checked_add m.have 1#usize = some h1)
    (hbound : m.have.val < m.fixed.val.length)
    (fx1 : Std.Array U8 12#usize)
    (hfx : fx1 = m.fixed.from_slice (m.fixed.to_slice.set_opt m.have (some byte)))
    (hfs : dns_message.ReadMessage.fixed_size { m with offset := o1, fixed := fx1, «have» := h1 } = ok needU)
    (hne : h1 ≠ needU) :
    dns_message.ReadMessage.advance_byte m byte =
      ok (.Ok (), { m with offset := o1, fixed := fx1, «have» := h1 }) := by
  unfold dns_message.ReadMessage.advance_byte
  rcases hs with hs | hs | hs <;> (
    rw [hs] at hfs
    simp [lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, hs,
      Array.to_slice_mut, core.slice.Slice.get_mut, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hbound, hh1, ← hfx, hfs, hne])

end DnsData
