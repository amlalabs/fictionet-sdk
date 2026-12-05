import FictionetProtoDns
import Library
import Dns.Witnesses.Fixtures
import Dns.Facts.Wire
import DnsFraming
import DnsName
import DnsNameRun
import DnsTail
import DnsChars
import DnsData

/-! # Complete RDATA and OPT decoding through `ReadMessage::run`

This module proves that from `Stage::Data` (or at `length = 0` via
`DataRule::new` and `record_done`), `ReadMessage` accepts a record's RDATA
exactly when the RFC spec accepts it:
- for TYPE 41 (OPT): `Dns.decodeOptions` (RFC 6891 6.1.2)
- for every other TYPE/CLASS: `Dns.decodeRData` with `opq = true`
  (RFC 1035 3.3–3.4, RFC 3596 2.2, RFC 3597 3–4, and all extension layouts in
  `Dns.extensionLayout` / `Dns.decodeExtension`),
updating the compression history `lengths` to match the spec's updated `Table`
and preserving the full post-completion reader state. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

abbrev RM := dns_message.ReadMessage
open DnsData (full rbyte runLoop)

def compBool : dns_message.Compressed → Bool
  | .Allowed => true
  | .Refused => false

theorem wire_drop_take_append (msg : List U8) (s e : Nat) (hle : s ≤ e) :
    wire(msg).drop s = wire((msg.drop s).take (e - s)) ++ wire(msg.drop e) := by
  rw [← List.map_append, ← List.map_drop]; congr 1
  have h1 := List.take_append_drop (e - s) (msg.drop s)
  rw [List.drop_drop, show s + (e - s) = e by omega] at h1
  exact h1.symm

theorem at_take_drop (msg : List U8) (s e : Nat) (hle : s ≤ e) :
    Dns.Wire.At wire(msg) s wire((msg.drop s).take (e - s)) :=
  ⟨wire(msg.drop e), wire_drop_take_append msg s e hle⟩

def mkU8 (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩
theorem mkU8_val (n : Nat) (h : n < 256) : (mkU8 n).val = n := by
  show (BitVec.ofNat 8 n).toNat = n; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

def mkU16 (n : Nat) : U16 := ⟨BitVec.ofNat 16 n⟩
theorem mkU16_val (n : Nat) (h : n < 65536) : (mkU16 n).val = n := by
  show (BitVec.ofNat 16 n).toNat = n; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

def mkUsize (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩
theorem mkUsize_val (n : Nat) (h : n ≤ Usize.max) : (mkUsize n).val = n := by
  show (BitVec.ofNat UScalarTy.Usize.numBits n).toNat = n
  rw [BitVec.toNat_ofNat]
  have h2 : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [Usize.max, UScalar.max, UScalarTy.numBits, Usize.numBits, *]
  exact Nat.mod_eq_of_lt (by omega)

theorem u8_add_ok (a b c : U8) (h : a.val + b.val = c.val) : a + b = ok c := by
  have hb : c.val ≤ U8.max := by scalar_tac
  obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U8.add_spec (x := a) (y := b) (by omega))
  rw [hv]; congr 1; exact UScalar.eq_of_val_eq (by omega)

theorem u8_shift8 (b : U8) :
    ∃ z : U16, (core.convert.num.FromU16U8.from b) <<< 8#i32 = ok z ∧ z.val = b.val * 256 := by
  obtain ⟨z, hz, hzv⟩ := DnsTail.shift8 (core.convert.num.FromU16U8.from b)
    (by rw [core.convert.num.FromU16U8.from_val_eq]; have := b.hBounds; simp at this; omega)
  exact ⟨z, hz, by rw [hzv, core.convert.num.FromU16U8.from_val_eq]⟩

/-- `L` represents the spec's compression table `tbl` on the 14-bit pointer window. -/
def TableRep (L : Std.Array U8 16384#usize) (tbl : Dns.Table) : Prop :=
  ∀ k < 16384, (L.val[k]!).val =
    match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0

/-- All entries in `tbl` sit after the 12-byte header and before `pos`. -/
def Prior (tbl : Dns.Table) (pos : Nat) : Prop :=
  ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos

/-- The section index `ReadMessage::advance` lands on. -/
def nextSection (counts : Std.Array U16 4#usize) (sec : Nat) : Nat :=
  if _h : sec < 4 then
    if counts.val[sec]! = 0#u16 then nextSection counts (sec + 1) else sec
  else sec
termination_by 4 - sec

theorem nextSection_le (counts : Std.Array U16 4#usize) :
    ∀ sec, sec ≤ 4 → nextSection counts sec ≤ 4 := by
  intro sec hs
  induction h : 4 - sec using Nat.strong_induction_on generalizing sec with
  | _ n ih =>
    rw [nextSection]
    by_cases hlt : sec < 4
    · simp only [hlt, ↓reduceDIte]
      split
      · exact ih (4 - (sec + 1)) (by omega) (sec + 1) (by omega) rfl
      · omega
    · simp only [hlt, ↓reduceDIte]; omega

theorem nextSection_ge (counts : Std.Array U16 4#usize) :
    ∀ sec, sec ≤ nextSection counts sec := by
  intro sec
  induction h : 4 - sec using Nat.strong_induction_on generalizing sec with
  | _ n ih =>
    rw [nextSection]
    by_cases hlt : sec < 4
    · simp only [hlt, ↓reduceDIte]
      split
      · have := ih (4 - (sec + 1)) (by omega) (sec + 1) rfl; omega
      · omega
    · simp only [hlt, ↓reduceDIte]; omega

theorem nextSection_nz (counts : Std.Array U16 4#usize) :
    ∀ sec, nextSection counts sec < 4 → counts.val[nextSection counts sec]! ≠ 0#u16 := by
  intro sec
  induction h : 4 - sec using Nat.strong_induction_on generalizing sec with
  | _ n ih =>
    intro hlt
    rw [nextSection] at hlt ⊢
    by_cases h4 : sec < 4
    · simp only [h4, ↓reduceDIte] at hlt ⊢
      split at hlt
      · rename_i hz
        simp only [hz, ↓reduceIte]
        exact ih (4 - (sec + 1)) (by omega) (sec + 1) rfl hlt
      · rename_i hnz
        simp only [hnz, ↓reduceIte]
        exact hnz
    · simp only [h4, ↓reduceDIte] at hlt

theorem nextSection_zero_between (counts : Std.Array U16 4#usize) :
    ∀ sec k, sec ≤ k → k < nextSection counts sec → counts.val[k]! = 0#u16 := by
  intro sec
  induction h : 4 - sec using Nat.strong_induction_on generalizing sec with
  | _ n ih =>
    intro k hsk hkn
    rw [nextSection] at hkn
    by_cases h4 : sec < 4
    · simp only [h4, ↓reduceDIte] at hkn
      split at hkn
      · rename_i hz
        by_cases hke : k = sec
        · subst hke; exact hz
        · exact ih (4 - (sec + 1)) (by omega) (sec + 1) rfl k (by omega) hkn
      · omega
    · simp only [h4, ↓reduceDIte] at hkn; omega

theorem nextSection_eq_of_nz (counts : Std.Array U16 4#usize) (sec : Nat) (h4 : sec < 4)
    (hnz : counts.val[sec]! ≠ 0#u16) : nextSection counts sec = sec := by
  rw [nextSection]; simp only [h4, ↓reduceDIte, hnz, ↓reduceIte]

theorem nextSection_eq_of_z (counts : Std.Array U16 4#usize) (sec : Nat) (h4 : sec < 4)
    (hz : counts.val[sec]! = 0#u16) : nextSection counts sec = nextSection counts (sec + 1) := by
  rw [nextSection]; simp only [h4, ↓reduceDIte, hz, ↓reduceIte]

/-- Exact specification of `ReadMessage::advance_loop`. -/
theorem advance_loop_spec : ∀ (n : Nat) (m : RM), 4 - m.section.val = n →
    ∃ s' : Usize, s'.val = nextSection m.counts m.section.val ∧
      dns_message.ReadMessage.advance_loop m =
        ok (m.lengths, m.offset, m.counts, s', m.name, m.labels, m.fixed, m.record, m.data,
          m.opt_seen, m.out) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn
    rw [dns_message.ReadMessage.advance_loop]
    by_cases hlt : m.section.val < 4
    · obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (Array.index_usize_spec m.counts m.section (by simp; omega))
      have hget : m.counts.val[m.section.val]! = c := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; exact hcv.symm
      by_cases h0 : c = 0#u16
      · have hsat : (core.num.Usize.saturating_add m.section 1#usize).val = m.section.val + 1 := by
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
          have : m.section.val + 1 ≤ Usize.max := by scalar_tac
          simp; omega
        obtain ⟨s', hs', hloop⟩ := ih (4 - (m.section.val + 1)) (by omega)
          { m with «section» := core.num.Usize.saturating_add m.section 1#usize } (by rw [← hsat])
        refine ⟨s', ?_, ?_⟩
        · rw [hs', hsat, nextSection_eq_of_z m.counts m.section.val hlt (by rw [hget, h0])]
        · simp [lift, Array.to_slice, Slice.len, hlt, hc, h0, hloop]
      · refine ⟨m.section, (nextSection_eq_of_nz m.counts m.section.val hlt (by rw [hget]; exact h0)).symm, ?_⟩
        simp [lift, Array.to_slice, Slice.len, hlt, hc, h0]
    · refine ⟨m.section, by rw [nextSection]; simp [hlt], ?_⟩
      simp [lift, Array.to_slice, Slice.len, hlt]

/-- Exact specification of `ReadMessage::advance`. -/
theorem advance_spec (m : RM) :
    ∃ s' : Usize, s'.val = nextSection m.counts m.section.val ∧
      dns_message.ReadMessage.advance m = ok {
        m with
        stage := if 4 ≤ s'.val then .Done else .Name
        «section» := s'
        scan := ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
        «have» := 0#usize
      } := by
  obtain ⟨s', hs', hloop⟩ := advance_loop_spec _ m rfl
  refine ⟨s', hs', ?_⟩
  by_cases h4 : 4 ≤ s'.val <;> simp [dns_message.ReadMessage.advance, hloop, h4, dns_message.NameScan.new]

/-- Exact post-`complete` state when completing an item in `m.section`. -/
def Completed (m m' : RM) (ev : dns_message.Event) : Prop :=
  ∃ (z : U16) (s' : Usize),
    z.val = (m.counts.val[m.section.val]!).val - 1 ∧
    m'.counts.val = m.counts.val.set m.section.val z ∧
    s'.val = nextSection m'.counts m.section.val ∧
    m'.section = s' ∧
    m'.stage = (if 4 ≤ s'.val then .Done else .Name) ∧
    m'.lengths = m.lengths ∧
    m'.offset = m.offset ∧
    m'.scan = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ ∧
    m'.have = 0#usize ∧
    m'.opt_seen = m.opt_seen ∧
    m'.out = some (.Ok (if 4 ≤ s'.val then .Last ev else .More ev))

theorem Completed.out_eq {m m' : RM} {ev : dns_message.Event} (h : Completed m m' ev) :
    ∃ f, m'.out = some (.Ok f) := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hout⟩ := h
  exact ⟨_, hout⟩

theorem Completed.of_stage_data {m m' : RM} {ev : dns_message.Event}
    {st : dns_message.Stage} {dr : dns_message.DataRule}
    (h : Completed { m with stage := st, data := dr } m' ev) :
    Completed m m' ev := h

theorem complete_spec (m : RM) (ev : dns_message.Event) (hs : m.section.val < 4)
    (hc : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ m', dns_message.ReadMessage.complete m ev = ok (.Ok (), m') ∧ Completed m m' ev := by
  have hlt : m.section.val < m.counts.val.length := by simp; omega
  have hget : m.counts.val[m.section.val]! = m.counts.val[m.section.val]'hlt := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  have hpos : 1 ≤ (m.counts.val[m.section.val]'hlt).val := by
    rw [← hget]
    rcases Nat.eq_zero_or_pos (m.counts.val[m.section.val]!).val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hc
    · exact h
  obtain ⟨z, hz, hzv⟩ := DnsData.u16_sub_some (m.counts.val[m.section.val]'hlt) 1#u16 (by simpa using hpos)
  let c' : Std.Array U16 4#usize :=
    m.counts.from_slice (m.counts.to_slice.set_opt m.section (some z))
  have hc'val : c'.val = m.counts.val.set m.section.val z := by
    show (m.counts.from_slice _).val = _
    rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq])]
    simp [Slice.set_opt_val_eq, DnsName.set_opt_some]
  obtain ⟨s', hs', hadv⟩ := advance_spec { m with counts := c' }
  refine ⟨{
    { m with counts := c' } with
    stage := if 4 ≤ s'.val then .Done else .Name
    «section» := s'
    scan := ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
    «have» := 0#usize
    out := some (.Ok (if 4 ≤ s'.val then .Last ev else .More ev))
  }, ?_, z, s', by rw [hzv, hget]; rfl, hc'val, hs', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : dns_message.ReadMessage.complete m ev = (do
      let self1 ← dns_message.ReadMessage.advance { m with counts := c' }
      let (s2, b) ←
        match self1.stage with
        | .Header => ok (dns_message.Stage.Header, false)
        | .Name => ok (dns_message.Stage.Name, false)
        | .Question => ok (dns_message.Stage.Question, false)
        | .Record => ok (dns_message.Stage.Record, false)
        | .Data => ok (dns_message.Stage.Data, false)
        | .Done => ok (dns_message.Stage.Done, true)
      if b then ok (.Ok (), { self1 with stage := s2, out := some (.Ok (.Last ev)) })
      else ok (.Ok (), { self1 with stage := s2, out := some (.Ok (.More ev)) })) := by
    unfold dns_message.ReadMessage.complete
    simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hlt, hz, core.option.Option.ok_or, Library.result_branch_ok, c']
    rfl
  rw [h1, hadv, bind_ok]
  by_cases h4 : 4 ≤ s'.val <;> simp [h4]

/-- The `Section` corresponding to `m.section ∈ {1, 2, 3}`. -/
def secOf (s : Nat) : dns_message.Section :=
  if s = 1 then .Answer else if s = 2 then .Authority else .Additional

theorem record_done_spec (m : RM) (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hc : m.counts.val[m.section.val]! ≠ 0#u16)
    (fr : core.result.Result Unit dns_message.Error)
    (hf : dns_message.DataRule.finish m.data = ok fr) :
    ∃ res m', dns_message.ReadMessage.record_done m = ok (res, m') ∧
      (fr = .Ok () → res = .Ok () ∧ Completed m m' (.Record (secOf m.section.val) m.record)) ∧
      (∀ e, fr = .Err e → res = .Err e ∧ m' = m) := by
  rcases fr with u | e
  · have hsec : m.section.val = 1 ∨ m.section.val = 2 ∨ m.section.val = 3 := by omega
    obtain ⟨m', hm', hcomp⟩ := complete_spec m (.Record (secOf m.section.val) m.record) (by omega) hc
    refine ⟨.Ok (), m', ?_, fun _ => ⟨rfl, hcomp⟩, (fun e h => by cases h)⟩
    rcases hsec with h | h | h <;>
      simp [dns_message.ReadMessage.record_done, hf, Library.result_branch_ok, h, secOf] at hm' ⊢ <;>
      exact hm'
  · refine ⟨.Err e, m, ?_, (fun h => by cases h), (fun e' h => by cases h; exact ⟨rfl, rfl⟩)⟩
    simp [dns_message.ReadMessage.record_done, hf, Library.result_branch_err,
      Library.result_residual_same]

/-! ## Generic `ReadMessage::run` helpers in `Stage::Data` -/

/-- Outcome of `ReadMessage::run` finishing a record's RDATA. -/
def DataOutcome (m m' : RM) (y : List U8) (t : Usize) (taken : Usize)
    (okSpec : Prop) (L' : Std.Array U8 16384#usize) : Prop :=
  (okSpec → t.val = taken.val + y.length ∧
    Completed { m with offset := m.record.data.end, lengths := L' } m'
      (.Record (secOf m.section.val) m.record)) ∧
  (¬ okSpec → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
    m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)

/-- One `ReadMessage::byte` step on a non-name RDATA rule. -/
theorem rbyte_plain (m : RM) (b : U8) (r' : dns_message.DataRule)
    (hs : m.stage = .Data) (ho : m.out = none) (hmax : m.offset.val + 1 ≤ Usize.max)
    (hb : dns_message.DataRule.byte m.data b m.offset m.lengths m.labels =
      ok (r', m.lengths, m.labels)) :
    (∀ e, r' = .Failed e →
      rbyte m b = ok { m with
        offset := Classical.choose (DnsData.usize_succ_some m.offset hmax)
        data := .Failed e, stage := .Done, out := some (.Err e) }) ∧
    ((∀ e, r' ≠ .Failed e) → m.offset.val + 1 ≠ m.record.data.end.val →
      ∃ v : Usize, v.val = m.offset.val + 1 ∧
        rbyte m b = ok { m with offset := v, data := r' }) ∧
    ((∀ e, r' ≠ .Failed e) → m.offset.val + 1 = m.record.data.end.val →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∀ fr, dns_message.DataRule.finish r' = ok fr →
      ∃ m', rbyte m b = ok m' ∧
        (fr = .Ok () → Completed { m with offset := m.record.data.end } m'
          (.Record (secOf m.section.val) m.record)) ∧
        (∀ e, fr = .Err e → m'.out = some (.Err e) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)) := by
  obtain ⟨v, hv, hvv⟩ := DnsData.usize_succ_some m.offset hmax
  have hcho : Classical.choose (DnsData.usize_succ_some m.offset hmax) = v :=
    Option.some.inj ((Classical.choose_spec (DnsData.usize_succ_some m.offset hmax)).1.symm.trans hv)
  refine ⟨?_, ?_, ?_⟩
  · intro e he; subst he; rw [hcho]
    simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
      DnsData.full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv,
      core.option.Option.ok_or, Library.result_branch_ok, hs, hb, dns_message.ReadMessage.settle]
  · intro hnf hend
    have hne : v ≠ m.record.data.end := fun h => hend (by rw [← hvv, h])
    refine ⟨v, hvv, ?_⟩
    cases r' with
    | Failed e => exact absurd rfl (hnf e)
    | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Names _ _ _ _ | Options _ _ _ =>
      simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
        DnsData.full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv,
        core.option.Option.ok_or, Library.result_branch_ok, hs, hb, dns_message.ReadMessage.settle, hne]
  · intro hnf hend hs1 hs3 hcnt fr hfr
    have heq : v = m.record.data.end := UScalar.eq_of_val_eq (by rw [hvv, hend])
    obtain ⟨res, m1, hrd, hok, herr⟩ := record_done_spec { m with offset := v, data := r' }
      hs1 hs3 hcnt fr hfr
    have hdone : ∀ m2, rbyte m b = dns_message.ReadMessage.settle m1 res →
        m2 = (match res with | .Ok _ => m1 | .Err e => { m1 with stage := .Done, out := some (.Err e) }) →
        rbyte m b = ok m2 := by
      intro m2 h1 h2; rw [h1, h2]; cases res <;> rfl
    have hrb : rbyte m b = dns_message.ReadMessage.settle m1 res := by
      rw [heq, hs] at hrd
      cases r' with
      | Failed e => exact absurd rfl (hnf e)
      | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Names _ _ _ _ | Options _ _ _ =>
        cases fr with
        | Ok u =>
          obtain ⟨hres, -⟩ := hok rfl; subst hres
          simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
            DnsData.full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv,
            core.option.Option.ok_or, Library.result_branch_ok, hs, hb, heq, hrd]
        | Err e =>
          obtain ⟨hres, -⟩ := herr e rfl; subst hres
          simp [rbyte, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
            DnsData.full_data m ho hs, dns_message.ReadMessage.advance_byte, lift, hv,
            core.option.Option.ok_or, Library.result_branch_ok, hs, hb, heq, hrd,
            Library.result_branch_err, Library.result_residual_same]
    rcases fr with u | e
    · obtain ⟨hres, hcomp⟩ := hok rfl; subst hres
      rw [heq] at hcomp
      exact ⟨m1, hdone _ hrb rfl, fun _ => hcomp, (fun e h => by cases h)⟩
    · obtain ⟨hres, hm1⟩ := herr e rfl; subst hres; subst hm1
      refine ⟨{ { m with offset := v, data := r' } with stage := .Done, out := some (.Err e) },
        hdone _ hrb rfl, (fun h => by cases h), (fun e' h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩

/-- One `run_loop` iteration in `Stage::Data` with `at_name = false`. -/
theorem run_loop_plain_step (m : RM) (bytes : Slice U8) (taken : Usize) (y rest : List U8)
    (rl : Usize) (r_skip : dns_message.DataRule) (m1 : RM)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hdrop : bytes.val.drop taken.val = y ++ rest) (hy : 0 < y.length)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hat : dns_message.DataRule.at_name m.data = ok false)
    (hrl : dns_message.DataRule.run_length m.data = ok rl) (hrl0 : 0 < rl.val)
    (hskip : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
      dns_message.DataRule.skip m.data sk = ok r_skip)
    (hbyte : ∀ (i3 : Usize), i3.val = m.offset.val + (min rl.val y.length - 1) →
      rbyte { m with offset := i3, data := r_skip } (y[min rl.val y.length - 1]'(by omega)) = ok m1) :
    ∃ t1 : Usize, t1.val = taken.val + min rl.val y.length ∧
      runLoop m bytes taken true = runLoop m1 bytes t1 true := by
  have htl : taken.val + y.length ≤ bytes.val.length := by
    have := congrArg List.length hdrop; simp only [List.length_drop, List.length_append] at this; omega
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  let z := bytes.drop taken
  have hz : z.val = y ++ rest := by simp [z, Slice.getElem!_val_drop, hdrop]
  let cnt := min rl.val y.length
  have hcnt0 : 0 < cnt := by simp only [cnt]; omega
  have hcnty : cnt ≤ y.length := by simp only [cnt]; omega
  have hen : (core.num.Usize.saturating_sub m.record.data.end m.offset).val = y.length := by
    rw [DnsData.usize_sat_sub_val, hE]; omega
  generalize hen' : core.num.Usize.saturating_sub m.record.data.end m.offset = en at hen
  generalize hi2 : core.cmp.impls.OrdUsize.min (Slice.len z) rl = i2
  have hi2v : i2.val = min z.val.length rl.val := by rw [← hi2]; simp [Slice.len]
  generalize hcount : core.cmp.impls.OrdUsize.min i2 en = count
  have hcountv : count.val = cnt := by
    rw [← hcount]; simp only [core.cmp.impls.OrdUsize.min]
    have hzl : y.length ≤ z.val.length := by rw [hz]; simp
    split <;> rename_i h <;> simp only [UScalar.le_equiv, UScalar.lt_equiv] at h <;>
      simp only [cnt] <;> omega
  obtain ⟨part, hpart, hpartv⟩ := DnsData.get_to z count (by rw [hcountv, hz]; simp; omega)
  have hpartv' : part.val = y.take cnt := by
    rw [hpartv, hcountv, hz, List.take_append_of_le_length hcnty]
  obtain ⟨sk, hsk, hskv⟩ := DnsData.usize_sub_some count 1#usize (by rw [hcountv]; simp; omega)
  have hskv' : sk.val = cnt - 1 := by rw [hskv, hcountv]; rfl
  have hlastlt : sk.val < part.val.length := by rw [hpartv', hskv']; simp; omega
  have hlast := DnsData.get_at part sk hlastlt
  have hlast' : part.val[sk.val]'hlastlt = y[cnt - 1]'(by omega) := by
    simp only [hpartv', hskv', List.getElem_take]
  have hi3v : (core.num.Usize.saturating_add m.offset sk).val = m.offset.val + (cnt - 1) := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hskv']
    exact Nat.min_eq_right (by omega)
  generalize hi3 : core.num.Usize.saturating_add m.offset sk = i3 at hi3v
  have hc0 : count ≠ 0#usize := fun h => by
    have := congrArg UScalar.val h; rw [hcountv] at this; simp at this; omega
  have hc0v : count.val ≠ 0 := by rw [hcountv]; omega
  have hstage : dns_message.ReadMessage.run_stage m z = ok (count, m1) := by
    have hrb := hbyte i3 hi3v
    simp only [rbyte] at hrb
    rw [hs] at hrb
    have hsk' := hskip sk hskv'
    simp [dns_message.ReadMessage.run_stage, hs, dns_message.ReadMessage.run_data, lift, hen',
      hat, hrl, hi2, hcount, hpart, hsk, hlast, hlast', hi3, hsk', hrb, hc0, hc0v, cnt]
  have hsat : (core.num.Usize.saturating_add taken count).val = taken.val + cnt := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, hcountv]
    exact Nat.min_eq_right (by omega)
  have hc0b : (count != 0#usize) = true := by simp [hc0]
  refine ⟨core.num.Usize.saturating_add taken count, hsat, ?_⟩
  conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
  have hf := DnsData.full_data m ho hs
  simp only [DnsData.full] at hf
  simp [hf, DnsData.get_from bytes taken (by omega), hstage, lift, hc0b, runLoop, z]

/-! ## `DataRule::Opaque` -/

theorem loop_opaque (m : RM) (bytes : Slice U8) (taken : Usize) (y rest : List U8)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Opaque)
    (hdrop : bytes.val.drop taken.val = y ++ rest) (hy : 0 < y.length)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      DataOutcome m m' y t taken True m.lengths := by
  have hmin : min core.num.Usize.MAX.val y.length = y.length := by
    have : y.length ≤ core.num.Usize.MAX.val := by
      simp [core.num.Usize.MAX]; omega
    omega
  have hrp := fun (i3 : Usize) (hi3 : i3.val = m.offset.val + (y.length - 1)) =>
    rbyte_plain { m with offset := i3, data := .Opaque } (y[y.length - 1]'(by omega)) .Opaque
      hs ho (by simp only; omega)
      (by simp [dns_message.DataRule.byte, dns_message.DataRule.advance_byte, dns_message.DataRule.plain_byte])
  let i30 : Usize := mkUsize (m.offset.val + (y.length - 1))
  have hi30 : i30.val = m.offset.val + (y.length - 1) := mkUsize_val _ (by omega)
  obtain ⟨m1, hm1, hok, -⟩ := (hrp i30 hi30).2.2 (by intro e h; cases h)
    (by simp only; omega) hs1 hs3 hcnt (.Ok ()) rfl
  have hcomp := hok rfl
  obtain ⟨_, hout⟩ := hcomp.out_eq
  obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest core.num.Usize.MAX .Opaque m1
    hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; rfl) (by simp [core.num.Usize.MAX]; scalar_tac)
    (fun sk _ => by rw [hd]; rfl)
    (fun i3 hi3 => by
      have hieq : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hmin])
      rw [hieq]; simpa only [hmin] using hm1)
  refine ⟨t1, m1, ?_, fun _ => ⟨by rw [ht1, hmin], hcomp⟩, fun h => absurd trivial h⟩
  rw [hstep]
  exact DnsData.loop_out m1 bytes t1 _ hout

/-! ## `DataRule::Options` (OPT 41, RFC 6891 6.1.2) -/

theorem u16_cast_val (x : Usize) (h : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp; omega

theorem u8_cast_val (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp; omega

theorem u8_to_usize_val (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have h : x.val < 256 := by scalar_tac
  have h2 : (256 : Nat) ≤ 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  exact Nat.mod_eq_of_lt (by omega)

theorem u16_to_usize_val (x : U16) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have h : x.val < 65536 := by scalar_tac
  have h2 : (65536 : Nat) ≤ 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  exact Nat.mod_eq_of_lt (by omega)

theorem data_byte_of_plain (r r' : dns_message.DataRule) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hnf : ∀ e, r ≠ .Failed e) (hna : dns_message.DataRule.at_name r = ok false)
    (res : core.result.Result Unit dns_message.Error)
    (hp : dns_message.DataRule.plain_byte r b off = ok (res, r')) :
    dns_message.DataRule.byte r b off L B =
      ok (match res with | .Ok _ => r' | .Err e => .Failed e, L, B) := by
  have hadv : dns_message.DataRule.advance_byte r b off L B = ok (res, r', L, B) := by
    cases r with
    | Failed e => exact absurd rfl (hnf e)
    | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Options _ _ _ =>
      simp [dns_message.DataRule.advance_byte, hp]
    | Names sk lf tl sc =>
      simp only [dns_message.DataRule.advance_byte]
      simp only [dns_message.DataRule.at_name] at hna
      split
      · split at hna
        · by_cases hlf : lf = 0#u8
          · subst hlf; simp [hp]
          · simp [hlf] at hna
        · rename_i hne; exact absurd rfl hne
      · simp [hp]
  cases r with
  | Failed e => exact absurd rfl (hnf e)
  | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Names _ _ _ _ | Options _ _ _ =>
    cases res <;> simp [dns_message.DataRule.byte, hadv]

theorem loop_options_one_byte (m : RM) (bytes : Slice U8) (taken : Usize) (b : U8) (ys rest : List U8)
    (r' : dns_message.DataRule)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hdrop : bytes.val.drop taken.val = (b :: ys) ++ rest)
    (hE : m.record.data.end.val = m.offset.val + (b :: ys).length)
    (hmax : m.offset.val + (b :: ys).length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (hat : dns_message.DataRule.at_name m.data = ok false)
    (hrl : dns_message.DataRule.run_length m.data = ok 1#usize)
    (hsk : dns_message.DataRule.skip m.data 0#usize = ok m.data)
    (hbyte : dns_message.DataRule.byte m.data b m.offset m.lengths m.labels =
      ok (r', m.lengths, m.labels))
    (hnf : ∀ e, r' ≠ .Failed e) :
    (ys = [] → ∀ fr, dns_message.DataRule.finish r' = ok fr →
      ∃ t1 m', t1.val = taken.val + 1 ∧ runLoop m bytes taken true = ok (t1, m') ∧
        (fr = .Ok () → Completed { m with offset := m.record.data.end } m'
          (.Record (secOf m.section.val) m.record)) ∧
        (∀ e, fr = .Err e → m'.out = some (.Err e) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)) ∧
    (ys ≠ [] → ∃ (t1 o1 : Usize), t1.val = taken.val + 1 ∧ o1.val = m.offset.val + 1 ∧
      runLoop m bytes taken true = runLoop { m with offset := o1, data := r' } bytes t1 true) := by
  have hmin : min (1#usize).val (b :: ys).length = 1 := by simp
  constructor
  · intro hys fr hfr
    subst hys
    have hrp := (rbyte_plain m b r' hs ho (by simp at hmax; omega) hbyte).2.2 hnf
      (by simp at hE; omega) hs1 hs3 hcnt fr hfr
    obtain ⟨m1, hm1, hok, herr⟩ := hrp
    obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken [b] rest 1#usize m.data m1
      hs ho hdrop (by simp) hE hmax hat hrl (by decide)
      (fun sk hskv => by
        have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hskv]; rfl)
        rw [this]; exact hsk)
      (fun i3 hi3 => by
        have : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3]; simp)
        rw [this]; simpa using hm1)
    refine ⟨t1, m1, by rw [ht1]; rfl, ?_, hok, herr⟩
    rw [hstep]
    rcases fr with u | e
    · obtain ⟨z, s', -, -, -, -, -, -, -, -, -, -, hout⟩ := hok rfl
      exact DnsData.loop_out m1 bytes t1 _ hout
    · obtain ⟨hout, -⟩ := herr e rfl
      exact DnsData.loop_out m1 bytes t1 _ hout
  · intro hys
    have hpos : 0 < ys.length := List.length_pos_iff.mpr hys
    obtain ⟨o1, ho1, hrb⟩ := (rbyte_plain m b r' hs ho (by simp at hmax; omega) hbyte).2.1 hnf
      (by simp at hE; omega)
    obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken (b :: ys) rest 1#usize m.data
      { m with offset := o1, data := r' } hs ho hdrop (by simp) hE hmax hat hrl (by decide)
      (fun sk hskv => by
        have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hskv, hmin]; rfl)
        rw [this]; exact hsk)
      (fun i3 hi3 => by
        have : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, hmin]; simp)
        rw [this]; simpa [hmin] using hrb)
    exact ⟨t1, o1, by rw [ht1, hmin], ho1, hstep⟩

theorem loop_options_from (bytes : Slice U8) (rest : List U8) :
    ∀ (n : Nat) (m : RM) (taken : Usize) (y : List U8) (len lft : U16),
      y.length = n → 0 < y.length →
      bytes.val.drop taken.val = y ++ rest →
      m.stage = .Data → m.out = none → m.data = .Options 0#u8 len lft →
      m.record.data.end.val = m.offset.val + y.length →
      m.offset.val + y.length + 1 ≤ Usize.max →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' y t taken
          (∃ opts, Dns.decodeOptions wire(y) y.length 0 = .ok opts) m.lengths := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m taken y len lft hn hy hdrop hs ho hd hE hmax hs1 hs3 hcnt
    have hsk0 : ∀ (h : U8) (a b : U16), dns_message.DataRule.skip (.Options h a b) 0#usize =
        ok (.Options h a b) := by
      intro h a b
      have : core.num.U16.saturating_sub b (UScalar.cast .U16 0#usize) = b := by
        apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
      simp [dns_message.DataRule.skip, lift, this]
    have hstep_opt : ∀ (m0 : RM) (h0 : U8) (a0 b0 : U16) (x : U8) (xs : List U8) (tk : Usize)
        (r' : dns_message.DataRule),
        h0.val < 4 → m0.stage = .Data → m0.out = none → m0.data = .Options h0 a0 b0 →
        bytes.val.drop tk.val = (x :: xs) ++ rest →
        m0.record.data.end.val = m0.offset.val + (x :: xs).length →
        m0.offset.val + (x :: xs).length + 1 ≤ Usize.max →
        1 ≤ m0.section.val → m0.section.val ≤ 3 → m0.counts.val[m0.section.val]! ≠ 0#u16 →
        dns_message.DataRule.plain_byte (.Options h0 a0 b0) x m0.offset = ok (.Ok (), r') →
        (∀ e, r' ≠ .Failed e) →
        (xs = [] → ∀ fr, dns_message.DataRule.finish r' = ok fr →
          ∃ t1 m', t1.val = tk.val + 1 ∧ runLoop m0 bytes tk true = ok (t1, m') ∧
            (fr = .Ok () → Completed { m0 with offset := m0.record.data.end } m'
              (.Record (secOf m0.section.val) m0.record)) ∧
            (∀ e, fr = .Err e → m'.out = some (.Err e) ∧ m'.stage = .Done ∧
              m'.opt_seen = m0.opt_seen ∧ m'.section = m0.section ∧ m'.have = m0.have ∧ m'.fixed = m0.fixed)) ∧
        (xs ≠ [] → ∃ (t1 o1 : Usize), t1.val = tk.val + 1 ∧ o1.val = m0.offset.val + 1 ∧
          runLoop m0 bytes tk true = runLoop { m0 with offset := o1, data := r' } bytes t1 true) := by
      intro m0 h0 a0 b0 x xs tk r' hh0 hs0 ho0 hd0 hdr0 hE0 hmx0 hs10 hs30 hcnt0 hp0 hnf0
      have hrl0 : dns_message.DataRule.run_length (.Options h0 a0 b0) = ok 1#usize := by
        have hne4 : h0 ≠ 4#u8 := fun h => by rw [h] at hh0; simp at hh0
        simp only [dns_message.DataRule.run_length]
        split
        · exact absurd rfl hne4
        · simp
      exact loop_options_one_byte m0 bytes tk x xs rest r' hs0 ho0 hdr0 hE0 hmx0 hs10 hs30 hcnt0
        (by rw [hd0]; rfl) (by rw [hd0]; exact hrl0) (by rw [hd0]; exact hsk0 h0 a0 b0)
        (by rw [hd0]; exact data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ hp0) hnf0
    have h01 : (0#u8 : U8) + 1#u8 = ok 1#u8 := u8_add_ok 0#u8 1#u8 1#u8 rfl
    have h12 : (1#u8 : U8) + 1#u8 = ok 2#u8 := u8_add_ok 1#u8 1#u8 2#u8 rfl
    have h23 : (2#u8 : U8) + 1#u8 = ok 3#u8 := u8_add_ok 2#u8 1#u8 3#u8 rfl
    have h34 : (3#u8 : U8) + 1#u8 = ok 4#u8 := u8_add_ok 3#u8 1#u8 4#u8 rfl
    match y with
    | [] => simp at hy
    | [b0] =>
      have hp0 : dns_message.DataRule.plain_byte (.Options 0#u8 len lft) b0 m.offset =
          ok (.Ok (), .Options 1#u8 len lft) := by
        simp [dns_message.DataRule.plain_byte, h01]
      obtain ⟨t1, m', ht1, hrl, -, herr⟩ := (hstep_opt m 0#u8 len lft b0 [] taken _ (by decide)
        hs ho hd hdrop hE hmax hs1 hs3 hcnt hp0 (fun _ h => by cases h)).1 rfl
        (.Err (.Opt .OptionPastEnd)) rfl
      refine ⟨t1, m', hrl, fun hex => ?_, fun _ => ⟨_, herr _ rfl⟩⟩
      exfalso; obtain ⟨opts, hopts⟩ := hex
      rw [Dns.decodeOptions] at hopts; simp at hopts
      split at hopts
      · omega
      · cases hopts
    | [b0, b1] =>
      have hp0 : dns_message.DataRule.plain_byte (.Options 0#u8 len lft) b0 m.offset =
          ok (.Ok (), .Options 1#u8 len lft) := by simp [dns_message.DataRule.plain_byte, h01]
      obtain ⟨t1, o1, ht1, ho1, h1⟩ := (hstep_opt m 0#u8 len lft b0 [b1] taken _ (by decide)
        hs ho hd hdrop hE hmax hs1 hs3 hcnt hp0 (fun _ h => by cases h)).2 (by simp)
      have hp1 : dns_message.DataRule.plain_byte (.Options 1#u8 len lft) b1 o1 =
          ok (.Ok (), .Options 2#u8 len lft) := by simp [dns_message.DataRule.plain_byte, h12]
      obtain ⟨t2, m', ht2, hrl, -, herr⟩ := (hstep_opt { m with offset := o1, data := .Options 1#u8 len lft }
        1#u8 len lft b1 [] t1 _ (by decide) hs ho rfl
        (by rw [ht1, ← List.drop_drop, hdrop]; simp) (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega)
        hs1 hs3 hcnt hp1 (fun _ h => by cases h)).1 rfl
        (.Err (.Opt .OptionPastEnd)) rfl
      refine ⟨t2, m', by rw [h1, hrl], fun hex => ?_, fun _ => ⟨_, herr _ rfl⟩⟩
      exfalso; obtain ⟨opts, hopts⟩ := hex
      rw [Dns.decodeOptions] at hopts; simp at hopts
      split at hopts
      · omega
      · cases hopts
    | [b0, b1, b2] =>
      have hp0 : dns_message.DataRule.plain_byte (.Options 0#u8 len lft) b0 m.offset =
          ok (.Ok (), .Options 1#u8 len lft) := by simp [dns_message.DataRule.plain_byte, h01]
      obtain ⟨t1, o1, ht1, ho1, h1⟩ := (hstep_opt m 0#u8 len lft b0 [b1, b2] taken _ (by decide)
        hs ho hd hdrop hE hmax hs1 hs3 hcnt hp0 (fun _ h => by cases h)).2 (by simp)
      have hp1 : dns_message.DataRule.plain_byte (.Options 1#u8 len lft) b1 o1 =
          ok (.Ok (), .Options 2#u8 len lft) := by simp [dns_message.DataRule.plain_byte, h12]
      obtain ⟨t2, o2, ht2, ho2, h2⟩ := (hstep_opt { m with offset := o1, data := .Options 1#u8 len lft }
        1#u8 len lft b1 [b2] t1 _ (by decide) hs ho rfl
        (by rw [ht1, ← List.drop_drop, hdrop]; simp) (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega)
        hs1 hs3 hcnt hp1 (fun _ h => by cases h)).2 (by simp)
      simp only at ho2
      obtain ⟨z, hz, -⟩ := u8_shift8 b2
      have hp2 : dns_message.DataRule.plain_byte (.Options 2#u8 len lft) b2 o2 =
          ok (.Ok (), .Options 3#u8 z lft) := by
        simp [dns_message.DataRule.plain_byte, lift, hz, h23]
      obtain ⟨t3, m', ht3, hrl, -, herr⟩ := (hstep_opt { m with offset := o2, data := .Options 2#u8 len lft }
        2#u8 len lft b2 [] t2 _ (by decide) hs ho rfl
        (by rw [ht2, ht1, ← List.drop_drop, ← List.drop_drop, hdrop]; simp)
        (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega)
        hs1 hs3 hcnt hp2 (fun _ h => by cases h)).1 rfl
        (.Err (.Opt .OptionPastEnd)) rfl
      refine ⟨t3, m', by rw [h1, h2, hrl], fun hex => ?_, fun _ => ⟨_, herr _ rfl⟩⟩
      exfalso; obtain ⟨opts, hopts⟩ := hex
      rw [Dns.decodeOptions] at hopts; simp at hopts
      split at hopts
      · omega
      · cases hopts
    | b0 :: b1 :: b2 :: b3 :: tl =>
      have hp0 : dns_message.DataRule.plain_byte (.Options 0#u8 len lft) b0 m.offset =
          ok (.Ok (), .Options 1#u8 len lft) := by simp [dns_message.DataRule.plain_byte, h01]
      obtain ⟨t1, o1, ht1, ho1, h1⟩ := (hstep_opt m 0#u8 len lft b0 (b1 :: b2 :: b3 :: tl) taken _ (by decide)
        hs ho hd hdrop hE hmax hs1 hs3 hcnt hp0 (fun _ h => by cases h)).2 (by simp)
      have hp1 : dns_message.DataRule.plain_byte (.Options 1#u8 len lft) b1 o1 =
          ok (.Ok (), .Options 2#u8 len lft) := by simp [dns_message.DataRule.plain_byte, h12]
      obtain ⟨t2, o2, ht2, ho2, h2⟩ := (hstep_opt { m with offset := o1, data := .Options 1#u8 len lft }
        1#u8 len lft b1 (b2 :: b3 :: tl) t1 _ (by decide) hs ho rfl
        (by rw [ht1, ← List.drop_drop, hdrop]; simp) (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega)
        hs1 hs3 hcnt hp1 (fun _ h => by cases h)).2 (by simp)
      simp only at ho2
      obtain ⟨z, hz, hzv⟩ := DnsTail.shift8 (core.convert.num.FromU16U8.from b2)
        (by rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac)
      have hp2 : dns_message.DataRule.plain_byte (.Options 2#u8 len lft) b2 o2 =
          ok (.Ok (), .Options 3#u8 z lft) := by
        simp [dns_message.DataRule.plain_byte, lift, hz, h23]
      obtain ⟨t3, o3, ht3, ho3, h3⟩ := (hstep_opt { m with offset := o2, data := .Options 2#u8 len lft }
        2#u8 len lft b2 (b3 :: tl) t2 _ (by decide) hs ho rfl
        (by rw [ht2, ht1, ← List.drop_drop, ← List.drop_drop, hdrop]; simp)
        (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega)
        hs1 hs3 hcnt hp2 (fun _ h => by cases h)).2 (by simp)
      simp only at ho3
      let olen := z ||| core.convert.num.FromU16U8.from b3
      have holenv : olen.val = Dns.be16 wire(b0 :: b1 :: b2 :: b3 :: tl) 2 := by
        rw [DnsTail.or_low z b3 _ (by rw [hzv, core.convert.num.FromU16U8.from_val_eq]),
          DnsFraming.be16_at (b0 :: b1 :: b2 :: b3 :: tl) 2 (by simp)]
        simp
      have hp3 : dns_message.DataRule.plain_byte (.Options 3#u8 z lft) b3 o3 =
          ok (.Ok (), .Options (if olen = 0#u16 then 0#u8 else 4#u8) olen olen) := by
        by_cases h0 : olen = 0#u16 <;> simp [dns_message.DataRule.plain_byte, lift, olen, h0, h34]
      have hdrop3 : bytes.val.drop t3.val = (b3 :: tl) ++ rest := by
        rw [ht3, ht2, ht1, ← List.drop_drop, ← List.drop_drop, ← List.drop_drop, hdrop]; simp
      have hspec_step : (∃ opts, Dns.decodeOptions wire(b0 :: b1 :: b2 :: b3 :: tl) (tl.length + 4) 0 = .ok opts) ↔
          (olen.val ≤ tl.length ∧
            ∃ opts, Dns.decodeOptions wire(tl.drop olen.val) (tl.length - olen.val) 0 = .ok opts) := by
        rw [Dns.decodeOptions]
        simp only [List.length_map, List.length_cons, Nat.zero_add, ← holenv]
        have hpos4 : 0 < tl.length + 1 + 1 + 1 + 1 := by omega
        simp only [hpos4, ↓reduceDIte]
        by_cases hfit : olen.val ≤ tl.length
        · have hfit' : 4 + olen.val ≤ tl.length + 1 + 1 + 1 + 1 := by omega
          simp only [hfit', hfit, ↓reduceIte, true_and]
          have hsh := DnsFraming.decodeOptions_shift
            (wire([b0, b1, b2, b3] ++ tl.take olen.val)) (wire(tl.drop olen.val)) [] 0
          simp only [List.append_nil, Nat.add_zero, List.length_map, List.length_append,
            List.length_cons, List.length_nil, List.length_take, List.length_drop] at hsh
          have hjoin : wire([b0, b1, b2, b3] ++ tl.take olen.val) ++ wire(tl.drop olen.val) =
              wire(b0 :: b1 :: b2 :: b3 :: tl) := by
            simp only [← List.map_append, List.cons_append, List.nil_append, List.take_append_drop]
          rw [hjoin, Nat.min_eq_left hfit] at hsh
          rw [show tl.length + 4 = 0 + 1 + 1 + 1 + 1 + olen.val + (tl.length - olen.val) by omega,
            show 4 + olen.val = 0 + 1 + 1 + 1 + 1 + olen.val by omega, hsh]
          cases Dns.decodeOptions wire(tl.drop olen.val) (tl.length - olen.val) 0 <;> simp
        · have hfit' : ¬ 4 + olen.val ≤ tl.length + 1 + 1 + 1 + 1 := by omega
          simp [hfit', hfit]
      by_cases htl0 : tl = []
      · subst htl0
        have hs3 := (hstep_opt { m with offset := o3, data := .Options 3#u8 z lft } 3#u8 z lft b3 [] t3 _
          (by decide) hs ho rfl hdrop3 (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega)
          hs1 hs3 hcnt hp3 (fun _ h => by cases h)).1 rfl
        by_cases hz0 : olen = 0#u16
        · obtain ⟨t4, m', ht4, h4, hok, -⟩ := hs3 (.Ok ()) (by simp [dns_message.DataRule.finish, hz0])
          refine ⟨t4, m', by rw [h1, h2, h3, h4], fun _ => ⟨by simp; omega, hok rfl⟩, fun hno => ?_⟩
          exfalso; apply hno; rw [show [b0, b1, b2, b3].length = [].length + 4 from rfl, hspec_step]
          refine ⟨by rw [hz0]; simp, [], ?_⟩
          rw [Dns.decodeOptions]; simp
        · obtain ⟨t4, m', ht4, h4, -, herr⟩ := hs3 (.Err (.Opt .OptionPastEnd))
            (by simp [dns_message.DataRule.finish, hz0])
          refine ⟨t4, m', by rw [h1, h2, h3, h4], fun hex => ?_, fun _ => ⟨_, herr _ rfl⟩⟩
          exfalso; rw [show [b0, b1, b2, b3].length = [].length + 4 from rfl, hspec_step] at hex
          have : olen.val = 0 := by simpa using hex.1
          exact hz0 (UScalar.eq_of_val_eq (by simpa using this))
      · obtain ⟨t4, o4, ht4, ho4, h4⟩ := (hstep_opt { m with offset := o3, data := .Options 3#u8 z lft }
          3#u8 z lft b3 tl t3 _ (by decide) hs ho rfl hdrop3 (by simp at hE ⊢; omega)
          (by simp at hmax ⊢; omega) hs1 hs3 hcnt hp3 (fun _ h => by cases h)).2 htl0
        simp only at ho4
        have hdrop4 : bytes.val.drop t4.val = tl ++ rest := by
          rw [ht4, ← List.drop_drop, hdrop3]; simp
        have htlpos : 0 < tl.length := List.length_pos_iff.mpr htl0
        by_cases hz0 : olen = 0#u16
        · simp only [hz0, ↓reduceIte] at h4
          obtain ⟨tf, mf, hloop, hout⟩ := ih tl.length (by simp at hn; omega)
            { m with offset := o4, data := .Options 0#u8 0#u16 0#u16 } t4 tl 0#u16 0#u16 rfl
            htlpos hdrop4 hs ho rfl (by simp at hE ⊢; omega) (by simp at hmax ⊢; omega) hs1 hs3 hcnt
          refine ⟨tf, mf, by rw [h1, h2, h3, h4, hloop], ?_, ?_⟩
          · intro hex
            rw [show (b0 :: b1 :: b2 :: b3 :: tl).length = tl.length + 4 from rfl, hspec_step] at hex
            have ⟨htf, hcomp⟩ := hout.1 (by simpa [hz0] using hex.2)
            exact ⟨by simp; omega, hcomp⟩
          · intro hno
            apply hout.2
            intro h2'; apply hno
            rw [show (b0 :: b1 :: b2 :: b3 :: tl).length = tl.length + 4 from rfl, hspec_step]
            exact ⟨by rw [hz0]; simp, by simpa [hz0] using h2'⟩
        · simp only [hz0, ↓reduceIte] at h4
          have holpos : 0 < olen.val := by
            rcases Nat.eq_zero_or_pos olen.val with h | h
            · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hz0
            · exact h
          let rl : Usize := UScalar.cast .Usize olen
          have hrlv : rl.val = olen.val := u16_to_usize_val olen
          have hrl : dns_message.DataRule.run_length (.Options 4#u8 olen olen) = ok rl := by
            have hne0 : rl ≠ 0#usize := fun h => by
              have := congrArg UScalar.val h; rw [hrlv] at this; simp at this; omega
            change (do let count ← ok rl; if count = 0#usize then ok 1#usize else ok count) = ok rl
            simp [hne0]
          have ho4_val : o4.val = m.offset.val + 4 := by omega
          have hE4 : m.record.data.end.val = o4.val + tl.length := by simp at hE; omega
          have hmax4 : o4.val + tl.length + 1 ≤ Usize.max := by simp at hmax; omega
          let cnt := min olen.val tl.length
          have hcnt0 : 0 < cnt := by simp only [cnt]; omega
          have hsk_val : ∀ sk : Usize, sk.val = cnt - 1 →
              (core.num.U16.saturating_sub olen (UScalar.cast .U16 sk)).val = olen.val - (cnt - 1) := by
            intro sk hsk
            have hol65 : olen.val < 65536 := by scalar_tac
            have hsk65 : sk.val < 65536 := by simp only [cnt] at hsk; omega
            rw [DnsTail.u16_sat_sub_val, u16_cast_val sk hsk65, hsk]
          let rem1 : U16 := mkU16 (olen.val - (cnt - 1))
          have hrem1v : rem1.val = olen.val - (cnt - 1) := mkU16_val _ (by
            have : olen.val < 65536 := by scalar_tac
            omega)
          have hsk : ∀ sk : Usize, sk.val = min rl.val tl.length - 1 →
              dns_message.DataRule.skip (.Options 4#u8 olen olen) sk = ok (.Options 4#u8 olen rem1) := by
            intro sk hsk
            have heq : core.num.U16.saturating_sub olen (UScalar.cast .U16 sk) = rem1 := by
              apply UScalar.eq_of_val_eq
              rw [hsk_val sk (by rw [hsk, hrlv]), hrem1v]
            simp [dns_message.DataRule.skip, lift, heq]
          by_cases hfit : olen.val ≤ tl.length
          · have hcnt_eq : cnt = olen.val := Nat.min_eq_left hfit
            have hrem1_eq : rem1 = 1#u16 := UScalar.eq_of_val_eq (by rw [hrem1v, hcnt_eq]; show _ = 1; omega)
            have hpb : ∀ (x : U8) (o : Usize),
                dns_message.DataRule.plain_byte (.Options 4#u8 olen rem1) x o =
                  ok (.Ok (), .Options 0#u8 olen 0#u16) := by
              intro x o
              have : core.num.U16.saturating_sub rem1 1#u16 = 0#u16 := by
                rw [hrem1_eq]; decide
              simp [dns_message.DataRule.plain_byte, lift, this]
            by_cases heq : olen.val = tl.length
            · obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = o4.val + (cnt - 1) :=
                ⟨mkUsize (o4.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
              obtain ⟨m5, hm5, hok5, -⟩ := (rbyte_plain { m with offset := i30, data := .Options 4#u8 olen rem1 }
                (tl[cnt - 1]'(by omega)) (.Options 0#u8 olen 0#u16) hs ho
                (by simp only; rw [hi30]; omega)
                (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
                (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt
                (.Ok ()) (by simp [dns_message.DataRule.finish])
              have hcomp5 := hok5 rfl
              obtain ⟨_, hout5⟩ := hcomp5.out_eq
              obtain ⟨t5, ht5, h5⟩ := run_loop_plain_step { m with offset := o4, data := .Options 4#u8 olen olen }
                bytes t4 tl rest rl (.Options 4#u8 olen rem1) m5 hs ho hdrop4 htlpos
                hE4 hmax4 rfl hrl (by omega) hsk
                (fun i3 hi3 => by
                  have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
                  rw [this]; simpa only [hrlv] using hm5)
              refine ⟨t5, m5, by rw [h1, h2, h3, h4, h5, DnsData.loop_out m5 bytes t5 _ hout5], ?_, ?_⟩
              · intro _; exact ⟨by simp [ht5, hrlv, ht4, ht3, ht2, ht1]; omega, hcomp5⟩
              · intro hno; exfalso; apply hno
                rw [show (b0 :: b1 :: b2 :: b3 :: tl).length = tl.length + 4 from rfl, hspec_step]
                refine ⟨hfit, [], ?_⟩
                rw [Dns.decodeOptions]; simp [heq]
            · obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = o4.val + (cnt - 1) :=
                ⟨mkUsize (o4.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
              obtain ⟨o5, ho5, hm5⟩ := (rbyte_plain { m with offset := i30, data := .Options 4#u8 olen rem1 }
                (tl[cnt - 1]'(by omega)) (.Options 0#u8 olen 0#u16) hs ho
                (by simp only; rw [hi30]; omega)
                (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.1
                (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
              simp only at ho5
              obtain ⟨t5, ht5, h5⟩ := run_loop_plain_step { m with offset := o4, data := .Options 4#u8 olen olen }
                bytes t4 tl rest rl (.Options 4#u8 olen rem1)
                { m with offset := o5, data := .Options 0#u8 olen 0#u16 } hs ho hdrop4 htlpos
                hE4 hmax4 rfl hrl (by omega) hsk
                (fun i3 hi3 => by
                  have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
                  rw [this]; simpa only [hrlv] using hm5)
              obtain ⟨tf, mf, hloop, hout⟩ := ih (tl.drop olen.val).length (by simp at hn ⊢; omega)
                { m with offset := o5, data := .Options 0#u8 olen 0#u16 } t5 (tl.drop olen.val) olen 0#u16 rfl
                (by simp; omega)
                (by rw [ht5, hrlv, show min olen.val tl.length = olen.val from hcnt_eq, ← List.drop_drop, hdrop4, List.drop_append_of_le_length hfit])
                hs ho rfl (by simp; omega) (by simp; omega) hs1 hs3 hcnt
              refine ⟨tf, mf, by rw [h1, h2, h3, h4, h5, hloop], ?_, ?_⟩
              · intro hex
                rw [show (b0 :: b1 :: b2 :: b3 :: tl).length = tl.length + 4 from rfl, hspec_step] at hex
                obtain ⟨htf, hcomp⟩ := hout.1 (by simpa using hex.2)
                exact ⟨by simp at htf ⊢; omega, hcomp⟩
              · intro hno
                apply hout.2; intro h2'; apply hno
                rw [show (b0 :: b1 :: b2 :: b3 :: tl).length = tl.length + 4 from rfl, hspec_step]
                exact ⟨hfit, by simpa using h2'⟩
          · have hcnt_eq : cnt = tl.length := Nat.min_eq_right (by omega)
            have hrem2 : core.num.U16.saturating_sub rem1 1#u16 ≠ 0#u16 := by
              intro h; have := congrArg UScalar.val h
              rw [DnsTail.u16_sat_sub_val, hrem1v, hcnt_eq] at this; simp at this; omega
            have hpb : ∀ (x : U8) (o : Usize),
                dns_message.DataRule.plain_byte (.Options 4#u8 olen rem1) x o =
                  ok (.Ok (), .Options 4#u8 olen (core.num.U16.saturating_sub rem1 1#u16)) := by
              intro x o; simp [dns_message.DataRule.plain_byte, lift, hrem2]
            obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = o4.val + (cnt - 1) :=
              ⟨mkUsize (o4.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
            obtain ⟨m5, hm5, -, herr5⟩ := (rbyte_plain { m with offset := i30, data := .Options 4#u8 olen rem1 }
              (tl[cnt - 1]'(by omega)) (.Options 4#u8 olen (core.num.U16.saturating_sub rem1 1#u16)) hs ho
              (by simp only; rw [hi30]; omega)
              (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
              (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq]; omega) hs1 hs3 hcnt
              (.Err (.Opt .OptionPastEnd)) rfl
            obtain ⟨hout5, hst5, hopt5, hsec5, hhv5, hfx5⟩ := herr5 _ rfl
            obtain ⟨t5, ht5, h5⟩ := run_loop_plain_step { m with offset := o4, data := .Options 4#u8 olen olen }
              bytes t4 tl rest rl (.Options 4#u8 olen rem1) m5 hs ho hdrop4 htlpos
              hE4 hmax4 rfl hrl (by omega) hsk
              (fun i3 hi3 => by
                have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
                rw [this]; simpa only [hrlv] using hm5)
            refine ⟨t5, m5, by rw [h1, h2, h3, h4, h5, DnsData.loop_out m5 bytes t5 _ hout5], ?_, ?_⟩
            · intro hex; exfalso
              rw [show (b0 :: b1 :: b2 :: b3 :: tl).length = tl.length + 4 from rfl, hspec_step] at hex
              omega
            · intro _; exact ⟨_, hout5, hst5, hopt5, hsec5, hhv5, hfx5⟩

/-! ## `DataRule::Characters` with exact post-completion state -/

theorem loop_chars_exact (bytes : Slice U8) (rest : List U8) :
    ∀ (n : Nat) (m : RM) (taken : Usize) (y : List U8) (left : U8) (c : Usize) (pair : Bool)
      (st : DnsChars.St), y.length = n → 0 < y.length →
      bytes.val.drop taken.val = y ++ rest →
      m.stage = .Data → m.out = none → m.data = .Characters left c pair →
      m.record.data.end.val = m.offset.val + y.length →
      m.offset.val + y.length + 1 ≤ Usize.max → c.val + y.length + 1 ≤ Usize.max →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      List.foldlM DnsChars.step (m.data, m.lengths, m.labels, m.offset) y = ok st →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' y t taken (dns_message.DataRule.finish st.1 = ok (.Ok ())) m.lengths := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m taken y left c pair st hn hy hdrop hs ho hd hE hmax hc hs1 hs3 hcnt hfold
    let rlN := if left.val = 0 then 1 else left.val
    let rl : Usize := if left.val = 0 then 1#usize else UScalar.cast .Usize left
    have hrlv : rl.val = rlN := by
      simp only [rl, rlN]
      split
      · rfl
      · exact u8_to_usize_val left
    have hrl : dns_message.DataRule.run_length (.Characters left c pair) = ok rl := by
      by_cases h0 : left.val = 0
      · have hcast : UScalar.cast .Usize left = 0#usize := UScalar.eq_of_val_eq (by
          rw [u8_to_usize_val, h0]; rfl)
        simp [dns_message.DataRule.run_length, lift, hcast, rl, h0]
      · have hcast : UScalar.cast .Usize left ≠ 0#usize := fun h => h0 (by
          have := congrArg UScalar.val h; rw [u8_to_usize_val] at this; simpa using this)
        simp [dns_message.DataRule.run_length, lift, hcast, rl, h0]
    let cnt := min rlN y.length
    have hcnt0 : 0 < cnt := by simp only [cnt, rlN]; split <;> omega
    have hcnty : cnt ≤ y.length := by simp only [cnt]; omega
    rw [hd] at hfold
    obtain ⟨st1, hst1, hrest⟩ := DnsData.fold_split _ st y cnt hfold
    have hleft255 : left.val ≤ 255 := by scalar_tac
    let left1 : U8 := mkU8 (left.val - (cnt - 1))
    have hl1v : left1.val = left.val - (cnt - 1) := mkU8_val _ (by omega)
    have hsk : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip (.Characters left c pair) sk = ok (.Characters left1 c pair) := by
      intro sk hsk
      have heq : core.num.U8.saturating_sub left (UScalar.cast .U8 sk) = left1 := by
        apply UScalar.eq_of_val_eq
        rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by
          rw [hsk, hrlv]; simp only [rlN]; split <;> omega), hsk, hrlv, hl1v]
      simp [dns_message.DataRule.skip, lift, heq]
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    let b := y[cnt - 1]'(by omega)
    by_cases hl0 : left.val = 0
    · have hcnt1 : cnt = 1 := by simp only [cnt, rlN, hl0, ↓reduceIte]; omega
      have hl1z : left1.val = 0 := by rw [hl1v, hl0]; omega
      obtain ⟨c1, hc1v, hb1⟩ := DnsChars.byte_chars left1 c pair b i30 m.lengths m.labels (by omega)
      rw [ite_eq_right_iff.mpr (fun h => absurd hl1z h)] at hb1
      obtain ⟨c1', hc1v', hb1'⟩ := DnsChars.byte_chars left c pair b m.offset m.lengths m.labels (by omega)
      rw [ite_eq_right_iff.mpr (fun h => absurd hl0 h)] at hb1'
      have hcc : c1' = c1 := UScalar.eq_of_val_eq (by rw [hc1v, hc1v'])
      rw [hcc] at hb1'
      have hy1 : y.take cnt = [b] := by
        rw [hcnt1]
        cases y with
        | nil => simp at hy
        | cons y0 ys => simp [b, hcnt1]
      rw [hy1] at hst1
      obtain ⟨o1, ho1, hstep0⟩ := DnsChars.step_eq _ b m.offset m.lengths m.labels _ hb1' (by omega)
      rw [List.foldlM_cons, hstep0, bind_tc_ok, List.foldlM_nil] at hst1
      simp only [pure, ok.injEq] at hst1
      subst hst1
      by_cases hf : pair = true ∧ 2 < c.val + 1
      · obtain ⟨hp, h2⟩ := hf; subst hp
        simp only [h2, and_self, ↓reduceIte] at hb1 hrest
        obtain ⟨o', hfail⟩ := DnsChars.fold_failed .Rdata m.lengths m.labels (y.drop cnt) o1 (by simp; omega)
        rw [hfail, ok.injEq] at hrest; subst hrest
        have hrb := (rbyte_plain { m with offset := i30, data := .Characters left1 c true }
          b (.Failed .Rdata) hs ho (by simp only; rw [hi30]; omega) hb1).1 .Rdata rfl
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Characters left1 c true) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
          (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv, b] using hrb)
        refine ⟨t1, _, by rw [hstep, DnsData.loop_out _ bytes t1 _ rfl], ?_, ?_⟩
        · intro h; simp [dns_message.DataRule.finish] at h
        · intro _; exact ⟨.Rdata, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hf, ↓reduceIte] at hb1 hrest
        by_cases hlast : cnt < y.length
        · obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
            b (.Characters b c1 pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.1
            (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Characters left1 c pair) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
            (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv, b] using hm1)
          simp only at hvv; have hvo : v = o1 := UScalar.eq_of_val_eq (by rw [hvv, ho1, hi30]; omega)
          obtain ⟨tf, mf, hloop, hout⟩ := ih (y.length - cnt) (by omega)
            { m with offset := v, data := .Characters b c1 pair } t1 (y.drop cnt) b c1 pair st
            (by simp) (by simp; omega)
            (by rw [ht1, hrlv, ← List.drop_drop, hdrop, List.drop_append_of_le_length hcnty])
            hs ho rfl (by simp; omega) (by simp; omega) (by simp; omega) hs1 hs3 hcnt
            (by rw [hvo]; exact hrest)
          refine ⟨tf, mf, by rw [hstep, hloop], ?_, ?_⟩
          · intro hok; obtain ⟨htf, hcomp⟩ := hout.1 hok
            exact ⟨by simp at htf ⊢; omega, hcomp⟩
          · exact hout.2
        · have hcy : cnt = y.length := by omega
          rw [hcy, List.drop_length, List.foldlM_nil] at hrest
          simp only [pure, ok.injEq] at hrest; subst hrest
          obtain ⟨fr, hfr⟩ : ∃ fr, dns_message.DataRule.finish (.Characters b c1 pair) = ok fr :=
            ⟨_, DnsChars.finish_chars b c1 pair⟩
          obtain ⟨m1, hm1, hok, herr⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
            b (.Characters b c1 pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.2
            (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt fr hfr
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Characters left1 c pair) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
            (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv, b] using hm1)
          rcases fr with u | e
          · have hcomp := hok rfl
            obtain ⟨_, hout1⟩ := hcomp.out_eq
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
              fun _ => ⟨by rw [ht1, hrlv]; exact congrArg (taken.val + ·) hcy, hcomp⟩,
              fun h => absurd hfr h⟩
          · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr e rfl
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
              (fun h => by rw [hfr, ok.injEq] at h; cases h), fun _ => ⟨e, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩
    · have hcntl : cnt ≤ left.val := by simp only [cnt, rlN, hl0, ↓reduceIte]; omega
      have hl1nz : left1.val ≠ 0 := by rw [hl1v]; omega
      obtain ⟨c1, -, hb1⟩ := DnsChars.byte_chars left1 c pair b i30 m.lengths m.labels (by omega)
      rw [ite_eq_left hl1nz] at hb1
      generalize hl2 : core.num.U8.saturating_sub left1 1#u8 = l2 at hb1
      have hl2v : l2.val = left.val - cnt := by rw [← hl2, DnsName.u8_sat_sub_val, hl1v]; simp; omega
      obtain ⟨left', o', hlv', hpay, hov'⟩ := DnsChars.chars_payload c pair m.lengths m.labels (by omega)
        (y.take cnt) left m.offset (by simp; omega) (by simp; omega)
      rw [hpay, ok.injEq] at hst1; subst hst1
      have hll : left' = l2 := UScalar.eq_of_val_eq (by rw [hlv', hl2v]; simp; omega)
      rw [hll] at hrest
      by_cases hlast : cnt < y.length
      · obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
          b (.Characters l2 c pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.1
          (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Characters left1 c pair) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
          (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv, b] using hm1)
        simp only at hvv; have hvo : v = o' := UScalar.eq_of_val_eq (by rw [hvv, hov', hi30]; simp; omega)
        obtain ⟨tf, mf, hloop, hout⟩ := ih (y.length - cnt) (by omega)
          { m with offset := v, data := .Characters l2 c pair } t1 (y.drop cnt) l2 c pair st
          (by simp) (by simp; omega)
          (by rw [ht1, hrlv, ← List.drop_drop, hdrop, List.drop_append_of_le_length hcnty])
          hs ho rfl (by simp; omega) (by simp; omega) (by simp; omega) hs1 hs3 hcnt
          (by rw [hvo]; exact hrest)
        refine ⟨tf, mf, by rw [hstep, hloop], ?_, hout.2⟩
        intro hok; obtain ⟨htf, hcomp⟩ := hout.1 hok
        exact ⟨by simp at htf ⊢; omega, hcomp⟩
      · have hcy : cnt = y.length := by omega
        rw [hcy, List.drop_length, List.foldlM_nil] at hrest
        simp only [pure, ok.injEq] at hrest; subst hrest
        obtain ⟨fr, hfr⟩ : ∃ fr, dns_message.DataRule.finish (.Characters l2 c pair) = ok fr :=
          ⟨_, DnsChars.finish_chars l2 c pair⟩
        obtain ⟨m1, hm1, hok, herr⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
          b (.Characters l2 c pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt fr hfr
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Characters left1 c pair) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
          (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv, b] using hm1)
        rcases fr with u | e
        · have hcomp := hok rfl
          obtain ⟨_, hout1⟩ := hcomp.out_eq
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            fun _ => ⟨by rw [ht1, hrlv]; exact congrArg (taken.val + ·) hcy, hcomp⟩,
            fun h => absurd hfr h⟩
        · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr e rfl
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            (fun h => by rw [hfr, ok.injEq] at h; cases h), fun _ => ⟨e, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩

/-! ## `DataRule::Names` tails: Fixed, Rest, Bitmaps, SvcParams, Tsig, Nxt, Caa -/

/-- Helper: running `Names 0 0 tail scan` over `y` with a tail that never skips (`run_length = 1`)
is a simple step-by-step fold of `TailRule::byte`, OR we prove the general equivalence
between `Names 0 0 tail scan` in `runLoop` and `List.foldlM DnsTail.tstep (.Ok tail) y`! -/

theorem tail_fixed_spec (m : RM) (bytes : Slice U8) (taken : Usize) (y rest : List U8)
    (k : U8) (sc : dns_message.NameScan)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Names 0#u8 0#u8 (.Fixed k) sc)
    (hdrop : bytes.val.drop taken.val = y ++ rest) (hy : 0 < y.length)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      DataOutcome m m' y t taken (y.length = k.val) m.lengths := by
  by_cases hk0 : k = 0#u8
  · subst hk0
    have hpb : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) (y[0]'(by omega)) m.offset =
        ok (.Err .Rdata, .Names 0#u8 0#u8 (.Fixed 0#u8) sc) := by
      simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte,
        Library.result_branch_err, Library.result_residual_same]
    have hb := data_byte_of_plain _ _ (y[0]'(by omega)) m.offset m.lengths m.labels
      (fun _ h => by cases h) rfl _ hpb
    obtain ⟨mErr, hrb, hErrP⟩ : ∃ mErr : RM,
        rbyte { m with data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc } (y[0]'(by omega)) = ok mErr ∧
        (mErr.out = some (.Err .Rdata) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
          mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
      ⟨_, (rbyte_plain { m with data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc } (y[0]'(by omega))
          (.Failed .Rdata) hs ho (by simp only; omega) hb).1 .Rdata rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsk0 : dns_message.DataRule.skip (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) 0#usize =
        ok (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) := by
      have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
      simp [dns_message.DataRule.skip, dns_message.TailRule.skip, lift, hss0]
    have h1min : min (1#usize).val y.length = 1 := by show min 1 y.length = 1; omega
    obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize m.data mErr hs ho hdrop hy hE hmax
      (by rw [hd]; rfl) (by rw [hd]; rfl) (by decide)
      (fun sk hsk => by
        have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
        rw [this, hd]; exact hsk0)
      (fun i3 hi3 => by
        have : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
        rw [this, hd]; simpa only [h1min] using hrb)
    refine ⟨t1, mErr, by rw [hstep, DnsData.loop_out mErr bytes t1 _ hErrP.1],
      (fun h => by simp only [show (0#u8 : U8).val = 0 from rfl] at h; omega),
      fun _ => ⟨.Rdata, hErrP⟩⟩
  · have hkpos : 0 < k.val := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hk0
      · exact h
    let rl : Usize := UScalar.cast .Usize k
    have hrlv : rl.val = k.val := u8_to_usize_val k
    have hrl : dns_message.DataRule.run_length (.Names 0#u8 0#u8 (.Fixed k) sc) = ok rl := by
      simp [dns_message.DataRule.run_length, dns_message.TailRule.run_length, hk0, rl]
    let cnt := min k.val y.length
    have hcnt0 : 0 < cnt := by simp only [cnt]; omega
    have hk255 : k.val < 256 := by scalar_tac
    let k1 : U8 := mkU8 (k.val - (cnt - 1))
    have hk1v : k1.val = k.val - (cnt - 1) := mkU8_val _ (by omega)
    have hk1nz : k1 ≠ 0#u8 := fun h => by
      have := congrArg UScalar.val h; rw [hk1v] at this; simp at this; omega
    obtain ⟨k2, hk2, hk2v⟩ := Library.ok_of_spec (U8.sub_spec (x := k1) (y := 1#u8) (by
      rw [hk1v]; simp; omega))
    have hk2v' : k2.val = k.val - cnt := by rw [hk2v.1, hk1v]; simp; omega
    have hsk : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip (.Names 0#u8 0#u8 (.Fixed k) sc) sk =
          ok (.Names 0#u8 0#u8 (.Fixed k1) sc) := by
      intro sk hsk
      have heq : core.num.U8.saturating_sub k (UScalar.cast .U8 sk) = k1 := by
        apply UScalar.eq_of_val_eq
        rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk, hrlv]; omega), hsk, hrlv, hk1v]
      simp [dns_message.DataRule.skip, dns_message.TailRule.skip, lift, heq]
    have hpb : ∀ (x : U8) (o : Usize),
        dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 (.Fixed k1) sc) x o =
          ok (.Ok (), .Names 0#u8 0#u8 (.Fixed k2) sc) := by
      intro x o
      simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte, hk1nz, hk2,
        Library.result_branch_ok]
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    by_cases hlt : k.val < y.length
    · have hcnt_eq : cnt = k.val := Nat.min_eq_left (by omega)
      have hk2z : k2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hk2v', hcnt_eq]; simp)
      obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 (.Fixed k1) sc }
        (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 (.Fixed k2) sc) hs ho
        (by simp only; rw [hi30]; omega)
        (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.1
        (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq]; omega)
      simp only at hvv
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names 0#u8 0#u8 (.Fixed k1) sc) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
        (by omega) (by rw [hd]; exact hsk)
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
          rw [this]; simpa only [hrlv] using hm1)
      -- Now at `Fixed 0` with `y.drop k.val` nonempty -> fails in 1 step!
      have hd' : { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed k2) sc }.data =
          .Names 0#u8 0#u8 (.Fixed 0#u8) sc := by rw [hk2z]
      have hy' : 0 < (y.drop cnt).length := by simp; omega
      have hpb0 : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 (.Fixed 0#u8) sc)
          ((y.drop cnt)[0]'hy') v = ok (.Err .Rdata, .Names 0#u8 0#u8 (.Fixed 0#u8) sc) := by
        simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte,
          Library.result_branch_err, Library.result_residual_same]
      have hb0 := data_byte_of_plain _ _ _ v m.lengths m.labels (fun _ h => by cases h) rfl _ hpb0
      obtain ⟨mErr, hrb0, hErrP⟩ : ∃ mErr : RM,
          rbyte { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc } ((y.drop cnt)[0]'hy') = ok mErr ∧
          (mErr.out = some (.Err .Rdata) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
            mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
        ⟨_, (rbyte_plain { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc }
            ((y.drop cnt)[0]'hy') (.Failed .Rdata) hs ho (by simp only; rw [hvv, hi30]; omega) hb0).1 .Rdata rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      have h1min' : min (1#usize).val (y.drop cnt).length = 1 := by show min 1 _ = 1; omega
      obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed k2) sc }
        bytes t1 (y.drop cnt) rest 1#usize (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) mErr hs ho
        (by rw [ht1, hrlv, show min k.val y.length = cnt from rfl, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)])
        hy' (by simp; omega) (by simp; omega) (by rw [hd']; rfl) (by rw [hd']; rfl) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min']; rfl)
          have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
            UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
          rw [this, hd']; simp [dns_message.DataRule.skip, dns_message.TailRule.skip, lift, hss0])
        (fun i3 hi3 => by
          have : i3 = v := UScalar.eq_of_val_eq (by rw [hi3, h1min']; simp)
          rw [this]; simpa only [h1min'] using hrb0)
      refine ⟨t2, mErr, by rw [hstep, hstep2, DnsData.loop_out mErr bytes t2 _ hErrP.1],
        (fun h => by omega), fun _ => ⟨.Rdata, hErrP⟩⟩
    · have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
      have hfin : dns_message.DataRule.finish (.Names 0#u8 0#u8 (.Fixed k2) sc) =
          ok (if k2 = 0#u8 then .Ok () else .Err .Rdata) := by
        simp only [dns_message.DataRule.finish, dns_message.TailRule.finish, dns_message.whole]
        by_cases h : k2 = 0#u8 <;> simp [h]
      obtain ⟨m1, hm1, hok1, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 (.Fixed k1) sc }
        (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 (.Fixed k2) sc) hs ho
        (by simp only; rw [hi30]; omega)
        (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
        (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq]; omega) hs1 hs3 hcnt _ hfin
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names 0#u8 0#u8 (.Fixed k1) sc) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
        (by omega) (by rw [hd]; exact hsk)
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
          rw [this]; simpa only [hrlv] using hm1)
      by_cases heq : y.length = k.val
      · have hk2z : k2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hk2v', hcnt_eq]; simp; omega)
        have hcomp := hok1 (by simp [hk2z])
        obtain ⟨_, hout1⟩ := hcomp.out_eq
        refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
          fun _ => ⟨by rw [ht1, hrlv]; exact congrArg (taken.val + ·) hcnt_eq, hcomp⟩, fun h => absurd heq h⟩
      · have hk2nz : k2 ≠ 0#u8 := fun h => heq (by
          have := congrArg UScalar.val h; rw [hk2v', hcnt_eq] at this; simp at this; omega)
        obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata (by simp [hk2nz])
        refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
          fun h => absurd h heq, fun _ => ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩

theorem tail_rest_spec (m : RM) (bytes : Slice U8) (taken : Usize) (y rest : List U8)
    (sc : dns_message.NameScan)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Names 0#u8 0#u8 .Rest sc)
    (hdrop : bytes.val.drop taken.val = y ++ rest) (hy : 0 < y.length)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      DataOutcome m m' y t taken True m.lengths := by
  have hmin : min core.num.Usize.MAX.val y.length = y.length := by
    have : y.length ≤ core.num.Usize.MAX.val := by simp [core.num.Usize.MAX]; omega
    omega
  obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (y.length - 1) :=
    ⟨mkUsize (m.offset.val + (y.length - 1)), mkUsize_val _ (by omega)⟩
  have hpb : ∀ (x : U8) (o : Usize),
      dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 .Rest sc) x o =
        ok (.Ok (), .Names 0#u8 0#u8 .Rest sc) := by
    intro x o; simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte, Library.result_branch_ok]
  obtain ⟨m1, hm1, hok1, -⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 .Rest sc }
    (y[y.length - 1]'(by omega)) (.Names 0#u8 0#u8 .Rest sc) hs ho (by simp only; rw [hi30]; omega)
    (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
    (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt (.Ok ())
    (by simp [dns_message.DataRule.finish, dns_message.TailRule.finish])
  have hcomp := hok1 rfl
  obtain ⟨_, hout1⟩ := hcomp.out_eq
  obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest core.num.Usize.MAX
    (.Names 0#u8 0#u8 .Rest sc) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by simp [core.num.Usize.MAX]; scalar_tac)
    (fun sk _ => by rw [hd]; simp [dns_message.DataRule.skip, dns_message.TailRule.skip])
    (fun i3 hi3 => by
      have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hmin])
      rw [this]; simpa only [hmin] using hm1)
  refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
    fun _ => ⟨by rw [ht1, hmin], hcomp⟩, fun h => absurd trivial h⟩

/- General bridge: any `TailRule` whose `run_length`/`skip` skips only bytes that
agree with `DnsTail.tstep` folding one byte at a time agrees in `runLoop` with
`List.foldlM DnsTail.tstep (.Ok tail) y`. -/

theorem caa_byte_0 (lf b : U8) :
    dns_message.Caa.byte ⟨0#u8, lf⟩ b = ok (.Ok (), ⟨1#u8, lf⟩) := by
  unfold dns_message.Caa.byte; dsimp only; split
  · rfl
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rename_i h _ _; exact absurd rfl h

theorem caa_byte_1 (lf b : U8) :
    dns_message.Caa.byte ⟨1#u8, lf⟩ b =
      if b = 0#u8 then ok (.Err .Rdata, ⟨1#u8, lf⟩) else ok (.Ok (), ⟨2#u8, b⟩) := by
  unfold dns_message.Caa.byte; dsimp only; split
  · rename_i h; exact absurd h (by decide)
  · rfl
  · rename_i h; exact absurd h (by decide)
  · rename_i _ h _; exact absurd rfl h

theorem caa_byte_2 (lf b : U8) :
    dns_message.Caa.byte ⟨2#u8, lf⟩ b = (do
      let okb ← dns_message.ascii_alphanumeric b
      if okb then
        let i ← lift (core.num.U8.saturating_sub lf 1#u8)
        if i = 0#u8 then ok (.Ok (), ⟨3#u8, i⟩) else ok (.Ok (), ⟨2#u8, i⟩)
      else ok (.Err .Rdata, ⟨2#u8, lf⟩)) := by
  unfold dns_message.Caa.byte; dsimp only; split
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rfl
  · rename_i _ _ h; exact absurd rfl h

theorem caa_byte_3 (ca : dns_message.Caa) (h3 : ca.head = 3#u8) (b : U8) :
    dns_message.Caa.byte ca b = ok (.Ok (), ca) := by
  unfold dns_message.Caa.byte; rw [h3]; split
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rfl

/-- A `TailRule` skip matches `tstep` when skipping `sk < rl` bytes on `l` (of length `sk`)
leaves `.Ok tr_skip` identical to `List.foldlM DnsTail.tstep (.Ok tr) l`. -/
theorem tail_skip_matches (tr : dns_message.TailRule) (rl : Usize)
    (hrl : dns_message.TailRule.run_length tr = ok rl) (hrl0 : 0 < rl.val) :
    ∀ (l : List U8) (sk : Usize), l.length = sk.val → sk.val < rl.val →
      ∃ tr', dns_message.TailRule.skip tr sk = ok tr' ∧
        List.foldlM DnsTail.tstep (.Ok tr) l = ok (.Ok tr') := by
  intro l sk hlen hlt
  cases tr with
  | Fixed k =>
    by_cases hk0 : k = 0#u8
    · subst hk0; simp [dns_message.TailRule.run_length] at hrl; subst hrl
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
      exact ⟨.Fixed 0#u8, by simp [dns_message.TailRule.skip, lift, hss0], rfl⟩
    · simp [dns_message.TailRule.run_length, hk0] at hrl; subst hrl
      have hskk : sk.val < k.val := by rw [u8_to_usize_val] at hlt; exact hlt
      refine ⟨.Fixed (core.num.U8.saturating_sub k (UScalar.cast .U8 sk)),
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hfix : ∀ (xs : List U8) (k0 : U8) (sk0 : Usize), xs.length = sk0.val → sk0.val < k0.val →
          List.foldlM DnsTail.tstep (.Ok (.Fixed k0)) xs =
            ok (.Ok (.Fixed (core.num.U8.saturating_sub k0 (UScalar.cast .U8 sk0)))) := by
        intro xs
        induction xs with
        | nil =>
          intro k0 sk0 h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          show ok (core.result.Result.Ok (dns_message.TailRule.Fixed k0)) =
            ok (core.result.Result.Ok (dns_message.TailRule.Fixed _))
          congr 3; apply UScalar.eq_of_val_eq
          rw [DnsName.u8_sat_sub_val]; simp
        | cons x xs ih =>
          intro k0 sk0 hl0 hlt0
          have hk0255 : k0.val < 256 := by scalar_tac
          have hknz : k0 ≠ 0#u8 := fun h => by rw [h] at hlt0; simp at hlt0
          obtain ⟨k', hk', hk'v⟩ := Library.ok_of_spec (U8.sub_spec (x := k0) (y := 1#u8) (by simp at hlt0 ⊢; omega))
          have hstep : dns_message.TailRule.byte (.Fixed k0) x = ok (.Ok (), .Fixed k') := by
            simp [dns_message.TailRule.byte, hknz, hk']
          rw [DnsTail.fold_step _ _ x xs hstep]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          rw [ih k' sk' (by simp at hl0 hsk'v ⊢; omega) (by rw [hk'v.1, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsName.u8_sat_sub_val, u8_cast_val sk0 (by omega),
            u8_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hk'v.1, hsk'v, show (1#u8 : U8).val = 1 from rfl, show (1#usize : Usize).val = 1 from rfl]
          omega
      exact hfix l k sk hlen hskk
  | Rest =>
    refine ⟨.Rest, rfl, ?_⟩
    clear hlen hlt hrl hrl0
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [DnsTail.fold_step _ _ x xs rfl]; exact ih
  | Bitmaps bm =>
    by_cases h2 : bm.head = 2#u8 ∧ bm.left ≠ 0#u8
    · obtain ⟨hh2, hlnz⟩ := h2
      have hrl' : rl = UScalar.cast .Usize bm.left := by
        have : dns_message.TailRule.run_length (.Bitmaps bm) = ok (UScalar.cast .Usize bm.left) := by
          simp only [dns_message.TailRule.run_length, hh2]
          change (if bm.left != 0#u8 then ok (UScalar.cast .Usize bm.left) else ok 1#usize) = _
          simp [hlnz]
        rw [this, ok.injEq] at hrl; exact hrl.symm
      subst hrl'
      have hskl : sk.val < bm.left.val := by rw [u8_to_usize_val] at hlt; exact hlt
      refine ⟨.Bitmaps { bm with left := core.num.U8.saturating_sub bm.left (UScalar.cast .U8 sk) },
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hbm : ∀ (xs : List U8) (bm0 : dns_message.Bitmaps) (sk0 : Usize),
          bm0.head = 2#u8 → xs.length = sk0.val → sk0.val < bm0.left.val →
          List.foldlM DnsTail.tstep (.Ok (.Bitmaps bm0)) xs =
            ok (.Ok (.Bitmaps { bm0 with left := core.num.U8.saturating_sub bm0.left (UScalar.cast .U8 sk0) })) := by
        intro xs
        induction xs with
        | nil =>
          intro bm0 sk0 _ h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          have heq : core.num.U8.saturating_sub bm0.left (UScalar.cast .U8 0#usize) = bm0.left := by
            apply UScalar.eq_of_val_eq; rw [DnsName.u8_sat_sub_val]; simp
          rw [heq]; cases bm0; rfl
        | cons x xs ih =>
          intro bm0 sk0 hh0 hl0 hlt0
          have hl255 : bm0.left.val < 256 := by scalar_tac
          have hgt1 : ¬ bm0.left.val ≤ 1 := by simp at hl0; omega
          have hb := DnsTail.bitmaps_byte_eq bm0 x
          rw [ite_eq_right (by rw [hh0]; decide), ite_eq_right (by rw [hh0]; decide),
            ite_eq_right hgt1] at hb
          rw [List.foldlM_cons, DnsTail.tstep_bm _ _ _ _ hb, bind_tc_ok]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          have hsub : (core.num.U8.saturating_sub bm0.left 1#u8).val = bm0.left.val - 1 := by
            rw [DnsName.u8_sat_sub_val]; rfl
          rw [ih { bm0 with left := core.num.U8.saturating_sub bm0.left 1#u8 } sk' hh0
            (by simp at hl0 hsk'v ⊢; omega) (by simp only [hsub, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; congr 1; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsName.u8_sat_sub_val, u8_cast_val sk0 (by omega),
            u8_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hsub, hsk'v, show (1#usize : Usize).val = 1 from rfl]; omega
      exact hbm l bm sk hh2 hlen hskl
    · have hrl1 : rl = 1#usize := by
        simp only [dns_message.TailRule.run_length] at hrl
        split at hrl
        · rename_i hh2
          by_cases hlnz : bm.left = 0#u8
          · simp [hlnz] at hrl; exact hrl.symm
          · exact absurd ⟨hh2, hlnz⟩ h2
        · simp at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      refine ⟨.Bitmaps bm, ?_, rfl⟩
      have heq : core.num.U8.saturating_sub bm.left (UScalar.cast .U8 0#usize) = bm.left := by
        apply UScalar.eq_of_val_eq; rw [DnsName.u8_sat_sub_val]; simp
      simp [dns_message.TailRule.skip, lift, heq]
  | SvcParams sp =>
    by_cases h4 : sp.head = 4#u8 ∧ sp.left ≠ 0#u16
    · obtain ⟨hh4, hlnz⟩ := h4
      have hrl' : rl = UScalar.cast .Usize sp.left := by
        have : dns_message.TailRule.run_length (.SvcParams sp) = ok (UScalar.cast .Usize sp.left) := by
          simp only [dns_message.TailRule.run_length, hh4]
          change (if sp.left != 0#u16 then ok (UScalar.cast .Usize sp.left) else ok 1#usize) = _
          simp [hlnz]
        rw [this, ok.injEq] at hrl; exact hrl.symm
      subst hrl'
      have hskl : sk.val < sp.left.val := by rw [u16_to_usize_val] at hlt; exact hlt
      refine ⟨.SvcParams { sp with left := core.num.U16.saturating_sub sp.left (UScalar.cast .U16 sk) },
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hsp : ∀ (xs : List U8) (sp0 : dns_message.SvcParams) (sk0 : Usize),
          sp0.head = 4#u8 → xs.length = sk0.val → sk0.val < sp0.left.val →
          List.foldlM DnsTail.tstep (.Ok (.SvcParams sp0)) xs =
            ok (.Ok (.SvcParams { sp0 with left := core.num.U16.saturating_sub sp0.left (UScalar.cast .U16 sk0) })) := by
        intro xs
        induction xs with
        | nil =>
          intro sp0 sk0 _ h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          have heq : core.num.U16.saturating_sub sp0.left (UScalar.cast .U16 0#usize) = sp0.left := by
            apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
          rw [heq]; cases sp0; rfl
        | cons x xs ih =>
          intro sp0 sk0 hh0 hl0 hlt0
          have hl65 : sp0.left.val < 65536 := by scalar_tac
          have hsub : (core.num.U16.saturating_sub sp0.left 1#u16).val = sp0.left.val - 1 := by
            rw [DnsTail.u16_sat_sub_val]; rfl
          have hsubnz : core.num.U16.saturating_sub sp0.left 1#u16 ≠ 0#u16 := fun h => by
            have := congrArg UScalar.val h; rw [hsub] at this; simp at this hl0; omega
          have hb := DnsTail.svc_byte_eq sp0 x
          rw [ite_eq_right (by rw [hh0]; decide), ite_eq_right (by rw [hh0]; decide),
            ite_eq_right (by rw [hh0]; decide), ite_eq_right (by rw [hh0]; decide),
            ite_eq_right hsubnz] at hb
          rw [List.foldlM_cons, DnsTail.tstep_svc _ _ _ _ hb, bind_tc_ok]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          rw [ih { sp0 with left := core.num.U16.saturating_sub sp0.left 1#u16 } sk' hh0
            (by simp at hl0 hsk'v ⊢; omega) (by simp only [hsub, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; congr 1; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsTail.u16_sat_sub_val, u16_cast_val sk0 (by omega),
            u16_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hsub, hsk'v, show (1#usize : Usize).val = 1 from rfl]; omega
      exact hsp l sp sk hh4 hlen hskl
    · have hrl1 : rl = 1#usize := by
        simp only [dns_message.TailRule.run_length] at hrl
        split at hrl
        · rename_i hh4
          by_cases hlnz : sp.left = 0#u16
          · simp [hlnz] at hrl; exact hrl.symm
          · exact absurd ⟨hh4, hlnz⟩ h4
        · simp at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      refine ⟨.SvcParams sp, ?_, rfl⟩
      have heq : core.num.U16.saturating_sub sp.left (UScalar.cast .U16 0#usize) = sp.left := by
        apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
      simp [dns_message.TailRule.skip, lift, heq]
  | Tsig ts =>
    by_cases hmo : (ts.part = .Mac ∨ ts.part = .Other) ∧ ts.left ≠ 0#u16
    · obtain ⟨hpt, hlnz⟩ := hmo
      have hrl' : rl = UScalar.cast .Usize ts.left := by
        rcases hpt with hp | hp <;> (simp [dns_message.TailRule.run_length, hp, hlnz] at hrl; exact hrl.symm)
      subst hrl'
      have hskl : sk.val < ts.left.val := by rw [u16_to_usize_val] at hlt; exact hlt
      refine ⟨.Tsig { ts with left := core.num.U16.saturating_sub ts.left (UScalar.cast .U16 sk) },
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hts : ∀ (xs : List U8) (ts0 : dns_message.Tsig) (sk0 : Usize),
          (ts0.part = .Mac ∨ ts0.part = .Other) → xs.length = sk0.val → sk0.val < ts0.left.val →
          List.foldlM DnsTail.tstep (.Ok (.Tsig ts0)) xs =
            ok (.Ok (.Tsig { ts0 with left := core.num.U16.saturating_sub ts0.left (UScalar.cast .U16 sk0) })) := by
        intro xs
        induction xs with
        | nil =>
          intro ts0 sk0 _ h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          have heq : core.num.U16.saturating_sub ts0.left (UScalar.cast .U16 0#usize) = ts0.left := by
            apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
          rw [heq]; cases ts0; rfl
        | cons x xs ih =>
          intro ts0 sk0 hp0 hl0 hlt0
          have hl65 : ts0.left.val < 65536 := by scalar_tac
          have hsub : (core.num.U16.saturating_sub ts0.left 1#u16).val = ts0.left.val - 1 := by
            rw [DnsTail.u16_sat_sub_val]; rfl
          have hsubnz : core.num.U16.saturating_sub ts0.left 1#u16 ≠ 0#u16 := fun h => by
            have := congrArg UScalar.val h; rw [hsub] at this; simp at this hl0; omega
          have hb : dns_message.TailRule.byte (.Tsig ts0) x =
              ok (.Ok (), .Tsig { ts0 with left := core.num.U16.saturating_sub ts0.left 1#u16 }) := by
            rcases hp0 with hp | hp <;>
              simp [dns_message.TailRule.byte, dns_message.Tsig.byte, hp, lift, hsubnz]
          rw [DnsTail.fold_step _ _ x xs hb]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          rw [ih { ts0 with left := core.num.U16.saturating_sub ts0.left 1#u16 } sk' hp0
            (by simp at hl0 hsk'v ⊢; omega) (by simp only [hsub, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; congr 1; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsTail.u16_sat_sub_val, u16_cast_val sk0 (by omega),
            u16_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hsub, hsk'v, show (1#usize : Usize).val = 1 from rfl]; omega
      exact hts l ts sk hpt hlen hskl
    · have hrl1 : rl = 1#usize := by
        cases hp : ts.part with
        | Head | Trailer | Done => simp [dns_message.TailRule.run_length, hp] at hrl; exact hrl.symm
        | Mac =>
          have hz : ts.left = 0#u16 := by by_contra hn; exact hmo ⟨Or.inl hp, hn⟩
          simp [dns_message.TailRule.run_length, hp, hz] at hrl; exact hrl.symm
        | Other =>
          have hz : ts.left = 0#u16 := by by_contra hn; exact hmo ⟨Or.inr hp, hn⟩
          simp [dns_message.TailRule.run_length, hp, hz] at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      refine ⟨.Tsig ts, ?_, rfl⟩
      have heq : core.num.U16.saturating_sub ts.left (UScalar.cast .U16 0#usize) = ts.left := by
        apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
      simp [dns_message.TailRule.skip, lift, heq]
  | Nxt nx =>
    simp [dns_message.TailRule.run_length] at hrl; subst hrl
    have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
    have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
    subst h0; subst hln
    exact ⟨.Nxt nx, rfl, rfl⟩
  | Caa ca =>
    by_cases h3 : ca.head = 3#u8
    · refine ⟨.Caa ca, rfl, ?_⟩
      clear hlen hlt hrl hrl0
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hb : dns_message.TailRule.byte (.Caa ca) x = ok (.Ok (), .Caa ca) := by
          simp [dns_message.TailRule.byte, caa_byte_3 ca h3]
        rw [DnsTail.fold_step _ _ x xs hb]; exact ih
    · have hrl1 : rl = 1#usize := by
        simp only [dns_message.TailRule.run_length] at hrl
        split at hrl
        · rename_i hh3; exact absurd hh3 h3
        · simp at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      exact ⟨.Caa ca, rfl, rfl⟩

theorem tail_run_length_pos (tr : dns_message.TailRule) :
    ∃ rl : Usize, dns_message.TailRule.run_length tr = ok rl ∧ 0 < rl.val := by
  cases tr with
  | Fixed k =>
    by_cases h : k = 0#u8
    · exact ⟨1#usize, by simp [dns_message.TailRule.run_length, h], by decide⟩
    · refine ⟨UScalar.cast .Usize k, by simp [dns_message.TailRule.run_length, h], ?_⟩
      rw [u8_to_usize_val]
      rcases Nat.eq_zero_or_pos k.val with hz | hp
      · exact absurd (UScalar.eq_of_val_eq (by simpa using hz)) h
      · exact hp
  | Rest => exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
  | Bitmaps bm =>
    by_cases h : bm.head = 2#u8 ∧ bm.left ≠ 0#u8
    · refine ⟨UScalar.cast .Usize bm.left, ?_, ?_⟩
      · simp only [dns_message.TailRule.run_length, h.1]
        change (if bm.left != 0#u8 then ok (UScalar.cast .Usize bm.left) else ok 1#usize) = _
        simp [h.2]
      · rw [u8_to_usize_val]
        rcases Nat.eq_zero_or_pos bm.left.val with hz | hp
        · exact absurd (UScalar.eq_of_val_eq (by simpa using hz)) h.2
        · exact hp
    · refine ⟨1#usize, ?_, by decide⟩
      simp only [dns_message.TailRule.run_length]
      split
      · rename_i hh2
        have hz : bm.left = 0#u8 := by by_contra hn; exact h ⟨hh2, hn⟩
        simp [hz]
      · rfl
  | SvcParams sp =>
    by_cases h : sp.head = 4#u8 ∧ sp.left ≠ 0#u16
    · refine ⟨UScalar.cast .Usize sp.left, ?_, ?_⟩
      · simp only [dns_message.TailRule.run_length, h.1]
        change (if sp.left != 0#u16 then ok (UScalar.cast .Usize sp.left) else ok 1#usize) = _
        simp [h.2]
      · rw [u16_to_usize_val]
        rcases Nat.eq_zero_or_pos sp.left.val with hz | hp
        · exact absurd (UScalar.eq_of_val_eq (by simpa using hz)) h.2
        · exact hp
    · refine ⟨1#usize, ?_, by decide⟩
      simp only [dns_message.TailRule.run_length]
      split
      · rename_i hh4
        have hz : sp.left = 0#u16 := by by_contra hn; exact h ⟨hh4, hn⟩
        simp [hz]
      · rfl
  | Tsig ts =>
    cases hp : ts.part with
    | Head | Trailer | Done => exact ⟨1#usize, by simp [dns_message.TailRule.run_length, hp], by decide⟩
    | Mac | Other =>
      by_cases hz : ts.left = 0#u16
      · exact ⟨1#usize, by simp [dns_message.TailRule.run_length, hp, hz], by decide⟩
      · refine ⟨UScalar.cast .Usize ts.left, by simp [dns_message.TailRule.run_length, hp, hz], ?_⟩
        rw [u16_to_usize_val]
        rcases Nat.eq_zero_or_pos ts.left.val with h0 | hpos
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hz
        · exact hpos
  | Nxt _ => exact ⟨1#usize, rfl, by decide⟩
  | Caa ca =>
    by_cases h : ca.head = 3#u8
    · refine ⟨core.num.Usize.MAX, ?_, by simp [core.num.Usize.MAX]; scalar_tac⟩
      simp only [dns_message.TailRule.run_length, h]; rfl
    · refine ⟨1#usize, ?_, by decide⟩
      simp only [dns_message.TailRule.run_length]
      split
      · rename_i hh3; exact absurd hh3 h
      · rfl

theorem tail_finish_ok (tr : dns_message.TailRule) :
    ∃ fr, dns_message.TailRule.finish tr = ok fr := by
  have hwhole : ∀ b : Bool, ∃ fr, dns_message.whole b = ok fr := fun b => by cases b <;> exact ⟨_, rfl⟩
  have hnxt : ∀ nx : dns_message.Nxt, ∃ b, dns_message.Nxt.whole nx = ok b := by
    intro nx
    unfold dns_message.Nxt.whole
    split
    · split
      · exact ⟨_, rfl⟩
      · split
        · split
          · split
            · obtain ⟨z, hz, -⟩ := Library.ok_of_spec
                (U8.ShiftRight_IScalar_spec nx.fourth 1#i32 (by decide) (by decide))
              simp only [hz, bind_ok, lift]; exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  cases tr with
  | Fixed k => exact hwhole _
  | Rest => exact ⟨_, rfl⟩
  | Bitmaps bm =>
    simp only [dns_message.TailRule.finish, dns_message.Bitmaps.whole]
    split <;> (simp only [bind_ok]; exact hwhole _)
  | SvcParams sp => exact hwhole _
  | Tsig ts =>
    simp only [dns_message.TailRule.finish]
    cases ts.part <;> (simp only [bind_ok]; exact hwhole _)
  | Nxt nx =>
    obtain ⟨b, hb⟩ := hnxt nx
    simp only [dns_message.TailRule.finish, hb, bind_ok]
    exact hwhole b
  | Caa ca => exact hwhole _

/-- **Unified `TailRule` loop theorem!** Running `ReadMessage::run` from
`DataRule::Names 0 0 tr sc` over `y` produces the exact same acceptance result as
folding `y` through `DnsTail.tstep` (byte-by-byte `TailRule::byte`) and checking `DnsTail.Accepts`! -/
theorem loop_tail_fold (bytes : Slice U8) (rest : List U8) :
    ∀ (n : Nat) (m : RM) (taken : Usize) (y : List U8) (tr : dns_message.TailRule)
      (sc : dns_message.NameScan) (fin : core.result.Result dns_message.TailRule dns_message.Error),
      y.length = n → 0 < y.length →
      bytes.val.drop taken.val = y ++ rest →
      m.stage = .Data → m.out = none → m.data = .Names 0#u8 0#u8 tr sc →
      m.record.data.end.val = m.offset.val + y.length →
      m.offset.val + y.length + 1 ≤ Usize.max →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      List.foldlM DnsTail.tstep (.Ok tr) y = ok fin →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' y t taken (DnsTail.Accepts fin) m.lengths := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m taken y tr sc fin hn hy hdrop hs ho hd hE hmax hs1 hs3 hcnt hfold
    obtain ⟨rl, hrl, hrl0⟩ := tail_run_length_pos tr
    let cnt := min rl.val y.length
    have hcnt0 : 0 < cnt := by simp only [cnt]; omega
    have hcnty : cnt ≤ y.length := by simp only [cnt]; omega
    have hsplit : y = y.take (cnt - 1) ++ (y[cnt - 1]'(by omega)) :: y.drop cnt := by
      have h1 := List.take_append_drop (cnt - 1) y
      have h2 := List.drop_eq_getElem_cons (l := y) (i := cnt - 1) (by omega)
      rw [h2, show cnt - 1 + 1 = cnt by omega] at h1
      exact h1.symm
    rw [hsplit, List.foldlM_append] at hfold
    obtain ⟨sk0, hsk0v⟩ : ∃ sk0 : Usize, sk0.val = cnt - 1 :=
      ⟨mkUsize (cnt - 1), mkUsize_val _ (by omega)⟩
    obtain ⟨tr1, hsk1, hfold1⟩ := tail_skip_matches tr rl hrl hrl0 (y.take (cnt - 1)) sk0
      (by simp; omega) (by rw [hsk0v]; simp only [cnt]; omega)
    rw [hfold1, bind_tc_ok, List.foldlM_cons] at hfold
    obtain ⟨st2, hstep2, hrest⟩ := DnsNameRun.bind_ok_inv hfold
    unfold DnsTail.tstep at hstep2
    obtain ⟨⟨rb, tr2⟩, htb, hst2⟩ := DnsNameRun.bind_ok_inv hstep2
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    have hsk_all : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip (.Names 0#u8 0#u8 tr sc) sk = ok (.Names 0#u8 0#u8 tr1 sc) := by
      intro sk hsk
      have : sk = sk0 := UScalar.eq_of_val_eq (by rw [hsk, hsk0v])
      rw [this]; simp [dns_message.DataRule.skip, hsk1]
    rcases rb with u | e
    · change ok (.Ok tr2) = ok st2 at hst2; rw [ok.injEq] at hst2; subst hst2
      have hpb : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 tr1 sc) (y[cnt - 1]'(by omega)) i30 =
          ok (.Ok (), .Names 0#u8 0#u8 tr2 sc) := by
        simp [dns_message.DataRule.plain_byte, htb, Library.result_branch_ok]
      have hb := data_byte_of_plain _ _ _ i30 m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
      by_cases hlast : cnt < y.length
      · obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc }
          (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 tr2 sc) hs ho (by simp only; rw [hi30]; omega) hb).2.1
          (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
        simp only at hvv
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Names 0#u8 0#u8 tr1 sc) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl)
          (by rw [hd]; exact hrl) hrl0 (by rw [hd]; exact hsk_all)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30])
            rw [this]; exact hm1)
        obtain ⟨tf, mf, hloop, hout⟩ := ih (y.length - cnt) (by omega)
          { m with offset := v, data := .Names 0#u8 0#u8 tr2 sc } t1 (y.drop cnt) tr2 sc fin
          (by simp) (by simp; omega)
          (by rw [ht1, ← List.drop_drop, hdrop, List.drop_append_of_le_length hcnty])
          hs ho rfl (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) hs1 hs3 hcnt hrest
        refine ⟨tf, mf, by rw [hstep, hloop], ?_, hout.2⟩
        intro hacc; obtain ⟨htf, hcomp⟩ := hout.1 hacc
        exact ⟨by simp at htf ⊢; omega, hcomp⟩
      · have hcy : cnt = y.length := by omega
        rw [hcy, List.drop_length, List.foldlM_nil] at hrest
        simp only [pure, ok.injEq] at hrest; subst hrest
        obtain ⟨fr, hfr⟩ := tail_finish_ok tr2
        have hfin : dns_message.DataRule.finish (.Names 0#u8 0#u8 tr2 sc) = ok fr := by
          simp [dns_message.DataRule.finish, hfr]
        obtain ⟨m1, hm1, hok1, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc }
          (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 tr2 sc) hs ho (by simp only; rw [hi30]; omega) hb).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30, hcy]; omega) hs1 hs3 hcnt fr hfin
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Names 0#u8 0#u8 tr1 sc) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl)
          (by rw [hd]; exact hrl) hrl0 (by rw [hd]; exact hsk_all)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30])
            rw [this]; exact hm1)
        rcases fr with u | e
        · have hcomp := hok1 rfl
          obtain ⟨_, hout1⟩ := hcomp.out_eq
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            (fun _ => ⟨by rw [ht1, show min rl.val y.length = y.length from hcy], hcomp⟩),
            fun hno => absurd ⟨tr2, rfl, hfr⟩ hno⟩
        · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 e rfl
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            (fun hacc => by obtain ⟨t, ht, htf⟩ := hacc; cases ht; rw [hfr, ok.injEq] at htf; cases htf),
            fun _ => ⟨e, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩
    · change ok (.Err e) = ok st2 at hst2; rw [ok.injEq] at hst2; subst hst2
      rw [DnsTail.fold_err, ok.injEq] at hrest; subst hrest
      have hpb : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 tr1 sc) (y[cnt - 1]'(by omega)) i30 =
          ok (.Err e, .Names 0#u8 0#u8 tr2 sc) := by
        simp [dns_message.DataRule.plain_byte, htb, Library.result_branch_err, Library.result_residual_same]
      have hb := data_byte_of_plain _ _ _ i30 m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
      obtain ⟨mErr, hrb, hErrP⟩ : ∃ mErr : RM,
          rbyte { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc } (y[cnt - 1]'(by omega)) = ok mErr ∧
          (mErr.out = some (.Err e) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
            mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
        ⟨_, (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc }
            (y[cnt - 1]'(by omega)) (.Failed e) hs ho (by simp only; rw [hi30]; omega) hb).1 e rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names 0#u8 0#u8 tr1 sc) mErr hs ho hdrop hy hE hmax (by rw [hd]; rfl)
        (by rw [hd]; exact hrl) hrl0 (by rw [hd]; exact hsk_all)
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30])
          rw [this]; exact hrb)
      refine ⟨t1, mErr, by rw [hstep, DnsData.loop_out mErr bytes t1 _ hErrP.1],
        fun hacc => absurd hacc (DnsTail.not_accepts_err e),
        fun _ => ⟨e, hErrP⟩⟩

/-! ## Concrete `TailRule` fold specs for TSIG, NXT, CAA -/

/-- TSIG tail fold matches RFC 8945 4.2 (`decodeExtension` for `.tsig`). -/
theorem tsig_fold_spec (x : List U8) :
    ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, 0#u8, 0#u16⟩)) x = ok fin ∧
      (DnsTail.Accepts fin ↔
        10 ≤ x.length ∧ 10 + Dns.be16 wire(x) 8 + 6 ≤ x.length ∧
        10 + Dns.be16 wire(x) 8 + 6 + Dns.be16 wire(x) (10 + Dns.be16 wire(x) 8 + 4) = x.length) := by
  have hdone_err : ∀ (b : U8) (l : List U8) (hv : U8) (lf : U16),
      List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Done, hv, lf⟩)) (b :: l) = ok (.Err .Rdata) := by
    intro b l hv lf
    exact DnsTail.fold_refuse (.Tsig ⟨.Done, hv, lf⟩) (.Tsig ⟨.Done, hv, lf⟩) b l .Rdata
      (by simp [dns_message.TailRule.byte, dns_message.Tsig.byte])
  have haccept_tsig : ∀ (ts : dns_message.Tsig),
      DnsTail.Accepts (.Ok (.Tsig ts)) ↔ ts.part = .Done := by
    intro ts; constructor
    · rintro ⟨t, ht, hf⟩; cases ht
      cases hp : ts.part <;> simp [dns_message.TailRule.finish, dns_message.whole, hp] at hf ⊢
    · intro hp; exact ⟨_, rfl, by simp [dns_message.TailRule.finish, dns_message.whole, hp]⟩
  have hrun_mo : ∀ (pt nextPt : dns_message.TsigPart) (hpt : (pt = .Mac ∧ nextPt = .Trailer) ∨ (pt = .Other ∧ nextPt = .Done)),
      ∀ (l : List U8) (hv : U8) (lf : U16), 1 ≤ lf.val →
      if lf.val ≤ l.length then
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨pt, hv, lf⟩)) l =
          List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨nextPt, hv, 0#u16⟩)) (l.drop lf.val)
      else ∃ lf', List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨pt, hv, lf⟩)) l = ok (.Ok (.Tsig ⟨pt, hv, lf'⟩)) := by
    intro pt nextPt hpt l
    induction l with
    | nil => intro hv lf hl; rw [ite_eq_right (by simp; omega)]; exact ⟨lf, rfl⟩
    | cons a l ih =>
      intro hv lf hl
      have hsub : (core.num.U16.saturating_sub lf 1#u16).val = lf.val - 1 := by
        rw [DnsTail.u16_sat_sub_val]; rfl
      by_cases hl1 : lf.val ≤ 1
      · have hz : core.num.U16.saturating_sub lf 1#u16 = 0#u16 :=
          UScalar.eq_of_val_eq (by rw [hsub]; simp; omega)
        have hstep : dns_message.TailRule.byte (.Tsig ⟨pt, hv, lf⟩) a = ok (.Ok (), .Tsig ⟨nextPt, hv, 0#u16⟩) := by
          rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [dns_message.TailRule.byte, dns_message.Tsig.byte, lift, hz]
        rw [ite_eq_left (by simp; omega), DnsTail.fold_step _ _ a l hstep,
          show lf.val = 1 by omega, List.drop_succ_cons, List.drop_zero]
      · have hnz : core.num.U16.saturating_sub lf 1#u16 ≠ 0#u16 := fun h => by
          have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
        have hstep : dns_message.TailRule.byte (.Tsig ⟨pt, hv, lf⟩) a =
            ok (.Ok (), .Tsig ⟨pt, hv, core.num.U16.saturating_sub lf 1#u16⟩) := by
          rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [dns_message.TailRule.byte, dns_message.Tsig.byte, lift, hnz]
        rw [DnsTail.fold_step _ _ a l hstep]
        have hih := ih hv (core.num.U16.saturating_sub lf 1#u16) (by omega)
        simp only [hsub] at hih
        by_cases hfit : lf.val ≤ (a :: l).length
        · rw [ite_eq_left hfit]; rw [ite_eq_left (by simp at hfit ⊢; omega)] at hih
          rw [show lf.val = (lf.val - 1) + 1 by omega, List.drop_succ_cons, hih]
        · rw [ite_eq_right hfit]; rw [ite_eq_right (by simp at hfit ⊢; omega)] at hih
          exact hih
  have hhead_step : ∀ (k : Nat) (l : List U8) (hv : U8) (lf : U16), hv.val + k ≤ 8 → l.length = k →
      ∃ hv' : U8, hv'.val = hv.val + k ∧
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, hv, lf⟩)) l = ok (.Ok (.Tsig ⟨.Head, hv', lf⟩)) := by
    intro k; induction k with
    | zero => intro l hv lf _ hl; cases l with | nil => exact ⟨hv, rfl, rfl⟩ | cons _ _ => simp at hl
    | succ k ih =>
      intro l hv lf hle hl
      cases l with | nil => simp at hl | cons a l =>
      obtain ⟨hv1, hhv1, hhv1v⟩ := Library.ok_of_spec (U8.add_spec (x := hv) (y := 1#u8) (by
        simp [U8.max_eq]; omega))
      have hne9 : hv1 ≠ 9#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hne10 : hv1 ≠ 10#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hstep : dns_message.TailRule.byte (.Tsig ⟨.Head, hv, lf⟩) a = ok (.Ok (), .Tsig ⟨.Head, hv1, lf⟩) := by
        simp [dns_message.TailRule.byte, dns_message.Tsig.byte, hhv1, hne9, hne10]
      rw [DnsTail.fold_step _ _ a l hstep]
      obtain ⟨hv', hhv', hf⟩ := ih l hv1 lf (by simp at hhv1v; omega) (by simp at hl; omega)
      exact ⟨hv', by simp at hhv1v; omega, hf⟩
  have htr_step : ∀ (k : Nat) (l : List U8) (hv : U8) (lf : U16), hv.val + k ≤ 4 → l.length = k →
      ∃ hv' : U8, hv'.val = hv.val + k ∧
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Trailer, hv, lf⟩)) l = ok (.Ok (.Tsig ⟨.Trailer, hv', lf⟩)) := by
    intro k; induction k with
    | zero => intro l hv lf _ hl; cases l with | nil => exact ⟨hv, rfl, rfl⟩ | cons _ _ => simp at hl
    | succ k ih =>
      intro l hv lf hle hl
      cases l with | nil => simp at hl | cons a l =>
      obtain ⟨hv1, hhv1, hhv1v⟩ := Library.ok_of_spec (U8.add_spec (x := hv) (y := 1#u8) (by
        simp [U8.max_eq]; omega))
      have hne5 : hv1 ≠ 5#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hne6 : hv1 ≠ 6#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hstep : dns_message.TailRule.byte (.Tsig ⟨.Trailer, hv, lf⟩) a = ok (.Ok (), .Tsig ⟨.Trailer, hv1, lf⟩) := by
        simp [dns_message.TailRule.byte, dns_message.Tsig.byte, hhv1, hne5, hne6]
      rw [DnsTail.fold_step _ _ a l hstep]
      obtain ⟨hv', hhv', hf⟩ := ih l hv1 lf (by simp at hhv1v; omega) (by simp at hl; omega)
      exact ⟨hv', by simp at hhv1v; omega, hf⟩
  by_cases h10 : 10 ≤ x.length
  · have hxsplit : x = x.take 8 ++ x[8]! :: x[9]! :: x.drop 10 := by
      have h1 := List.take_append_drop 8 x
      have h2 := DnsTail.get_cons x 8 (by omega)
      have h3 := DnsTail.get_cons x 9 (by omega)
      rw [h2, h3] at h1; exact h1.symm
    obtain ⟨hv8, hhv8, hf8⟩ := hhead_step 8 (x.take 8) 0#u8 0#u16 (by decide) (by simp; omega)
    have hhv8e : hv8 = 8#u8 := UScalar.eq_of_val_eq (by simpa using hhv8)
    subst hhv8e
    obtain ⟨z, hz, hzv⟩ := u8_shift8 x[8]!
    have hs8 : dns_message.TailRule.byte (.Tsig ⟨.Head, 8#u8, 0#u16⟩) x[8]! =
        ok (.Ok (), .Tsig ⟨.Head, 9#u8, z⟩) := by
      have h89 : (8#u8 : U8) + 1#u8 = ok 9#u8 := u8_add_ok 8#u8 1#u8 9#u8 rfl
      simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h89, bind_ok, ↓reduceIte, lift, hz]; rfl
    let mlen := z ||| core.convert.num.FromU16U8.from x[9]!
    have hmlenv : mlen.val = Dns.be16 wire(x) 8 := by
      rw [DnsTail.or_low z _ _ hzv, DnsFraming.be16_at x 8 (by omega)]
    have hs9 : dns_message.TailRule.byte (.Tsig ⟨.Head, 9#u8, z⟩) x[9]! =
        ok (.Ok (), .Tsig ⟨if mlen = 0#u16 then .Trailer else .Mac, 0#u8, mlen⟩) := by
      have h910 : (9#u8 : U8) + 1#u8 = ok 10#u8 := u8_add_ok 9#u8 1#u8 10#u8 rfl
      have hne : (10#u8 : U8) ≠ 9#u8 := by decide
      by_cases hz0 : mlen = 0#u16 <;>
        (simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h910, hne, ↓reduceIte,
          lift, bind_ok, show z ||| core.convert.num.FromU16U8.from x[9]! = mlen from rfl, hz0]; rfl)
    have hpre : List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, 0#u8, 0#u16⟩)) x =
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨if mlen = 0#u16 then .Trailer else .Mac, 0#u8, mlen⟩))
          (x.drop 10) := by
      conv_lhs => rw [hxsplit]
      rw [List.foldlM_append, hf8, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs8,
        DnsTail.fold_step _ _ _ _ hs9]
    -- Continue past MAC to Trailer.
    have hafterMac : ∀ (rest : List U8), rest = x.drop (10 + mlen.val) →
        ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Trailer, 0#u8, 0#u16⟩)) rest = ok fin ∧
          (DnsTail.Accepts fin ↔
            10 + mlen.val + 6 ≤ x.length ∧
            10 + mlen.val + 6 + Dns.be16 wire(x) (10 + mlen.val + 4) = x.length) := by
      intro rest hrest; subst hrest
      by_cases h6 : 10 + mlen.val + 6 ≤ x.length
      · have htsplit : x.drop (10 + mlen.val) = (x.drop (10 + mlen.val)).take 4 ++
            x[10 + mlen.val + 4]! :: x[10 + mlen.val + 5]! :: x.drop (10 + mlen.val + 6) := by
          have h1 := List.take_append_drop 4 (x.drop (10 + mlen.val))
          rw [List.drop_drop, DnsTail.get_cons x (10 + mlen.val + 4) (by omega),
            DnsTail.get_cons x (10 + mlen.val + 5) (by omega)] at h1
          exact h1.symm
        obtain ⟨hv4, hhv4, hf4⟩ := htr_step 4 ((x.drop (10 + mlen.val)).take 4) 0#u8 0#u16
          (by decide) (by simp; omega)
        have hhv4e : hv4 = 4#u8 := UScalar.eq_of_val_eq (by simpa using hhv4)
        subst hhv4e
        obtain ⟨z2, hz2, hz2v⟩ := u8_shift8 x[10 + mlen.val + 4]!
        have hs4 : dns_message.TailRule.byte (.Tsig ⟨.Trailer, 4#u8, 0#u16⟩) x[10 + mlen.val + 4]! =
            ok (.Ok (), .Tsig ⟨.Trailer, 5#u8, z2⟩) := by
          have h45 : (4#u8 : U8) + 1#u8 = ok 5#u8 := u8_add_ok 4#u8 1#u8 5#u8 rfl
          simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h45, bind_ok, ↓reduceIte, lift, hz2]; rfl
        let olen := z2 ||| core.convert.num.FromU16U8.from x[10 + mlen.val + 5]!
        have holenv : olen.val = Dns.be16 wire(x) (10 + mlen.val + 4) := by
          rw [DnsTail.or_low z2 _ _ hz2v, DnsFraming.be16_at x (10 + mlen.val + 4) (by omega)]
        have hs5 : dns_message.TailRule.byte (.Tsig ⟨.Trailer, 5#u8, z2⟩) x[10 + mlen.val + 5]! =
            ok (.Ok (), .Tsig ⟨if olen = 0#u16 then .Done else .Other, 0#u8, olen⟩) := by
          have h56 : (5#u8 : U8) + 1#u8 = ok 6#u8 := u8_add_ok 5#u8 1#u8 6#u8 rfl
          have hne : (6#u8 : U8) ≠ 5#u8 := by decide
          by_cases hz0 : olen = 0#u16 <;>
            (simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h56, hne, ↓reduceIte,
              lift, bind_ok,
              show z2 ||| core.convert.num.FromU16U8.from x[10 + mlen.val + 5]! = olen from rfl, hz0]; rfl)
        have hpre2 : List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Trailer, 0#u8, 0#u16⟩)) (x.drop (10 + mlen.val)) =
            List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨if olen = 0#u16 then .Done else .Other, 0#u8, olen⟩))
              (x.drop (10 + mlen.val + 6)) := by
          conv_lhs => rw [htsplit]
          rw [List.foldlM_append, hf4, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs4,
            DnsTail.fold_step _ _ _ _ hs5]
        rw [hpre2]
        by_cases hoz : olen = 0#u16
        · simp only [hoz, ↓reduceIte]
          have hozv : olen.val = 0 := by rw [hoz]; rfl
          cases hrem : x.drop (10 + mlen.val + 6) with
          | nil =>
            refine ⟨_, rfl, ?_⟩
            rw [haccept_tsig]; simp [h6, ← holenv, hozv]
            have := congrArg List.length hrem; simp at this; omega
          | cons b bs =>
            refine ⟨_, hdone_err b bs _ _, ?_⟩
            simp only [DnsTail.not_accepts_err, false_iff, not_and]
            intro _
            have := congrArg List.length hrem; simp at this
            rw [← holenv, hozv]; omega
        · simp only [hoz, ↓reduceIte]
          have hopos : 1 ≤ olen.val := by
            rcases Nat.eq_zero_or_pos olen.val with h | h
            · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hoz
            · omega
          have hro := hrun_mo .Other .Done (Or.inr ⟨rfl, rfl⟩) (x.drop (10 + mlen.val + 6)) 0#u8 olen hopos
          by_cases hofit : olen.val ≤ (x.drop (10 + mlen.val + 6)).length
          · rw [ite_eq_left hofit] at hro
            rw [hro, List.drop_drop]
            cases hrem : x.drop (10 + mlen.val + 6 + olen.val) with
            | nil =>
              refine ⟨_, rfl, ?_⟩
              rw [haccept_tsig]; simp [h6, ← holenv]
              have := congrArg List.length hrem; simp at this hofit; omega
            | cons b bs =>
              refine ⟨_, hdone_err b bs _ _, ?_⟩
              simp only [DnsTail.not_accepts_err, false_iff, not_and]
              intro _; have := congrArg List.length hrem; simp at this; rw [← holenv]; omega
          · rw [ite_eq_right hofit] at hro
            obtain ⟨lf', hlf'⟩ := hro
            refine ⟨_, hlf', ?_⟩
            rw [haccept_tsig]; simp only [reduceCtorEq, false_iff, not_and]
            intro _; simp at hofit; rw [← holenv]; omega
      · -- Fewer than 6 bytes left for trailer
        by_cases h4 : (x.drop (10 + mlen.val)).length ≤ 4
        · obtain ⟨hv', -, hf⟩ := htr_step (x.drop (10 + mlen.val)).length (x.drop (10 + mlen.val)) 0#u8 0#u16
            (by simp only [show (0#u8 : U8).val = 0 from rfl]; omega) rfl
          refine ⟨_, hf, ?_⟩
          rw [haccept_tsig]; simp [h6]
        · have h5 : (x.drop (10 + mlen.val)).length = 5 := by simp at h4 ⊢; omega
          have htsplit : x.drop (10 + mlen.val) = (x.drop (10 + mlen.val)).take 4 ++ [x[10 + mlen.val + 4]!] := by
            have h1 := List.take_append_drop 4 (x.drop (10 + mlen.val))
            rw [List.drop_drop, DnsTail.get_cons x (10 + mlen.val + 4) (by simp at h5; omega)] at h1
            have hnil : x.drop (10 + mlen.val + 4 + 1) = [] := by simp; simp at h5; omega
            rw [hnil] at h1; exact h1.symm
          obtain ⟨hv4, hhv4, hf4⟩ := htr_step 4 ((x.drop (10 + mlen.val)).take 4) 0#u8 0#u16
            (by decide) (by rw [List.length_take, h5]; rfl)
          have hhv4e : hv4 = 4#u8 := UScalar.eq_of_val_eq (by simpa using hhv4)
          subst hhv4e
          obtain ⟨z2, hz2, -⟩ := u8_shift8 x[10 + mlen.val + 4]!
          have hs4 : dns_message.TailRule.byte (.Tsig ⟨.Trailer, 4#u8, 0#u16⟩) x[10 + mlen.val + 4]! =
              ok (.Ok (), .Tsig ⟨.Trailer, 5#u8, z2⟩) := by
            have h45 : (4#u8 : U8) + 1#u8 = ok 5#u8 := u8_add_ok 4#u8 1#u8 5#u8 rfl
            simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h45, bind_ok, ↓reduceIte, lift, hz2]; rfl
          refine ⟨_, by rw [htsplit, List.foldlM_append, hf4, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs4]; rfl, ?_⟩
          rw [haccept_tsig]; simp [h6]
    rw [hpre]
    by_cases hmz : mlen = 0#u16
    · simp only [hmz, ↓reduceIte]
      have hmv : mlen.val = 0 := by rw [hmz]; rfl
      obtain ⟨fin, hfin, hacc⟩ := hafterMac (x.drop 10) (by rw [hmv])
      refine ⟨fin, hfin, ?_⟩
      rw [hacc, hmlenv]; simp [h10]
    · simp only [hmz, ↓reduceIte]
      have hmpos : 1 ≤ mlen.val := by
        rcases Nat.eq_zero_or_pos mlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hmz
        · omega
      have hrm := hrun_mo .Mac .Trailer (Or.inl ⟨rfl, rfl⟩) (x.drop 10) 0#u8 mlen hmpos
      by_cases hmfit : mlen.val ≤ (x.drop 10).length
      · rw [ite_eq_left hmfit] at hrm
        rw [hrm, List.drop_drop]
        obtain ⟨fin, hfin, hacc⟩ := hafterMac (x.drop (10 + mlen.val)) rfl
        refine ⟨fin, hfin, ?_⟩
        rw [hacc, hmlenv]; simp [h10]
      · rw [ite_eq_right hmfit] at hrm
        obtain ⟨lf', hlf'⟩ := hrm
        refine ⟨_, hlf', ?_⟩
        rw [haccept_tsig]; simp only [reduceCtorEq, false_iff, not_and]
        intro _ h2; simp at hmfit; rw [← hmlenv] at h2; omega
  · -- x.length < 10
    by_cases h8 : x.length ≤ 8
    · obtain ⟨hv', -, hf⟩ := hhead_step x.length x 0#u8 0#u16 (by simp; omega) rfl
      refine ⟨_, hf, ?_⟩; rw [haccept_tsig]; simp [h10]
    · have h9 : x.length = 9 := by omega
      have hxsplit : x = x.take 8 ++ [x[8]!] := by
        have h1 := List.take_append_drop 8 x
        rw [DnsTail.get_cons x 8 (by omega)] at h1
        have hnil : x.drop 9 = [] := by simp; omega
        rw [hnil] at h1; exact h1.symm
      obtain ⟨hv8, hhv8, hf8⟩ := hhead_step 8 (x.take 8) 0#u8 0#u16 (by decide) (by simp; omega)
      have hhv8e : hv8 = 8#u8 := UScalar.eq_of_val_eq (by simpa using hhv8)
      subst hhv8e
      obtain ⟨z, hz, -⟩ := u8_shift8 x[8]!
      have hs8 : dns_message.TailRule.byte (.Tsig ⟨.Head, 8#u8, 0#u16⟩) x[8]! =
          ok (.Ok (), .Tsig ⟨.Head, 9#u8, z⟩) := by
        have h89 : (8#u8 : U8) + 1#u8 = ok 9#u8 := u8_add_ok 8#u8 1#u8 9#u8 rfl
        simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h89, bind_ok, ↓reduceIte, lift, hz]; rfl
      refine ⟨_, by rw [hxsplit, List.foldlM_append, hf8, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs8]; rfl, ?_⟩
      rw [haccept_tsig]; simp [h10]

/-- NXT bit 30 check: `(b >>> 1) &&& 1 = 1 ↔ b.val / 2 % 2 = 1`. -/
theorem nxt_bit_fin : ∀ n : Fin 256, ((n.val >>> 1) &&& 1 == 1) = (n.val / 2 % 2 == 1) := by
  decide +kernel

theorem nxt_fold_spec (x : List U8) :
    ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩)) x = ok fin ∧
      (DnsTail.Accepts fin ↔
        x ≠ [] ∧ (Dns.octet wire(x) 0 < 128 →
          4 ≤ x.length ∧ x.length ≤ 16 ∧
          Dns.octet wire(x) (x.length - 1) ≠ 0 ∧ Dns.octet wire(x) 3 / 2 % 2 = 1)) := by
  have hfold : ∀ (l : List U8) (nx : dns_message.Nxt),
      ∃ nx' : dns_message.Nxt,
        List.foldlM DnsTail.tstep (.Ok (.Nxt nx)) l = ok (.Ok (.Nxt nx')) ∧
        nx'.count.val = min 65535 (nx.count.val + l.length) ∧
        nx'.first = (if nx.count.val = 0 ∧ 0 < l.length then l[0]! else nx.first) ∧
        nx'.fourth = (if nx.count.val ≤ 3 ∧ 3 < nx.count.val + l.length then l[3 - nx.count.val]! else nx.fourth) ∧
        nx'.last = (if 0 < l.length then l[l.length - 1]! else nx.last) := by
    intro l
    induction l with
    | nil =>
      intro nx
      have hle : nx.count.val ≤ 65535 := by scalar_tac
      exact ⟨nx, rfl, by simp; omega, by simp, by simp, by simp⟩
    | cons a l ih =>
      intro nx
      have hstep : dns_message.TailRule.byte (.Nxt nx) a = ok (.Ok (), .Nxt {
          count := core.num.U16.saturating_add nx.count 1#u16
          first := if nx.count = 0#u16 then a else nx.first
          fourth := if nx.count = 3#u16 then a else nx.fourth
          last := a }) := by
        by_cases h0 : nx.count = 0#u16 <;> by_cases h3 : nx.count = 3#u16 <;>
          simp [dns_message.TailRule.byte, dns_message.Nxt.byte, lift, h0, h3]
      have hc1 : (core.num.U16.saturating_add nx.count 1#u16).val = min 65535 (nx.count.val + 1) := by
        rw [core.num.U16.saturating_add_val_eq, UScalar.max_U16_eq]; rfl
      rw [DnsTail.fold_step _ _ a l hstep]
      obtain ⟨nx', hnx', hc', hf', h4', hl'⟩ := ih _
      refine ⟨nx', hnx', by simp only [hc', hc1, List.length_cons]; omega, ?_, ?_, ?_⟩
      · rw [hf', hc1]
        have hnz : ¬ (min 65535 (nx.count.val + 1) = 0 ∧ 0 < l.length) := by omega
        rw [ite_eq_right hnz]
        by_cases h0 : nx.count.val = 0
        · have h0' : nx.count = 0#u16 := UScalar.eq_of_val_eq (by simpa using h0)
          simp [h0, h0']
        · have h0' : nx.count ≠ 0#u16 := fun h => h0 (by rw [h]; rfl)
          simp [h0, h0']
      · rw [h4', hc1]
        by_cases h3 : nx.count.val = 3
        · have h3' : nx.count = 3#u16 := UScalar.eq_of_val_eq (by simpa using h3)
          have hno : ¬ (min 65535 (nx.count.val + 1) ≤ 3 ∧ 3 < min 65535 (nx.count.val + 1) + l.length) := by omega
          simp [h3, h3', hno]
        · have h3' : nx.count ≠ 3#u16 := fun h => h3 (by rw [h]; rfl)
          by_cases hin : nx.count.val ≤ 3 ∧ 3 < nx.count.val + (a :: l).length
          · have hlt3 : nx.count.val < 3 := by omega
            have hmin : min 65535 (nx.count.val + 1) = nx.count.val + 1 := by omega
            have hin' : min 65535 (nx.count.val + 1) ≤ 3 ∧ 3 < min 65535 (nx.count.val + 1) + l.length := by
              rw [hmin]; simp at hin; omega
            rw [ite_eq_left hin', ite_eq_left hin, hmin]
            have hidx : 3 - nx.count.val = (3 - (nx.count.val + 1)) + 1 := by omega
            rw [hidx]; simp
          · have hin' : ¬ (min 65535 (nx.count.val + 1) ≤ 3 ∧ 3 < min 65535 (nx.count.val + 1) + l.length) := by
              simp at hin; omega
            rw [ite_eq_right hin', ite_eq_right hin]; simp [h3']
      · rw [hl']
        cases l with
        | nil => simp
        | cons b l' => simp
  obtain ⟨nx', hnx', hc', hf', h4', hl'⟩ := hfold x ⟨0#u16, 0#u8, 0#u8, 0#u8⟩
  simp only [show (0#u16 : U16).val = 0 from rfl, Nat.zero_add, Nat.zero_le, true_and,
    Nat.sub_zero] at hc' hf' h4' hl'
  refine ⟨.Ok (.Nxt nx'), hnx', ?_⟩
  have hacc : DnsTail.Accepts (.Ok (.Nxt nx')) ↔ dns_message.Nxt.whole nx' = ok true := by
    constructor
    · rintro ⟨t, ht, hf⟩; cases ht
      simp only [dns_message.TailRule.finish] at hf
      obtain ⟨b, hb, hw⟩ := DnsNameRun.bind_ok_inv hf
      cases b
      · simp [dns_message.whole] at hw
      · exact hb
    · intro hw; exact ⟨_, rfl, by simp [dns_message.TailRule.finish, hw, dns_message.whole]⟩
  rw [hacc]
  cases hx : x with
  | nil =>
    have hc0 : nx'.count = 0#u16 := UScalar.eq_of_val_eq (by rw [hc', hx]; rfl)
    simp [dns_message.Nxt.whole, hc0]
  | cons a xs =>
    have hpos : 0 < x.length := by rw [hx]; simp
    have hcnz : nx'.count ≠ 0#u16 := fun h => by
      have := congrArg UScalar.val h; rw [hc'] at this
      simp only [show (0#u16 : U16).val = 0 from rfl] at this; omega
    have hcnz_b : (nx'.count != 0#u16) = true := by simp [hcnz]
    have hfirst : nx'.first.val = Dns.octet wire(x) 0 := by
      rw [hf', ite_eq_left hpos, DnsName.octet_wire x 0 hpos]
    have hlast : nx'.last.val = Dns.octet wire(x) (x.length - 1) := by
      rw [hl', ite_eq_left hpos, DnsName.octet_wire x (x.length - 1) (by omega)]
    rw [← hx]
    unfold dns_message.Nxt.whole
    simp only [hcnz_b, ↓reduceIte, ne_eq,
      show x ≠ [] by rw [hx]; simp, not_false_eq_true, true_and]
    by_cases h128 : Dns.octet wire(x) 0 < 128
    · have hlt : ¬ (nx'.first ≥ 128#u8) := by
        simp only [ge_iff_le, UScalar.le_equiv, hfirst]; show ¬ (128 ≤ _); omega
      simp only [hlt, ↓reduceIte, h128, forall_const]
      by_cases h416 : 4 ≤ x.length ∧ x.length ≤ 16
      · have hge4 : nx'.count ≥ 4#u16 := by
          simp only [ge_iff_le, UScalar.le_equiv, hc', show (4#u16 : U16).val = 4 from rfl]; omega
        have hle16 : nx'.count ≤ 16#u16 := by
          simp only [UScalar.le_equiv, hc', show (16#u16 : U16).val = 16 from rfl]; omega
        have hfourth : nx'.fourth.val = Dns.octet wire(x) 3 := by
          rw [h4', ite_eq_left (by omega), DnsName.octet_wire x 3 (by omega)]
        simp only [hge4, hle16, h416.1, h416.2, true_and, ↓reduceIte]
        by_cases hlz : Dns.octet wire(x) (x.length - 1) = 0
        · have hln : nx'.last = 0#u8 := UScalar.eq_of_val_eq (by rw [hlast, hlz]; rfl)
          simp [hln, hlz]
        · have hln : nx'.last ≠ 0#u8 := fun h => hlz (by rw [← hlast, h]; rfl)
          have hln_b : (nx'.last != 0#u8) = true := by simp [hln]
          simp only [hln_b, ↓reduceIte, ne_eq, hlz,
            not_false_eq_true, true_and]
          obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
            (U8.ShiftRight_IScalar_spec nx'.fourth 1#i32 (by decide) (by decide))
          simp only [hz, bind_ok, lift, ok.injEq, decide_eq_true_eq]
          have hfv : nx'.fourth.val < 256 := by scalar_tac
          have hbit := nxt_bit_fin ⟨nx'.fourth.val, hfv⟩
          dsimp only at hbit
          have hzval : (z &&& 1#u8).val = (nx'.fourth.val >>> 1) &&& 1 := by
            rw [UScalar.val_and, hzv.1]; rfl
          constructor
          · intro h1
            have : (z &&& 1#u8).val = 1 := by rw [h1]; rfl
            rw [hzval] at this
            have hbeq := beq_iff_eq.mpr this
            rw [hbit, beq_iff_eq, hfourth] at hbeq; exact hbeq
          · intro h1
            rw [← hfourth] at h1
            have hbeq := beq_iff_eq.mpr h1
            rw [← hbit, beq_iff_eq] at hbeq
            exact UScalar.eq_of_val_eq (by rw [hzval, hbeq]; rfl)
      · have hnot : ¬ (nx'.count ≥ 4#u16 ∧ nx'.count ≤ 16#u16) := by
          simp only [ge_iff_le, UScalar.le_equiv, hc', show (4#u16 : U16).val = 4 from rfl,
            show (16#u16 : U16).val = 16 from rfl]; omega
        by_cases hge4 : nx'.count ≥ 4#u16
        · have hle16 : ¬ (nx'.count ≤ 16#u16) := fun h => hnot ⟨hge4, h⟩
          simp only [hge4, hle16, ↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff]
          intro h; exact h416 ⟨h.1, h.2.1⟩
        · simp only [hge4, ↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff]
          intro h; exact h416 ⟨h.1, h.2.1⟩
    · have hge : nx'.first ≥ 128#u8 := by
        simp only [ge_iff_le, UScalar.le_equiv, hfirst]; show 128 ≤ _; omega
      simp [hge, h128]

theorem ascii_alnum_spec (b : U8) :
    dns_message.ascii_alphanumeric b = ok
      ((48 ≤ b.val && b.val ≤ 57) || (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)) := by
  have h1 : ∀ n : Fin 256,
      (if 48 ≤ n.val then if n.val ≤ 57 then true else if 65 ≤ n.val then if n.val ≤ 90 then true else if 97 ≤ n.val then n.val ≤ 122 else false else if 97 ≤ n.val then n.val ≤ 122 else false
       else if 65 ≤ n.val then if n.val ≤ 90 then true else if 97 ≤ n.val then n.val ≤ 122 else false
       else if 97 ≤ n.val then n.val ≤ 122 else false) =
      ((48 ≤ n.val && n.val ≤ 57) || (65 ≤ n.val && n.val ≤ 90) || (97 ≤ n.val && n.val ≤ 122)) := by
    decide +kernel
  have hb : b.val < 256 := by scalar_tac
  unfold dns_message.ascii_alphanumeric
  have hcmp : ∀ a c : U8, decide (a ≤ c) = decide (a.val ≤ c.val) := fun _ _ => by
    simp [UScalar.le_equiv]
  have := h1 ⟨b.val, hb⟩
  simp only [UScalar.le_equiv]
  split_ifs <;> simp_all

/-- CAA tail fold matches RFC 8659 4.1 (`extensionLayout` + `decodeExtension` for `.caa`). -/
theorem caa_fold_spec (x : List U8) :
    ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Caa ⟨0#u8, 0#u8⟩)) x = ok fin ∧
      (DnsTail.Accepts fin ↔
        2 ≤ x.length ∧ Dns.octet wire(x) 1 ≠ 0 ∧ 2 + Dns.octet wire(x) 1 ≤ x.length ∧
        (Dns.slice wire(x) 2 (Dns.octet wire(x) 1)).all (fun b =>
          (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
          (97 ≤ b.toNat && b.toNat ≤ 122)) = true) := by
  have hacc_caa : ∀ (ca : dns_message.Caa), DnsTail.Accepts (.Ok (.Caa ca)) ↔ ca.head = 3#u8 := by
    intro ca; constructor
    · rintro ⟨t, ht, hf⟩; cases ht
      by_contra h; simp [dns_message.TailRule.finish, dns_message.whole, h] at hf
    · intro h; exact ⟨_, rfl, by simp [dns_message.TailRule.finish, dns_message.whole, h]⟩
  have hrest3 : ∀ (l : List U8) (lf : U8),
      List.foldlM DnsTail.tstep (.Ok (.Caa ⟨3#u8, lf⟩)) l = ok (.Ok (.Caa ⟨3#u8, lf⟩)) := by
    intro l lf; induction l with
    | nil => rfl
    | cons a l ih =>
      rw [DnsTail.fold_step _ (.Caa ⟨3#u8, lf⟩) a l (by simp [dns_message.TailRule.byte, caa_byte_3 ⟨3#u8, lf⟩ rfl])]
      exact ih
  have htag : ∀ (l : List U8) (lf : U8), 1 ≤ lf.val →
      ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Caa ⟨2#u8, lf⟩)) l = ok fin ∧
        (DnsTail.Accepts fin ↔ lf.val ≤ l.length ∧
          (wire(l.take lf.val)).all (fun b =>
            (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
            (97 ≤ b.toNat && b.toNat ≤ 122)) = true) := by
    intro l; induction l with
    | nil => intro lf hl; exact ⟨_, rfl, by rw [hacc_caa]; simp; omega⟩
    | cons a l ih =>
      intro lf hl
      have hal := ascii_alnum_spec a
      by_cases ha : ((48 ≤ a.val && a.val ≤ 57) || (65 ≤ a.val && a.val ≤ 90) ||
          (97 ≤ a.val && a.val ≤ 122)) = true
      · rw [ha] at hal
        have hsub : (core.num.U8.saturating_sub lf 1#u8).val = lf.val - 1 := by
          rw [DnsName.u8_sat_sub_val]; rfl
        by_cases hl1 : lf.val ≤ 1
        · have hz : core.num.U8.saturating_sub lf 1#u8 = 0#u8 :=
            UScalar.eq_of_val_eq (by rw [hsub]; simp; omega)
          have hstep : dns_message.TailRule.byte (.Caa ⟨2#u8, lf⟩) a = ok (.Ok (), .Caa ⟨3#u8, 0#u8⟩) := by
            simp [dns_message.TailRule.byte, caa_byte_2, hal, lift, hz]
          refine ⟨_, by rw [DnsTail.fold_step _ _ a l hstep, hrest3], ?_⟩
          rw [hacc_caa]; simp [show lf.val = 1 by omega, DnsFraming.ofW_toNat, ha]
        · have hnz : core.num.U8.saturating_sub lf 1#u8 ≠ 0#u8 := fun h => by
            have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
          have hstep : dns_message.TailRule.byte (.Caa ⟨2#u8, lf⟩) a =
              ok (.Ok (), .Caa ⟨2#u8, core.num.U8.saturating_sub lf 1#u8⟩) := by
            simp [dns_message.TailRule.byte, caa_byte_2, hal, lift, hnz]
          rw [DnsTail.fold_step _ _ a l hstep]
          obtain ⟨fin, hfin, hacc⟩ := ih (core.num.U8.saturating_sub lf 1#u8) (by omega)
          refine ⟨fin, hfin, ?_⟩
          rw [hacc, hsub, show lf.val = (lf.val - 1) + 1 by omega]
          simp [DnsFraming.ofW_toNat, ha]
      · have haf : ((48 ≤ a.val && a.val ≤ 57) || (65 ≤ a.val && a.val ≤ 90) ||
            (97 ≤ a.val && a.val ≤ 122)) = false := Bool.eq_false_iff.mpr ha
        rw [haf] at hal
        have hstep : dns_message.TailRule.byte (.Caa ⟨2#u8, lf⟩) a = ok (.Err .Rdata, .Caa ⟨2#u8, lf⟩) := by
          simp [dns_message.TailRule.byte, caa_byte_2, hal]
        refine ⟨_, DnsTail.fold_refuse _ _ a l .Rdata hstep, ?_⟩
        rw [show lf.val = (lf.val - 1) + 1 by omega]
        simp [DnsTail.not_accepts_err, DnsFraming.ofW_toNat, haf]
  match x with
  | [] => exact ⟨_, rfl, by rw [hacc_caa]; simp⟩
  | [b0] =>
    have h0 : dns_message.TailRule.byte (.Caa ⟨0#u8, 0#u8⟩) b0 = ok (.Ok (), .Caa ⟨1#u8, 0#u8⟩) := by
      simp [dns_message.TailRule.byte, caa_byte_0]
    exact ⟨_, by rw [DnsTail.fold_step _ _ b0 [] h0]; rfl, by rw [hacc_caa]; simp⟩
  | b0 :: b1 :: tl =>
    have h0 : dns_message.TailRule.byte (.Caa ⟨0#u8, 0#u8⟩) b0 = ok (.Ok (), .Caa ⟨1#u8, 0#u8⟩) := by
      simp [dns_message.TailRule.byte, caa_byte_0]
    have ob1 : Dns.octet wire(b0 :: b1 :: tl) 1 = b1.val := DnsName.octet_wire (b0 :: b1 :: tl) 1 (by simp)
    by_cases h1z : b1 = 0#u8
    · subst h1z
      have h1 : dns_message.TailRule.byte (.Caa ⟨1#u8, 0#u8⟩) 0#u8 = ok (.Err .Rdata, .Caa ⟨1#u8, 0#u8⟩) := by
        simp [dns_message.TailRule.byte, caa_byte_1]
      refine ⟨_, by rw [DnsTail.fold_step _ _ b0 _ h0, DnsTail.fold_refuse _ _ 0#u8 tl .Rdata h1], ?_⟩
      simp only [DnsTail.not_accepts_err, ob1, show (0#u8 : U8).val = 0 from rfl]
      simp
    · have hb1pos : 1 ≤ b1.val := by
        rcases Nat.eq_zero_or_pos b1.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h1z
        · omega
      have h1 : dns_message.TailRule.byte (.Caa ⟨1#u8, 0#u8⟩) b1 = ok (.Ok (), .Caa ⟨2#u8, b1⟩) := by
        simp [dns_message.TailRule.byte, caa_byte_1, h1z]
      obtain ⟨fin, hfin, hacc⟩ := htag tl b1 hb1pos
      refine ⟨fin, by rw [DnsTail.fold_step _ _ b0 _ h0, DnsTail.fold_step _ _ b1 tl h1, hfin], ?_⟩
      rw [hacc, ob1, DnsName.slice_wire]
      simp only [List.length_cons, List.drop_succ_cons, List.drop_zero, ne_eq,
        show b1.val ≠ 0 by omega, not_false_eq_true, true_and,
        show 2 ≤ tl.length + 1 + 1 by omega]
      constructor
      · intro h; exact ⟨by omega, h.2⟩
      · intro h; exact ⟨by omega, h.2⟩

/-! ## `DataRule::Names`: skip → names → tail -/

/-- Bounds on a decoded name: it consumes at least 1 octet, ends by `limit`,
and every table entry it adds sits in `[pos, e)`. -/
theorem readLabels_bounds (M : Dns.Bytes) (tbl : Dns.Table) (limit : Nat) :
    ∀ (n pos : Nat), limit - pos = n → ∀ ls tpos tail e,
      Dns.readLabels M tbl limit pos = .ok (ls, tpos, tail, e) →
      pos < e ∧ e ≤ limit ∧ pos ≤ tpos ∧ tpos < e ∧ ∀ x ∈ ls, pos ≤ x.1 ∧ x.1 < e := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos hn ls tpos tail e h
    by_cases hq : pos < limit
    · generalize hb : Dns.octet M pos = b
      by_cases h0 : b = 0
      · rw [DnsName.rl_root M tbl limit pos hq (by rw [hb, h0])] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨by omega, by omega, by omega, by omega, by simp⟩
      · by_cases h64 : b < 64
        · rw [DnsName.rl_label M tbl limit pos b hq hb h0 h64] at h
          by_cases hfit : pos + 1 + b ≤ limit
          · rw [ite_eq_left hfit] at h
            revert h; cases hr : Dns.readLabels M tbl limit (pos + 1 + b) with
            | error _ => intro h; cases h
            | ok r =>
              obtain ⟨ls', tpos', tail', e'⟩ := r; intro h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨h1, h2, h3, h4, h5⟩ := ih (limit - (pos + 1 + b)) (by omega) _ rfl _ _ _ _ hr
              refine ⟨by omega, h2, by omega, h4, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨le_refl _, by omega⟩
              · have := h5 x hx; omega
          · rw [ite_eq_right hfit] at h; cases h
        · by_cases h192 : 192 ≤ b
          · rw [DnsName.rl_ptr M tbl limit pos b hq hb h192] at h
            by_cases hfit : pos + 2 ≤ limit
            · rw [ite_eq_left hfit] at h
              revert h; cases List.lookup ((b - 192) * 256 + Dns.octet M (pos + 1)) tbl with
              | none => intro h; cases h
              | some t =>
                intro h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨by omega, by omega, by omega, by omega, by simp⟩
            · rw [ite_eq_right hfit] at h; cases h
          · obtain ⟨err, herr⟩ := DnsName.rl_ext M tbl limit pos b hq hb (by omega) (by omega)
            rw [herr] at h; cases h
    · rw [Dns.readLabels] at h; simp [hq] at h

theorem suffixEntries_mem_pos : ∀ (ls : List (Nat × Dns.Label)) (tail : Dns.Name) p,
    p ∈ Dns.suffixEntries ls tail → ∃ x ∈ ls, x.1 = p.1 := by
  intro ls; induction ls with
  | nil => intro tail p hp; simp [Dns.suffixEntries] at hp
  | cons x rest ih =>
    intro tail p hp; obtain ⟨q, l⟩ := x
    simp only [Dns.suffixEntries, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨(q, l), by simp, rfl⟩
    · obtain ⟨y, hy, hy1⟩ := ih tail p hp; exact ⟨y, List.mem_cons_of_mem _ hy, hy1⟩

theorem decodeName_bounds (M : Dns.Bytes) (tbl : Dns.Table) (limit pos : Nat)
    (h12 : 12 ≤ pos) (hprior : Prior tbl pos) (n : Dns.Name) (e : Nat) (tbl' : Dns.Table)
    (h : Dns.decodeName M tbl limit pos = .ok (n, e, tbl')) :
    pos < e ∧ e ≤ limit ∧ Prior tbl' e := by
  rw [DnsName.decodeName_eq] at h
  revert h; cases hr : Dns.readLabels M tbl limit pos with
  | error _ => intro h; cases h
  | ok r =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    obtain ⟨h1, h2, h3, h4, h5⟩ := readLabels_bounds M tbl limit _ pos rfl ls tpos tail e' hr
    intro h
    dsimp only at h
    by_cases hlong : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · rw [ite_eq_left hlong] at h; cases h
    · rw [ite_eq_right hlong] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨h1, h2, fun p hp => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · obtain ⟨x, hx, hx1⟩ := suffixEntries_mem_pos ls tail p hp
        have := h5 x hx; omega
      · exact ⟨by omega, h4⟩
      · have := hprior p hp; omega

theorem nameScan_take_compressed (s : dns_message.NameScan) (b : U8)
    (r : core.result.Result dns_message.Octet dns_message.Error) (s' : dns_message.NameScan)
    (h : dns_message.NameScan.take s b = ok (r, s')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.take at h
  cases hl : (s.left != 0#u8) with
  | true =>
    simp only [hl, ↓reduceIte, lift, bind_ok, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | false =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    cases hptr : s.pointer with
    | none =>
      simp only [hptr, core.option.Option.take, lift, bind_ok] at h
      split at h
      · obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv h
        obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv hr1
        cases cf with
        | Continue val =>
          simp only at hcf
          by_cases hb0 : b = 0#u8
          · simp only [hb0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcf; rw [← hcf.2]
          · simp only [hb0, ↓reduceIte] at hcf
            by_cases h255 : val = 255#u8 <;>
              (simp only [h255, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcf; rw [← hcf.2])
        | Break res =>
          simp only at hcf
          obtain ⟨r2, -, hr2⟩ := DnsNameRun.bind_ok_inv hcf
          simp only [ok.injEq, Prod.mk.injEq] at hr2; rw [← hr2.2]
      · cases hc : s.compressed with
        | Allowed =>
          have h' : ok (core.result.Result.Ok dns_message.Octet.Tag,
              { s with pointer := some b, compressed := .Allowed }) = ok (r, s') := by simpa [hc] using h
          simp only [ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
        | Refused =>
          have h' : ok (core.result.Result.Err dns_message.Error.Pointer,
              { s with pointer := none, compressed := .Refused }) = ok (r, s') := by simpa [hc] using h
          simp only [ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
      · have h' : ok (core.result.Result.Err dns_message.Error.Name, { s with pointer := none }) = ok (r, s') := h
        simp only [ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
    | some high =>
      simp only [hptr, core.option.Option.take, lift, bind_ok] at h
      obtain ⟨i1, -, hi1⟩ := DnsNameRun.bind_ok_inv h
      split at hi1
      · simp only [ok.injEq, Prod.mk.injEq] at hi1; rw [← hi1.2]
      · split at hi1 <;> (simp only [ok.injEq, Prod.mk.injEq] at hi1; rw [← hi1.2])

theorem nameScan_record_compressed (s : dns_message.NameScan) (o : Usize)
    (B : Std.Array (U16 × U8) 128#usize) (r : core.result.Result Unit dns_message.Error)
    (s' : dns_message.NameScan) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.record s o B = ok (r, s', B')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.record at h
  obtain ⟨⟨s0, back0⟩, -, h0⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨opt, back⟩, -, h1⟩ := DnsNameRun.bind_ok_inv h0
  cases opt with
  | none =>
    have h1' : ok (core.result.Result.Err dns_message.Error.Name, s, back0 (back none)) = ok (r, s', B') := h1
    simp only [ok.injEq, Prod.mk.injEq] at h1'; rw [← h1'.2.1]
  | some _ =>
    simp only [lift, bind_ok] at h1
    obtain ⟨r0, -, hr0⟩ := DnsNameRun.bind_ok_inv h1
    obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv hr0
    cases cf with
    | Continue val =>
      simp only [ok.injEq, Prod.mk.injEq] at hcf; rw [← hcf.2.1]
    | Break res =>
      simp only at hcf
      obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
      simp only [ok.injEq, Prod.mk.injEq] at hr1; rw [← hr1.2.1]

theorem nameScan_octet_compressed (s : dns_message.NameScan) (b : U8)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (r : core.result.Result Bool dns_message.Error) (s' : dns_message.NameScan)
    (L' : Std.Array U8 16384#usize)
    (h : dns_message.NameScan.octet s b L B = ok (r, s', L')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.octet at h
  obtain ⟨⟨r0, s1⟩, ht, h1⟩ := DnsNameRun.bind_ok_inv h
  have hc1 := nameScan_take_compressed s b r0 s1 ht
  obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv h1
  cases cf with
  | Break res =>
    simp only at hcf
    obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
    simp only [ok.injEq, Prod.mk.injEq] at hr1; rw [← hr1.2.1, hc1]
  | Continue val =>
    cases val with
    | Payload =>
      have hcf' : ok (core.result.Result.Ok false, s1, L) = ok (r, s', L') := hcf
      simp only [ok.injEq, Prod.mk.injEq] at hcf'; rw [← hcf'.2.1, hc1]
    | Tag =>
      have hcf' : ok (core.result.Result.Ok false, s1, L) = ok (r, s', L') := hcf
      simp only [ok.injEq, Prod.mk.injEq] at hcf'; rw [← hcf'.2.1, hc1]
    | Root =>
      obtain ⟨⟨r1, L1⟩, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
      have hr1' : ok (r1, s1, L1) = ok (r, s', L') := hr1
      simp only [ok.injEq, Prod.mk.injEq] at hr1'; rw [← hr1'.2.1, hc1]
    | Pointer target =>
      obtain ⟨sl, -, hsl⟩ := DnsNameRun.bind_ok_inv hcf
      obtain ⟨opt, -, h2⟩ := DnsNameRun.bind_ok_inv hsl
      obtain ⟨r1, -, h3⟩ := DnsNameRun.bind_ok_inv h2
      obtain ⟨cf1, -, h4⟩ := DnsNameRun.bind_ok_inv h3
      cases cf1 with
      | Break res =>
        simp only at h4
        obtain ⟨r2, -, hr2⟩ := DnsNameRun.bind_ok_inv h4
        simp only [ok.injEq, Prod.mk.injEq] at hr2; rw [← hr2.2.1, hc1]
      | Continue v1 =>
        by_cases hv : v1 = 0#u8
        · have h4' : ok (core.result.Result.Err dns_message.Error.Pointer, s1, L) = ok (r, s', L') := by
            simpa [hv] using h4
          simp only [ok.injEq, Prod.mk.injEq] at h4'; rw [← h4'.2.1, hc1]
        · have h4'' : (do let (r2, L1) ← s1.finish_name v1 L B; ok (r2, s1, L1)) = ok (r, s', L') := by
            simpa [hv] using h4
          obtain ⟨⟨r2, L1⟩, -, hr2⟩ := DnsNameRun.bind_ok_inv h4''
          have hr2' : ok (r2, s1, L1) = ok (r, s', L') := hr2
          simp only [ok.injEq, Prod.mk.injEq] at hr2'; rw [← hr2'.2.1, hc1]

theorem nameScan_byte_compressed (s : dns_message.NameScan) (b : U8) (o : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (s' : dns_message.NameScan) (L' : Std.Array U8 16384#usize) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.byte s b o L B = ok (s', L', B')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.byte at h
  obtain ⟨⟨r0, flag⟩, -, h1⟩ := DnsNameRun.bind_ok_inv h
  cases flag with
  | false =>
    change ok ({ s with result := r0 }, L, B) = ok (s', L', B') at h1
    simp only [ok.injEq, Prod.mk.injEq] at h1; rw [← h1.1]
  | true =>
    change (do
      let (r1, self1, lengths1, labels1) ← dns_message.NameScan.advance_byte { s with result := r0 } b o L B
      ok ({ self1 with result := r1 }, lengths1, labels1)) = ok (s', L', B') at h1
    obtain ⟨⟨r1, s1, L1, B1⟩, ha, h2⟩ := DnsNameRun.bind_ok_inv h1
    have h2' : ok ({ s1 with result := r1 }, L1, B1) = ok (s', L', B') := h2
    simp only [ok.injEq, Prod.mk.injEq] at h2'; rw [← h2'.1]
    unfold dns_message.NameScan.advance_byte at ha
    obtain ⟨atTag, -, ha1⟩ := DnsNameRun.bind_ok_inv ha
    cases atTag with
    | false =>
      change (do
        let (r2, self1, lengths1) ← dns_message.NameScan.octet { s with result := r0 } b L B
        ok (r2, self1, lengths1, B)) = ok (r1, s1, L1, B1) at ha1
      obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv ha1
      have h3' : ok (r2, s2, L2, B) = ok (r1, s1, L1, B1) := h3
      simp only [ok.injEq, Prod.mk.injEq] at h3'
      have hc := nameScan_octet_compressed _ _ _ _ _ _ _ ho
      rw [← h3'.2.1]; exact hc
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at ha1
      split at ha1
      · obtain ⟨⟨rr, sr, Br⟩, hrec, ha2⟩ := DnsNameRun.bind_ok_inv ha1
        have hcr := nameScan_record_compressed _ _ _ _ _ _ hrec
        obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv ha2
        cases cf with
        | Break res =>
          simp only at hcf
          obtain ⟨r2, -, h3⟩ := DnsNameRun.bind_ok_inv hcf
          have h3' : ok (r2, sr, L, Br) = ok (r1, s1, L1, B1) := h3
          simp only [ok.injEq, Prod.mk.injEq] at h3'; rw [← h3'.2.1, hcr]
        | Continue _ =>
          obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv hcf
          have h3' : ok (r2, s2, L2, Br) = ok (r1, s1, L1, B1) := h3
          simp only [ok.injEq, Prod.mk.injEq] at h3'
          have hc := nameScan_octet_compressed _ _ _ _ _ _ _ ho
          rw [← h3'.2.1, hc, hcr]
      · obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv ha1
        have h3' : ok (r2, s2, L2, B) = ok (r1, s1, L1, B1) := h3
        simp only [ok.injEq, Prod.mk.injEq] at h3'
        have hc := nameScan_octet_compressed _ _ _ _ _ _ _ ho
        rw [← h3'.2.1]; exact hc

theorem nameScan_fold_props : ∀ (l : List U8) (st0 st : DnsName.St),
    st0.2.2.2.val + l.length ≤ Usize.max →
    List.foldlM DnsName.step st0 l = ok st →
    st.1.compressed = st0.1.compressed ∧
    st0.2.2.2.val ≤ st.2.2.2.val ∧
    (st0.1.result = .Ok false → l ≠ [] → st0.2.2.2.val < st.2.2.2.val) := by
  intro l; induction l with
  | nil =>
    intro st0 st _ h; simp only [List.foldlM_nil, pure, ok.injEq] at h; subst h
    exact ⟨rfl, le_refl _, fun _ hne => absurd rfl hne⟩
  | cons a l ih =>
    intro st0 st hmx h
    rw [List.foldlM_cons] at h
    obtain ⟨st1, hstep, hrest⟩ := DnsNameRun.bind_ok_inv h
    unfold DnsName.step at hstep
    cases hr : st0.1.result with
    | Err _ =>
      simp only [hr, ok.injEq] at hstep; subst hstep
      obtain ⟨hc, hle, -⟩ := ih st0 st (by simp at hmx; omega) hrest
      exact ⟨hc, hle, fun h => by cases h⟩
    | Ok b =>
      cases b with
      | true =>
        simp only [hr, ok.injEq] at hstep; subst hstep
        obtain ⟨hc, hle, -⟩ := ih st0 st (by simp at hmx; omega) hrest
        exact ⟨hc, hle, fun h => by cases h⟩
      | false =>
        simp only [hr] at hstep
        obtain ⟨⟨s1, L1, B1⟩, hb, h2⟩ := DnsNameRun.bind_ok_inv hstep
        obtain ⟨o1, ho1, h3⟩ := DnsNameRun.bind_ok_inv h2
        simp only [ok.injEq] at h3; subst h3
        have hc1 := nameScan_byte_compressed _ _ _ _ _ _ _ _ hb
        obtain ⟨o1', ho1', ho1'v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := st0.2.2.2) (y := 1#usize) (by simp at hmx ⊢; omega))
        rw [ho1, ok.injEq] at ho1'
        have ho1v : o1.val = st0.2.2.2.val + 1 := by rw [ho1']; simpa using ho1'v
        obtain ⟨hc, hle, -⟩ := ih (s1, L1, B1, o1) st (by simp at hmx ⊢; omega) hrest
        exact ⟨by rw [hc, hc1], by simp only at hle; omega, fun _ _ => by simp only at hle; omega⟩

/-- One `NameScan::run` step inside `ReadMessage::run_stage` when `data = Names 0 left tail scan` (`left > 0`). -/
theorem run_loop_name_step (m : RM) (msg : List U8) (bytes : Slice U8) (taken : Usize)
    (rest : List U8) (left : U8) (tr : dns_message.TailRule) (c : dns_message.Compressed)
    (tbl : Dns.Table) (rend : Nat)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hd : m.data = .Names 0#u8 left tr ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, c⟩)
    (hlpos : 0 < left.val)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hposlt : m.offset.val < rend) (hlim : rend ≤ msg.length)
    (hmax : rend + 1 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    match Dns.decodeName wire(msg) (DnsName.tblRead c tbl) rend m.offset.val with
    | .ok (_, e, tbl') =>
      (e < rend →
        ∃ (t1 o1 : Usize) (L' : Std.Array U8 16384#usize) (B' : Std.Array (U16 × U8) 128#usize),
          t1.val = taken.val + (e - m.offset.val) ∧ o1.val = e ∧
          TableRep L' (tbl' ++ DnsName.extra c tbl) ∧ Prior (tbl' ++ DnsName.extra c tbl) e ∧
          runLoop m bytes taken true = runLoop { m with
            lengths := L', offset := o1, labels := B',
            data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, c⟩ } bytes t1 true) ∧
      (e = rend →
        ∀ fr, dns_message.DataRule.finish (.Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
            ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩) = ok fr →
        ∃ (t1 : Usize) (m' : RM) (L' : Std.Array U8 16384#usize),
          t1.val = taken.val + (rend - m.offset.val) ∧
          TableRep L' (tbl' ++ DnsName.extra c tbl) ∧
          runLoop m bytes taken true = ok (t1, m') ∧
          (fr = .Ok () → Completed { m with offset := m.record.data.end, lengths := L' } m'
            (.Record (secOf m.section.val) m.record)) ∧
          (∀ err, fr = .Err err → m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed))
    | .error _ =>
      ∃ (t1 : Usize) (m' : RM), runLoop m bytes taken true = ok (t1, m') ∧
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  have hlnz : left ≠ 0#u8 := fun h => by rw [h] at hlpos; simp at hlpos
  have htl : taken.val + (rend - m.offset.val) ≤ bytes.val.length := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, List.length_take] at this
    omega
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  let z := bytes.drop taken
  have hz : z.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest := by
    simp [z, Slice.getElem!_val_drop, hdrop]
  have hen : (core.num.Usize.saturating_sub m.record.data.end m.offset).val = rend - m.offset.val := by
    rw [DnsData.usize_sat_sub_val, hE]
  generalize hen' : core.num.Usize.saturating_sub m.record.data.end m.offset = en at hen
  have hmin : (core.cmp.impls.OrdUsize.min (Slice.len z) en).val = rend - m.offset.val := by
    have hlenz : (Slice.len z).val = z.val.length := rfl
    simp only [core.cmp.impls.OrdUsize.min]
    have hzl : rend - m.offset.val ≤ z.val.length := by rw [hz]; simp; omega
    split <;> rename_i h <;> simp only [UScalar.le_equiv, UScalar.lt_equiv] at h <;> omega
  obtain ⟨part, hpart, hpartv⟩ := DnsData.get_to z (core.cmp.impls.OrdUsize.min (Slice.len z) en) (by
    rw [hmin, hz]; simp; omega)
  have hpartv' : part.val = (msg.drop m.offset.val).take (rend - m.offset.val) := by
    rw [hpartv, hmin, hz, List.take_append_of_le_length (by simp; omega)]
    simp [List.take_take]
  have hpartlen : part.val.length = rend - m.offset.val := by rw [hpartv']; simp; omega
  obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg m.offset rend c tbl m.lengths m.labels
    hrep hprior hlim (by omega)
  obtain ⟨t, hrun, hst_off, ht_le, hopen⟩ := DnsNameRun.run_fold _ part m.offset m.lengths m.labels
    (by rw [hpartlen]; omega) st (by rw [hpartv']; exact hfold)
  have hat_true : dns_message.DataRule.at_name m.data = ok true := by
    rw [hd]; simp only [dns_message.DataRule.at_name]
    change (if left != 0#u8 then ok true else ok false) = ok true
    simp [hlnz]
  have hsat_off : (core.num.Usize.saturating_add m.offset t).val = m.offset.val + t.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    exact Nat.min_eq_right (by rw [hpartlen] at ht_le; omega)
  have hsat_tk : (core.num.Usize.saturating_add taken t).val = taken.val + t.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    exact Nat.min_eq_right (by rw [hpartlen] at ht_le; omega)
  have hst_props := nameScan_fold_props _ _ _ (by simp; omega) hfold
  have hst_comp : st.1.compressed = c := hst_props.1
  revert hout
  cases hdname : Dns.decodeName wire(msg) (DnsName.tblRead c tbl) rend m.offset.val with
  | ok r =>
    obtain ⟨nm, e, tbl'⟩ := r
    rintro ⟨hres, he, hL'⟩
    have htval : t.val = e - m.offset.val := by omega
    have hbounds : m.offset.val < e ∧ e ≤ rend ∧ Prior (tbl' ++ DnsName.extra c tbl) e := by
      have hp0 : Prior (DnsName.tblRead c tbl) m.offset.val := by
        cases c with | Allowed => exact hprior | Refused => intro x hx; simp [DnsName.tblRead] at hx
      obtain ⟨hb1, hb2, hb3⟩ := decodeName_bounds wire(msg) _ rend m.offset.val h12 hp0 nm e tbl' hdname
      refine ⟨hb1, hb2, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hb3 p hp
      · cases c with
        | Allowed => simp [DnsName.extra] at hp
        | Refused => have := hprior p hp; omega
    have ht_nz : t ≠ 0#usize := fun h => by
      have := congrArg UScalar.val h; rw [htval] at this; simp at this; omega
    have ht_val_nz : t.val ≠ 0 := by omega
    have ht_bne : (t != 0#usize) = true := by simp [ht_nz]
    have hdr_run : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
        ok (t, .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
          ⟨.Ok false, core.num.Usize.saturating_add m.offset t, 0#u8, 0#u8, none, 0#usize, c⟩,
          st.2.1, st.2.2.1) := by
      rw [hd]; simp [dns_message.DataRule.run_name, hrun, hres, dns_message.DataRule.name_taken,
        dns_message.NameScan.new, lift, hst_comp]
    have hloop_base : ∀ m1, dns_message.ReadMessage.run_data m z = ok (t, m1) →
        runLoop m bytes taken true = runLoop m1 bytes (core.num.Usize.saturating_add taken t) true := by
      intro m1 hrd
      conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      have hf := DnsData.full_data m ho hs
      simp only [full] at hf
      simp [hf, DnsData.get_from bytes taken (by omega), dns_message.ReadMessage.run_stage, hs,
        hrd, ht_nz, ht_val_nz, ht_bne, lift, runLoop, z]
    constructor
    · intro hlt
      have hne : core.num.Usize.saturating_add m.offset t ≠ m.record.data.end := fun h => by
        have := congrArg UScalar.val h; rw [hsat_off, htval, hE] at this; omega
      have hrd : dns_message.ReadMessage.run_data m z = ok (t, { m with
          lengths := st.2.1, offset := core.num.Usize.saturating_add m.offset t, labels := st.2.2.1,
          data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
            ⟨.Ok false, core.num.Usize.saturating_add m.offset t, 0#u8, 0#u8, none, 0#usize, c⟩ }) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run, hne,
          dns_message.ReadMessage.settle]
      refine ⟨core.num.Usize.saturating_add taken t, core.num.Usize.saturating_add m.offset t,
        st.2.1, st.2.2.1, by rw [hsat_tk, htval], by rw [hsat_off, htval]; omega, hL', hbounds.2.2,
        hloop_base _ hrd⟩
    · intro heq fr hfr
      have hsame : core.num.Usize.saturating_add m.offset t = m.record.data.end :=
        UScalar.eq_of_val_eq (by rw [hsat_off, htval, heq, hE]; omega)
      let mMid : RM := { m with
        lengths := st.2.1, offset := m.record.data.end, labels := st.2.2.1,
        data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
          ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩ }
      obtain ⟨res, m1, hrec, hok1, herr1⟩ := record_done_spec mMid hs1 hs3 hcnt fr hfr
      have hrd_settle : dns_message.ReadMessage.run_data m z = (do
          let m2 ← dns_message.ReadMessage.settle m1 res
          ok (t, m2)) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run, hsame, hrec, mMid]
      rcases fr with u | err
      · obtain ⟨hres1, hcomp1⟩ := hok1 rfl; subst hres1
        have hrd : dns_message.ReadMessage.run_data m z = ok (t, m1) := by
          rw [hrd_settle]; simp [dns_message.ReadMessage.settle]
        obtain ⟨_, hout1⟩ := hcomp1.out_eq
        refine ⟨core.num.Usize.saturating_add taken t, m1, st.2.1, by rw [hsat_tk, htval, heq], hL',
          by rw [hloop_base m1 hrd, DnsData.loop_out m1 bytes _ _ hout1],
          fun _ => hcomp1, fun _ h => by cases h⟩
      · obtain ⟨hres1, hm1⟩ := herr1 err rfl; subst hres1; subst hm1
        have hrd : dns_message.ReadMessage.run_data m z =
            ok (t, { mMid with stage := .Done, out := some (.Err err) }) := by
          rw [hrd_settle]; simp [dns_message.ReadMessage.settle]
        refine ⟨core.num.Usize.saturating_add taken t, { mMid with stage := .Done, out := some (.Err err) },
          st.2.1, by rw [hsat_tk, htval, heq], hL',
          by rw [hloop_base _ hrd, DnsData.loop_out _ bytes _ _ rfl],
          (fun h => by cases h), fun e' h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | error _ =>
    intro hne
    rcases hst_r : st.1.result with (_ | _) | err
    · -- `Ok false`: ran out of bytes at `rend` -> `record_done` -> `finish` fails because `left ≠ 0`!
      have ht_all : t.val = rend - m.offset.val := by rw [hopen hst_r, hpartlen]
      have ht_nz : t ≠ 0#usize := fun h => by
        have := congrArg UScalar.val h; rw [ht_all] at this; simp at this; omega
      have ht_val_nz : t.val ≠ 0 := by omega
      have ht_bne : (t != 0#usize) = true := by simp [ht_nz]
      have hsame : core.num.Usize.saturating_add m.offset t = m.record.data.end :=
        UScalar.eq_of_val_eq (by rw [hsat_off, ht_all, hE]; omega)
      have hdr_run : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
          ok (t, .Names 0#u8 left tr st.1, st.2.1, st.2.2.1) := by
        rw [hd]; simp [dns_message.DataRule.run_name, hrun, hst_r]
      let mMid : RM := { m with
        lengths := st.2.1, offset := m.record.data.end, labels := st.2.2.1,
        data := .Names 0#u8 left tr st.1 }
      have hfin : dns_message.DataRule.finish mMid.data = ok (.Err .Rdata) := by
        simp [mMid, dns_message.DataRule.finish, hlnz]
      obtain ⟨res, m1, hrec, -, herr1⟩ := record_done_spec mMid hs1 hs3 hcnt (.Err .Rdata) hfin
      obtain ⟨hres1, hm1⟩ := herr1 .Rdata rfl; subst hres1; subst hm1
      let mErr : RM := { mMid with stage := .Done, out := some (.Err .Rdata) }
      have hrd : dns_message.ReadMessage.run_data m z = ok (t, mErr) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run, hsame, hrec,
          dns_message.ReadMessage.settle, mMid, mErr]
      have hstep : runLoop m bytes taken true =
          runLoop mErr bytes (core.num.Usize.saturating_add taken t) true := by
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        have hf := DnsData.full_data m ho hs
        simp only [full] at hf
        simp [hf, DnsData.get_from bytes taken (by omega), dns_message.ReadMessage.run_stage, hs,
          hrd, ht_nz, ht_val_nz, ht_bne, lift, runLoop, z]
      exact ⟨core.num.Usize.saturating_add taken t, mErr,
        by rw [hstep, DnsData.loop_out mErr bytes _ _ rfl], .Rdata, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd hst_r hne
    · -- `Err err`: `run_name` produces `DataRule.Failed err` -> settles to `Err err`!
      have hlt_off : m.offset.val < st.2.2.2.val :=
        hst_props.2.2 rfl (by intro hnil; have := congrArg List.length hnil; simp at this; omega)
      have ht_val_nz : t.val ≠ 0 := by omega
      have ht_nz : t ≠ 0#usize := fun h => ht_val_nz (by rw [h]; rfl)
      have ht_bne : (t != 0#usize) = true := by simp [ht_nz]
      have hdr_run : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
          ok (t, .Failed err, st.2.1, st.2.2.1) := by
        rw [hd]; simp [dns_message.DataRule.run_name, hrun, hst_r]
      let mErr : RM := { m with
        lengths := st.2.1, offset := core.num.Usize.saturating_add m.offset t,
        labels := st.2.2.1, data := .Failed err, stage := .Done, out := some (.Err err) }
      have hrd : dns_message.ReadMessage.run_data m z = ok (t, mErr) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run,
          dns_message.ReadMessage.settle, mErr]
      have hstep : runLoop m bytes taken true =
          runLoop mErr bytes (core.num.Usize.saturating_add taken t) true := by
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        have hf := DnsData.full_data m ho hs
        simp only [full] at hf
        simp [hf, DnsData.get_from bytes taken (by omega), dns_message.ReadMessage.run_stage, hs,
          hrd, ht_nz, ht_val_nz, ht_bne, lift, runLoop, z]
      exact ⟨core.num.Usize.saturating_add taken t, mErr,
        by rw [hstep, DnsData.loop_out mErr bytes _ _ rfl], err, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `DataRule::Names` with `skip = 0` and any `left` names followed by `tr`:
connects `ReadMessage::run` directly to `Dns.decodeRDataNames` followed by `TailRule`! -/
theorem loop_names_zero_skip (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (tr : dns_message.TailRule) (c : dns_message.Compressed)
    (tailSpec : Nat → Prop)
    (htail_empty : ∀ fr, dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend))
    (htail_nonempty : ∀ (m : RM) (taken : Usize) (sc : dns_message.NameScan),
      m.stage = .Data → m.out = none → m.data = .Names 0#u8 0#u8 tr sc →
      m.record.data.end.val = rend → m.offset.val < rend →
      bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' ((msg.drop m.offset.val).take (rend - m.offset.val)) t taken
          (tailSpec m.offset.val) m.lengths)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max) :
    ∀ (k : Nat) (left : U8), left.val = k →
    ∀ (m : RM) (taken : Usize) (tbl : Dns.Table),
      m.stage = .Data → m.out = none →
      m.data = .Names 0#u8 left tr ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, c⟩ →
      TableRep m.lengths tbl → Prior tbl m.offset.val → 12 ≤ m.offset.val →
      m.record.data.end.val = rend → m.offset.val < rend →
      bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        match Dns.decodeRDataNames wire(msg) (compBool c)
            rend k m.offset.val tbl with
        | .ok (_, p, tbl') =>
          (tailSpec p → t.val = taken.val + (rend - m.offset.val) ∧
            ∃ L', TableRep L' tbl' ∧
              Completed { m with offset := m.record.data.end, lengths := L' } m'
                (.Record (secOf m.section.val) m.record)) ∧
          (¬ tailSpec p → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)
        | .error _ =>
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  have htr_c : ∀ t0, DnsName.tblRead c t0 = (if compBool c then t0 else []) := fun t0 => by
    cases c <;> rfl
  have hex_c : ∀ e0 t0, e0 ++ DnsName.extra c t0 = (if compBool c then e0 else e0 ++ t0) := fun e0 t0 => by
    cases c <;> simp [DnsName.extra, compBool]
  intro k
  induction k with
  | zero =>
    intro left hl m taken tbl hs ho hd hrep hprior h12 hE hlt hdrop hs1 hs3 hcnt
    have hl0 : left = 0#u8 := UScalar.eq_of_val_eq (by simpa using hl)
    subst hl0
    obtain ⟨t, m', hrun, hok, herr⟩ := htail_nonempty m taken _ hs ho hd hE hlt hdrop hs1 hs3 hcnt
    refine ⟨t, m', hrun, ?_⟩
    simp only [Dns.decodeRDataNames, pure, Except.pure]
    refine ⟨fun hts => ?_, herr⟩
    obtain ⟨ht, hcomp⟩ := hok hts
    exact ⟨by simp at ht; omega, m.lengths, hrep, hcomp⟩
  | succ k ih =>
    intro left hl m taken tbl hs ho hd hrep hprior h12 hE hlt hdrop hs1 hs3 hcnt
    have hstep := run_loop_name_step m msg bytes taken rest left tr c tbl rend hs ho hd (by omega)
      hrep hprior h12 hE hlt hlim hmax hdrop hs1 hs3 hcnt
    revert hstep
    cases hdn : Dns.decodeName wire(msg) (DnsName.tblRead c tbl) rend m.offset.val with
    | error err =>
      intro hstep
      obtain ⟨t, m', hrun, herr⟩ := hstep
      refine ⟨t, m', hrun, ?_⟩
      simp only [Dns.decodeRDataNames, ← htr_c, hdn, Bind.bind, Except.bind]
      exact herr
    | ok r =>
      obtain ⟨nm, e, entries⟩ := r
      rintro ⟨hmore, hend⟩
      have hbounds : m.offset.val < e ∧ e ≤ rend := by
        have hp0 : Prior (DnsName.tblRead c tbl) m.offset.val := by
          cases c
          · exact hprior
          · intro x hx; simp [DnsName.tblRead] at hx
        have h := decodeName_bounds wire(msg) _ rend m.offset.val h12 hp0 nm e entries hdn
        exact ⟨h.1, h.2.1⟩
      by_cases her : e < rend
      · obtain ⟨t1, o1, L1, B1, ht1, ho1, hrep1, hprior1, hstep1⟩ := hmore her
        have hsub : (core.num.U8.saturating_sub left 1#u8).val = k := by
          rw [DnsName.u8_sat_sub_val, hl]; simp
        have hdrop1 : bytes.val.drop t1.val = (msg.drop o1.val).take (rend - o1.val) ++ rest := by
          rw [ht1, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by simp; omega),
            List.drop_take, List.drop_drop, show m.offset.val + (e - m.offset.val) = e by omega,
            show rend - m.offset.val - (e - m.offset.val) = rend - e by omega, ho1]
        obtain ⟨tf, mf, hloop, hout⟩ := ih (core.num.U8.saturating_sub left 1#u8) hsub
          { m with
            lengths := L1, offset := o1, labels := B1,
            data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, c⟩ } t1 (entries ++ DnsName.extra c tbl)
          hs ho rfl hrep1 (by simp only; rw [ho1]; exact hprior1) (by simp only; omega) hE (by simp only; omega) hdrop1 hs1 hs3 hcnt
        refine ⟨tf, mf, by rw [hstep1, hloop], ?_⟩
        simp only [Dns.decodeRDataNames, ← htr_c, ← hex_c, hdn, Bind.bind, Except.bind]
        simp only [ho1] at hout
        revert hout
        cases Dns.decodeRDataNames wire(msg) (compBool c) rend k e (entries ++ DnsName.extra c tbl) with
        | error _ => exact id
        | ok r2 =>
          obtain ⟨ns, p, tbl2⟩ := r2
          rintro ⟨hok2, herr2⟩
          refine ⟨fun hts => ?_, herr2⟩
          obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok2 hts
          exact ⟨by omega, L2, hrep2, hcomp2⟩
      · have heq : e = rend := by omega
        have hsub : (core.num.U8.saturating_sub left 1#u8).val = k := by
          rw [DnsName.u8_sat_sub_val, hl]; simp
        cases k with
        | zero =>
          have hsub0 : core.num.U8.saturating_sub left 1#u8 = 0#u8 :=
            UScalar.eq_of_val_eq (by simpa using hsub)
          obtain ⟨fr, hfr⟩ := tail_finish_ok tr
          have hfin : dns_message.DataRule.finish (.Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩) = ok fr := by
            simp [dns_message.DataRule.finish, hsub0, hfr]
          obtain ⟨t1, m', L1, ht1, hrep1, hrun1, hok1, herr1⟩ := hend heq fr hfin
          refine ⟨t1, m', hrun1, ?_⟩
          simp only [Dns.decodeRDataNames, ← htr_c, ← hex_c, hdn, Bind.bind, Except.bind, pure, Except.pure, heq]
          rcases fr with u | err
          · have hts : tailSpec rend := (htail_empty (.Ok ()) hfr).mp rfl
            exact ⟨fun _ => ⟨ht1, L1, hrep1, hok1 rfl⟩, fun h => absurd hts h⟩
          · have hnts : ¬ tailSpec rend := fun h => by
              have := (htail_empty (.Err err) hfr).mpr h; cases this
            exact ⟨fun h => absurd h hnts, fun _ => ⟨err, herr1 err rfl⟩⟩
        | succ k' =>
          have hsubnz : core.num.U8.saturating_sub left 1#u8 ≠ 0#u8 := fun h => by
            rw [h] at hsub; simp at hsub
          have hfin : dns_message.DataRule.finish (.Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩) = ok (.Err .Rdata) := by
            simp [dns_message.DataRule.finish, hsubnz]
          obtain ⟨t1, m', L1, ht1, -, hrun1, -, herr1⟩ := hend heq (.Err .Rdata) hfin
          refine ⟨t1, m', hrun1, ?_⟩
          have hfail : ∀ t0, Dns.decodeName wire(msg) t0 rend rend = .error .nameOutOfBounds := fun t0 => by
            rw [DnsName.decodeName_eq, Dns.readLabels]; simp
          simp only [Dns.decodeRDataNames, ← htr_c, hdn, Bind.bind, Except.bind, heq, hfail]
          exact ⟨.Rdata, herr1 .Rdata rfl⟩

/-- `DataRule::Names` with arbitrary `skip` followed by `left` names and `tr`. -/
theorem loop_names_gen (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (skip left : U8) (tr : dns_message.TailRule) (c : dns_message.Compressed)
    (tailSpec : Nat → Prop)
    (htail_empty : ∀ fr, dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend))
    (htail_nonempty : ∀ (m : RM) (taken : Usize) (sc : dns_message.NameScan),
      m.stage = .Data → m.out = none → m.data = .Names 0#u8 0#u8 tr sc →
      m.record.data.end.val = rend → m.offset.val < rend →
      bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' ((msg.drop m.offset.val).take (rend - m.offset.val)) t taken
          (tailSpec m.offset.val) m.lengths)
    (m : RM) (taken : Usize) (tbl : Dns.Table) (s0 : Usize)
    (hs0 : s0.val = m.offset.val + skip.val)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hd : m.data = .Names skip left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      if m.offset.val + skip.val ≤ rend then
        match Dns.decodeRDataNames wire(msg) (compBool c)
            rend left.val (m.offset.val + skip.val) tbl with
        | .ok (_, p, tbl') =>
          (tailSpec p → t.val = taken.val + (rend - m.offset.val) ∧
            ∃ L', TableRep L' tbl' ∧
              Completed { m with offset := m.record.data.end, lengths := L' } m'
                (.Record (secOf m.section.val) m.record)) ∧
          (¬ tailSpec p → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)
        | .error _ =>
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
      else
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  by_cases hsk0 : skip = 0#u8
  · subst hsk0
    have hs0e : s0 = m.offset := UScalar.eq_of_val_eq (by simpa using hs0)
    subst hs0e
    obtain ⟨t, m', hrun, hout⟩ := loop_names_zero_skip msg bytes rest rend tr c tailSpec
      htail_empty htail_nonempty hlim hmax left.val left rfl m taken tbl hs ho hd hrep hprior
      h12 hE hlt hdrop hs1 hs3 hcnt
    refine ⟨t, m', hrun, ?_⟩
    simp only [show (0#u8 : U8).val = 0 from rfl, Nat.add_zero, show m.offset.val ≤ rend by omega, ↓reduceIte]
    exact hout
  · have hskpos : 0 < skip.val := by
      rcases Nat.eq_zero_or_pos skip.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hsk0
      · exact h
    let y := (msg.drop m.offset.val).take (rend - m.offset.val)
    have hylen : y.length = rend - m.offset.val := by simp [y]; omega
    let rl : Usize := UScalar.cast .Usize skip
    have hrlv : rl.val = skip.val := u8_to_usize_val skip
    have hrl : dns_message.DataRule.run_length m.data = ok rl := by
      rw [hd]
      have hne0 : rl ≠ 0#usize := fun h => by
        have := congrArg UScalar.val h; rw [hrlv] at this; simp at this; omega
      simp [dns_message.DataRule.run_length, hsk0, lift, rl, hne0]
    let cnt := min skip.val y.length
    have hcnt0 : 0 < cnt := by simp only [cnt]; omega
    have hsk255 : skip.val < 256 := by scalar_tac
    let sk1 : U8 := mkU8 (skip.val - (cnt - 1))
    have hsk1v : sk1.val = skip.val - (cnt - 1) := mkU8_val _ (by omega)
    have hsk1nz : sk1 ≠ 0#u8 := fun h => by
      have := congrArg UScalar.val h; rw [hsk1v] at this; simp at this; omega
    let sk2 : U8 := core.num.U8.saturating_sub sk1 1#u8
    have hsk2v : sk2.val = skip.val - cnt := by rw [DnsName.u8_sat_sub_val, hsk1v]; simp; omega
    have hsk_fn : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip m.data sk =
          ok (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) := by
      intro sk hsk
      have heq : core.num.U8.saturating_sub skip (UScalar.cast .U8 sk) = sk1 := by
        apply UScalar.eq_of_val_eq
        rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk, hrlv]; omega), hsk, hrlv, hsk1v]
      rw [hd]; simp [dns_message.DataRule.skip, hsk0, lift, heq]
    have hpb : ∀ (x : U8) (o : Usize),
        dns_message.DataRule.plain_byte (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) x o =
          ok (.Ok (), .Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) := by
      intro x o; simp [dns_message.DataRule.plain_byte, hsk1nz, lift, sk2]
    have hna_gen : ∀ (sk l : U8) (t : dns_message.TailRule) (sc : dns_message.NameScan),
        sk ≠ 0#u8 → dns_message.DataRule.at_name (.Names sk l t sc) = ok false := by
      intro sk l t sc hne; simp only [dns_message.DataRule.at_name]; split
      · exact absurd rfl hne
      · rfl
    have hna : dns_message.DataRule.at_name m.data = ok false := by rw [hd]; exact hna_gen _ _ _ _ hsk0
    have hna1 : dns_message.DataRule.at_name (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok false :=
      hna_gen _ _ _ _ hsk1nz
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    by_cases hlt_sk : m.offset.val + skip.val < rend
    · have hcnt_eq : cnt = skip.val := Nat.min_eq_left (by omega)
      have hsk2z : sk2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk2v, hcnt_eq]; simp)
      obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
        (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
        (by simp only; rw [hi30]; omega)
        (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.1
        (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hE]; omega)
      simp only at hvv
      have hvs0 : v = s0 := UScalar.eq_of_val_eq (by rw [hvv, hi30, hcnt_eq, hs0]; omega)
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) _ hs ho hdrop
        (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
          rw [this]; simpa [hrlv] using hm1)
      have hcnt_rl : min rl.val y.length = skip.val := by rw [hrlv]; exact hcnt_eq
      have hdrop1 : bytes.val.drop t1.val = (msg.drop v.val).take (rend - v.val) ++ rest := by
        rw [ht1, hcnt_rl, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by rw [hylen]; omega),
          List.drop_take, List.drop_drop, show v.val = m.offset.val + skip.val by omega,
          show rend - m.offset.val - skip.val = rend - (m.offset.val + skip.val) by omega]
      obtain ⟨tf, mf, hloop, hout⟩ := loop_names_zero_skip msg bytes rest rend tr c tailSpec
        htail_empty htail_nonempty hlim hmax left.val left rfl
        { m with offset := v, data := .Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
        t1 tbl hs ho (by rw [hsk2z, hvs0]) hrep (fun e he => by simp only; have := hprior e he; omega)
        (by simp only; omega) hE (by simp only; omega) hdrop1 hs1 hs3 hcnt
      refine ⟨tf, mf, by rw [hstep, hloop], ?_⟩
      simp only [show m.offset.val + skip.val ≤ rend by omega, ↓reduceIte]
      simp only [show v.val = m.offset.val + skip.val by omega] at hout
      revert hout
      cases Dns.decodeRDataNames wire(msg) (compBool c) rend left.val (m.offset.val + skip.val) tbl with
      | error _ => exact id
      | ok r2 =>
        obtain ⟨ns, p, tbl2⟩ := r2
        rintro ⟨hok2, herr2⟩
        refine ⟨fun hts => ?_, herr2⟩
        obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok2 hts
        exact ⟨by rw [htf, ht1, hcnt_rl]; omega, L2, hrep2, hcomp2⟩
    · by_cases heq_sk : m.offset.val + skip.val = rend
      · have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
        have hsk2z : sk2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk2v, hcnt_eq, hylen]; simp; omega)
        cases hlf : left.val with
        | zero =>
          have hlf0 : left = 0#u8 := UScalar.eq_of_val_eq (by simpa using hlf)
          obtain ⟨fr, hfr⟩ := tail_finish_ok tr
          have hfin : dns_message.DataRule.finish (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok fr := by
            simp [dns_message.DataRule.finish, hsk2z, hlf0, hfr]
          obtain ⟨m1, hm1, hok1, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
            (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
            (by simp only; rw [hi30]; omega)
            (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.2
            (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt fr hfin
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) m1 hs ho hdrop
            (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm1)
          rcases fr with u | err
          · have hcomp := hok1 rfl
            obtain ⟨_, hout1⟩ := hcomp.out_eq
            have hts : tailSpec rend := (htail_empty (.Ok ()) hfr).mp rfl
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
            simp only [heq_sk, le_refl, ↓reduceIte, Dns.decodeRDataNames, pure, Except.pure]
            exact ⟨fun _ => ⟨by rw [ht1, hrlv, show min skip.val y.length = y.length from hcnt_eq, hylen], m.lengths, hrep, hcomp⟩, fun h => absurd hts h⟩
          · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 err rfl
            have hnts : ¬ tailSpec rend := fun h => by
              have := (htail_empty (.Err err) hfr).mpr h; cases this
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
            simp only [heq_sk, le_refl, ↓reduceIte, Dns.decodeRDataNames, pure, Except.pure]
            exact ⟨fun h => absurd h hnts, fun _ => ⟨err, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩
        | succ k' =>
          have hlfnz : left ≠ 0#u8 := fun h => by rw [h] at hlf; simp at hlf
          have hfin : dns_message.DataRule.finish (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok (.Err .Rdata) := by
            simp [dns_message.DataRule.finish, hsk2z, hlfnz]
          obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
            (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
            (by simp only; rw [hi30]; omega)
            (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.2
            (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
          obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) m1 hs ho hdrop
            (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm1)
          have hfail : Dns.decodeName wire(msg) (if compBool c then tbl else []) rend rend =
              .error .nameOutOfBounds := by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
          simp only [heq_sk, le_refl, ↓reduceIte, Dns.decodeRDataNames, hfail, Bind.bind, Except.bind]
          exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
      · -- `m.offset.val + skip.val > rend`: runs out of bytes before skip finishes!
        have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
        have hsk2nz : sk2 ≠ 0#u8 := fun h => by
          have := congrArg UScalar.val h; rw [hsk2v, hcnt_eq, hylen] at this; simp at this; omega
        have hfin : dns_message.DataRule.finish (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok (.Err .Rdata) := by
          simp [dns_message.DataRule.finish, hsk2nz]
        obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
          (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
          (by simp only; rw [hi30]; omega)
          (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
        obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) m1 hs ho hdrop
          (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv] using hm1)
        refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
        simp only [show ¬ m.offset.val + skip.val ≤ rend by omega, ↓reduceIte]
        exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩

/-! ## `DataRule::A6` and `DataRule::Naptr` -/

theorem loop_a6 (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (tbl : Dns.Table)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .A6)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      match Dns.decodeExtension wire(msg) true tbl .a6 m.offset.val rend with
      | .ok (_, tbl') =>
        t.val = taken.val + (rend - m.offset.val) ∧
        ∃ L', TableRep L' tbl' ∧
          Completed { m with offset := m.record.data.end, lengths := L' } m'
            (.Record (secOf m.section.val) m.record)
      | .error _ =>
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  let y := (msg.drop m.offset.val).take (rend - m.offset.val)
  have hylen : y.length = rend - m.offset.val := by simp [y]; omega
  have hcons := DnsName.window_cons msg m.offset.val rend hlt hlim
  obtain ⟨b0, hb0⟩ : ∃ b0, msg[m.offset.val]! = b0 := ⟨_, rfl⟩
  rw [hb0] at hcons
  have hob0 : Dns.octet wire(msg) m.offset.val = b0.val := by
    rw [← hb0]; exact DnsName.octet_wire msg m.offset.val (by omega)
  have hy_eq : y = b0 :: (msg.drop (m.offset.val + 1)).take (rend - (m.offset.val + 1)) := hcons
  have h1min : min (1#usize).val y.length = 1 := by show min 1 y.length = 1; omega
  by_cases h128 : 128 < b0.val
  · have hgt : b0 > 128#u8 := by simp only [GT.gt, UScalar.lt_equiv]; exact h128
    have hpb : dns_message.DataRule.plain_byte .A6 b0 m.offset = ok (.Err .Rdata, .A6) := by
      simp [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte, hgt]
    have hb := data_byte_of_plain .A6 _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
    obtain ⟨mErr, hrb, hErrP⟩ : ∃ mErr : RM,
        rbyte { m with data := .A6 } b0 = ok mErr ∧
        (mErr.out = some (.Err .Rdata) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
          mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
      ⟨_, (rbyte_plain { m with data := .A6 } b0 (.Failed .Rdata) hs ho (by simp only; omega) hb).1 .Rdata rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize .A6 mErr hs ho hdrop
      (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) (by rw [hd]; rfl)
      (by rw [hd]; simp [dns_message.DataRule.run_length]) (by decide)
      (fun sk _ => by rw [hd]; rfl)
      (fun i3 hi3 => by
        have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
        have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by
          simp [h1min, hy_eq]
        rw [hi, h0]; exact hrb)
    refine ⟨t1, mErr, by rw [hstep, DnsData.loop_out mErr bytes t1 _ hErrP.1], ?_⟩
    simp only [Dns.decodeExtension, Dns.extensionLayout, hob0, h128, or_true, ↓reduceIte,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨.Rdata, hErrP⟩
  · have hle128 : b0.val ≤ 128 := by omega
    have hngt : ¬ (b0 > 128#u8) := by
      simp only [GT.gt, UScalar.lt_equiv, show (128#u8 : U8).val = 128 from rfl]; omega
    obtain ⟨q8, hq8, hq8v⟩ := Library.ok_of_spec (U8.div_spec (x := b0) (y := 8#u8) (by decide))
    have hq8v' : q8.val = b0.val / 8 := by simpa using hq8v
    obtain ⟨suf, hsuf, hsufv⟩ := Library.ok_of_spec (U8.sub_spec (x := 16#u8) (y := q8) (by
      rw [hq8v']; simp; omega))
    have hsufv' : suf.val = 16 - b0.val / 8 := by simpa [hq8v'] using hsufv.1
    have harith : 1 + (128 - b0.val + 7) / 8 = 1 + suf.val := by omega
    obtain ⟨off1, hoff1, hoff1v⟩ := Library.ok_of_spec (Usize.add_spec (x := 1#usize)
      (y := UScalar.cast .Usize suf) (by rw [u8_to_usize_val]; scalar_tac))
    have hoff1v' : off1.val = 1 + suf.val := by rw [hoff1v, u8_to_usize_val]; rfl
    obtain ⟨nm, hnm, hnmv⟩ := DnsName.usize_add_some m.offset off1 (by rw [hoff1v']; omega)
    let lf : U8 := if b0 = 0#u8 then 0#u8 else 1#u8
    have hlfv : lf.val = if b0.val = 0 then 0 else 1 := by
      by_cases h0 : b0 = 0#u8
      · subst h0; rfl
      · have : b0.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
        simp [lf, h0, this]
    have hpb : dns_message.DataRule.plain_byte .A6 b0 m.offset =
        ok (.Ok (), .Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) := by
      simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte, hngt, ↓reduceIte,
        hq8, bind_ok, hsuf, lift, hoff1, hnm, dns_message.NameScan.new, lf]
      by_cases h0 : b0 = 0#u8 <;> simp [h0]
    have hb := data_byte_of_plain .A6 _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
    by_cases hlt1 : m.offset.val + 1 < rend
    · obtain ⟨o1, ho1, hm1⟩ := (rbyte_plain { m with data := .A6 } b0
        (.Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) hs ho
        (by simp only; omega) hb).2.1 (fun _ h => by cases h) (by simp only; omega)
      simp only at ho1
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize .A6 _ hs ho hdrop
        (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) (by rw [hd]; rfl)
        (by rw [hd]; simp [dns_message.DataRule.run_length]) (by decide)
        (fun sk _ => by rw [hd]; rfl)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      have hdrop1 : bytes.val.drop t1.val = (msg.drop o1.val).take (rend - o1.val) ++ rest := by
        rw [ht1, h1min, ← List.drop_drop, hdrop,
          hcons, List.cons_append, List.drop_succ_cons, List.drop_zero, ho1]
      obtain ⟨tf, mf, hloop, hout⟩ := loop_names_gen msg bytes rest rend suf lf (.Fixed 0#u8) .Refused
        (fun p => p = rend)
        (fun fr hfr => by
          simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
        (fun m0 tk0 sc0 hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 => by
          obtain ⟨t', m'', hrun', hout'⟩ := tail_fixed_spec m0 bytes tk0
            ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest 0#u8 sc0 hs0 ho0 hd0 hdr0
            (by simp; omega) (by rw [hE0]; simp; omega) (by simp; omega) hs10 hs30 hcnt0
          refine ⟨t', m'', hrun', ?_, ?_⟩
          · intro h; omega
          · intro _; exact hout'.2 (by simp; omega))
        { m with offset := o1, data := .Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩ }
        t1 tbl nm (by simp only; omega) hs ho rfl hrep (fun e he => by simp only; have := hprior e he; omega)
        (by simp only; omega) hE (by simp only; omega) hlim (by omega) hdrop1 hs1 hs3 hcnt
      refine ⟨tf, mf, by rw [hstep, hloop], ?_⟩
      simp only [Dns.decodeExtension, Dns.extensionLayout, hob0, show ¬ (m.offset.val = rend ∨ b0.val > 128) by omega,
        ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, harith, Dns.RDataFormat.legacy, Bool.and_false]
      rw [show m.offset.val + (1 + suf.val) = o1.val + suf.val by omega, ← hlfv]
      by_cases hfit : o1.val + suf.val ≤ rend
      · simp only [show ¬ o1.val + suf.val > rend by omega, hfit, ↓reduceIte, compBool] at hout ⊢
        revert hout
        cases Dns.decodeRDataNames wire(msg) false rend lf.val (o1.val + suf.val) tbl with
        | error _ => exact id
        | ok r2 =>
          obtain ⟨ns, p, tbl2⟩ := r2
          rintro ⟨hok2, herr2⟩
          by_cases hpe : p = rend
          · simp only [Dns.expectEnd, hpe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok2 hpe
            exact ⟨by rw [htf, ht1, h1min]; omega, L2, hrep2, hcomp2⟩
          · simp only [Dns.expectEnd, hpe, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
            exact herr2 hpe
      · simp only [show o1.val + suf.val > rend by omega, hfit, ↓reduceIte] at hout ⊢
        exact hout
    · -- `rend = m.offset.val + 1`: only 1 byte of A6 RDATA -> fails!
      have hrend1 : rend = m.offset.val + 1 := by omega
      have hfin : dns_message.DataRule.finish (.Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) =
          ok (.Err .Rdata) := by
        by_cases h0 : b0 = 0#u8
        · have hs16 : suf ≠ 0#u8 := fun h => by rw [h, h0] at hsufv'; simp at hsufv'
          simp [dns_message.DataRule.finish, hs16]
        · have hl1 : lf ≠ 0#u8 := by simp [lf, h0]
          by_cases hs0 : suf = 0#u8 <;> simp [dns_message.DataRule.finish, hs0, hl1]
      obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with data := .A6 } b0
        (.Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) hs ho
        (by simp only; omega) hb).2.2 (fun _ h => by cases h) (by simp only; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
      obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize .A6 m1 hs ho hdrop
        (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) (by rw [hd]; rfl)
        (by rw [hd]; simp [dns_message.DataRule.run_length]) (by decide)
        (fun sk _ => by rw [hd]; rfl)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
      simp only [Dns.decodeExtension, Dns.extensionLayout, hob0, show ¬ (m.offset.val = rend ∨ b0.val > 128) by omega,
        ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, harith, Dns.RDataFormat.legacy, Bool.and_false]
      by_cases h0 : b0.val = 0
      · have hgt1 : m.offset.val + (1 + suf.val) > rend := by omega
        simp only [hgt1, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
        exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
      · by_cases hs0 : suf.val = 0
        · have hfail : Dns.decodeName wire(msg) [] rend rend = .error .nameOutOfBounds := by
            rw [DnsName.decodeName_eq, Dns.readLabels]; simp
          have hreq : m.offset.val + (1 + suf.val) = rend := by omega
          simp only [hreq, show ¬ rend > rend by omega, h0, ↓reduceIte,
            Dns.decodeRDataNames, Bool.false_eq_true, hfail, Bind.bind, Except.bind]
          exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
        · have hgt1 : m.offset.val + (1 + suf.val) > rend := by omega
          simp only [hgt1, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
          exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩

/-- One character-string step inside `DataRule::Naptr` (for string `st ∈ {0, 1, 2}`). -/
theorem loop_naptr_str (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (s : U8) (hs_lt : s.val < 3)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Naptr 0#u8 0#u8 s)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    match Dns.decodeCharString wire(msg) rend m.offset.val with
    | .error _ =>
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
    | .ok (_, p) =>
      (p = rend →
        ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) ∧
      (p < rend →
        ∃ (t1 o1 : Usize) (s1 : U8), t1.val = taken.val + (p - m.offset.val) ∧ o1.val = p ∧
          s1.val = s.val + 1 ∧
          runLoop m bytes taken true = runLoop { m with
            offset := o1,
            data := if s.val = 2 then .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
                    else .Naptr 0#u8 0#u8 s1 } bytes t1 true) := by
  let y := (msg.drop m.offset.val).take (rend - m.offset.val)
  have hylen : y.length = rend - m.offset.val := by simp [y]; omega
  have hcons := DnsName.window_cons msg m.offset.val rend hlt hlim
  obtain ⟨b0, hb0⟩ : ∃ b0, msg[m.offset.val]! = b0 := ⟨_, rfl⟩
  rw [hb0] at hcons
  have hob0 : Dns.octet wire(msg) m.offset.val = b0.val := by
    rw [← hb0]; exact DnsName.octet_wire msg m.offset.val (by omega)
  have hy_eq : y = b0 :: (msg.drop (m.offset.val + 1)).take (rend - (m.offset.val + 1)) := hcons
  let s1 := core.num.U8.saturating_add s 1#u8
  have hs1v : s1.val = s.val + 1 := by
    rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq]; omega
  have hsk0 : dns_message.DataRule.skip (.Naptr 0#u8 0#u8 s) 0#usize = ok (.Naptr 0#u8 0#u8 s) := by
    have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
      UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
    simp [dns_message.DataRule.skip, lift, hss0]
  have hrl1 : dns_message.DataRule.run_length (.Naptr 0#u8 0#u8 s) = ok 1#usize := by
    simp [dns_message.DataRule.run_length]
  have h1min : min (1#usize).val y.length = 1 := by show min 1 y.length = 1; omega
  by_cases hb0z : b0 = 0#u8
  · -- Empty string: `p = m.offset.val + 1`.
    have hb0v : b0.val = 0 := by rw [hb0z]; rfl
    have hcs : Dns.decodeCharString wire(msg) rend m.offset.val = .ok ([], m.offset.val + 1) := by
      simp [Dns.decodeCharString, hlt, hob0, hb0v, show m.offset.val + 1 ≤ rend by omega, Dns.slice]
    rw [hcs]
    obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some m.offset (by omega)
    let rNext : dns_message.DataRule :=
      if s.val = 2 then .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
      else .Naptr 0#u8 0#u8 s1
    have hpb : dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 s) b0 m.offset = ok (.Ok (), rNext) := by
      by_cases hs2 : s.val = 2
      · have hs13 : s1 = 3#u8 := UScalar.eq_of_val_eq (by rw [hs1v, hs2]; rfl)
        simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb0z,
          s1, hs13, ho1, core.option.Option.ok_or, Library.result_branch_ok, dns_message.NameScan.new,
          rNext, hs2]
      · have hs13 : s1 ≠ 3#u8 := fun h => hs2 (by
          have := congrArg UScalar.val h; rw [hs1v] at this; simp at this; omega)
        simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb0z,
          s1, hs13, rNext, hs2]
    have hb := data_byte_of_plain _ _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
    constructor
    · intro hpe
      have hfin : dns_message.DataRule.finish rNext = ok (.Err .Rdata) := by
        by_cases hs2 : s.val = 2 <;> simp [rNext, hs2, dns_message.DataRule.finish]
      obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0 rNext hs ho
        (by simp only; omega) hb).2.2 (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
        (by simp only; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
      obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) m1
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      exact ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
        .Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
    · intro hlt1
      obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0 rNext hs ho
        (by simp only; omega) hb).2.1 (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
        (by simp only; omega)
      simp only at hvv
      have hvo : v = o1 := UScalar.eq_of_val_eq (by rw [hvv, ho1v])
      subst hvo
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) _
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      exact ⟨t1, v, s1, by rw [ht1, h1min]; omega, ho1v, hs1v, hstep⟩
  · -- Non-empty string (`b0.val > 0`): 1 byte length, then `min b0.val (rend - offset - 1)` bytes payload!
    have hb0pos : 0 < b0.val := by
      rcases Nat.eq_zero_or_pos b0.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hb0z
      · exact h
    have hpb0 : dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 s) b0 m.offset =
        ok (.Ok (), .Naptr 0#u8 b0 s1) := by
      simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb0z, s1]
    have hb0_rule := data_byte_of_plain _ _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb0
    by_cases hlt1 : m.offset.val + 1 < rend
    · obtain ⟨o1, ho1v, hm1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0 (.Naptr 0#u8 b0 s1)
        hs ho (by simp only; omega) hb0_rule).2.1 (fun _ h => by cases h) (by simp only; omega)
      simp only at ho1v
      obtain ⟨t1, ht1, hstep1⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) _
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      let y1 := (msg.drop (m.offset.val + 1)).take (rend - (m.offset.val + 1))
      have hy1len : y1.length = rend - (m.offset.val + 1) := by simp [y1]; omega
      have hdrop1 : bytes.val.drop t1.val = y1 ++ rest := by
        rw [ht1, h1min, ← List.drop_drop, hdrop,
          hcons, List.cons_append, List.drop_succ_cons, List.drop_zero]
      let rl : Usize := UScalar.cast .Usize b0
      have hrlv : rl.val = b0.val := u8_to_usize_val b0
      have hrl_b0 : dns_message.DataRule.run_length (.Naptr 0#u8 b0 s1) = ok rl := by
        have hne0 : rl ≠ 0#usize := fun h => by
          have := congrArg UScalar.val h; rw [hrlv] at this; simp at this; omega
        simp [dns_message.DataRule.run_length, rl, hne0]
      let cnt := min b0.val y1.length
      have hcnt0 : 0 < cnt := by simp only [cnt]; omega
      have hb0255 : b0.val < 256 := by scalar_tac
      let b1 : U8 := mkU8 (b0.val - (cnt - 1))
      have hb1v : b1.val = b0.val - (cnt - 1) := mkU8_val _ (by omega)
      have hb1nz : b1 ≠ 0#u8 := fun h => by
        have := congrArg UScalar.val h; rw [hb1v] at this; simp at this; omega
      have hsk_b0 : ∀ sk : Usize, sk.val = min rl.val y1.length - 1 →
          dns_message.DataRule.skip (.Naptr 0#u8 b0 s1) sk = ok (.Naptr 0#u8 b1 s1) := by
        intro sk hsk
        have heq : core.num.U8.saturating_sub b0 (UScalar.cast .U8 sk) = b1 := by
          apply UScalar.eq_of_val_eq
          rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk, hrlv]; omega), hsk, hrlv, hb1v]
        simp [dns_message.DataRule.skip, lift, heq]
      obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = o1.val + (cnt - 1) :=
        ⟨mkUsize (o1.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
      by_cases hfit : m.offset.val + 1 + b0.val ≤ rend
      · have hcs : Dns.decodeCharString wire(msg) rend m.offset.val =
            .ok (Dns.slice wire(msg) (m.offset.val + 1) b0.val, m.offset.val + 1 + b0.val) := by
          simp [Dns.decodeCharString, hlt, hob0, hfit]
        rw [hcs]
        have hcnt_eq : cnt = b0.val := Nat.min_eq_left (by omega)
        have hb1_1 : b1 = 1#u8 := UScalar.eq_of_val_eq (by rw [hb1v, hcnt_eq]; show _ = 1; omega)
        obtain ⟨o2, ho2, ho2v⟩ := DnsData.usize_succ_some i30 (by omega)
        let rNext : dns_message.DataRule :=
          if s.val = 2 then .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o2, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
          else .Naptr 0#u8 0#u8 s1
        have hpb2 : ∀ x : U8, dns_message.DataRule.plain_byte (.Naptr 0#u8 b1 s1) x i30 = ok (.Ok (), rNext) := by
          intro x
          have hsub0 : core.num.U8.saturating_sub b1 1#u8 = 0#u8 := by rw [hb1_1]; decide
          by_cases hs2 : s.val = 2
          · have hs13 : s1 = 3#u8 := UScalar.eq_of_val_eq (by rw [hs1v, hs2]; rfl)
            simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb1nz,
              hsub0, hs13, ho2, core.option.Option.ok_or, Library.result_branch_ok,
              dns_message.NameScan.new, rNext, hs2]
          · have hs13 : s1 ≠ 3#u8 := fun h => hs2 (by
              have := congrArg UScalar.val h; rw [hs1v] at this; simp at this; omega)
            simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb1nz,
              hsub0, hs13, rNext, hs2]
        have hb2 := data_byte_of_plain _ _ (y1[cnt - 1]'(by omega)) i30 m.lengths m.labels
          (fun _ h => by cases h) rfl _ (hpb2 _)
        constructor
        · intro hpe
          have hfin : dns_message.DataRule.finish rNext = ok (.Err .Rdata) := by
            by_cases hs2 : s.val = 2 <;> simp [rNext, hs2, dns_message.DataRule.finish]
          obtain ⟨m2, hm2, -, herr2⟩ := (rbyte_plain { m with offset := i30, data := .Naptr 0#u8 b1 s1 }
            (y1[cnt - 1]'(by omega)) rNext hs ho (by simp only; rw [hi30]; omega) hb2).2.2
            (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
            (by simp only; rw [hi30, hcnt_eq, ho1v, hE]; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
          obtain ⟨hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩ := herr2 .Rdata rfl
          obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := o1, data := .Naptr 0#u8 b0 s1 }
            bytes t1 y1 rest rl (.Naptr 0#u8 b1 s1) m2 hs ho hdrop1 (by omega)
            (by simp only; rw [hE, hy1len, ho1v]; omega) (by simp only; rw [hy1len, ho1v]; omega)
            rfl hrl_b0 (by omega) hsk_b0
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm2)
          exact ⟨t2, m2, by rw [hstep1, hstep2, DnsData.loop_out m2 bytes t2 _ hout2],
            .Rdata, hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩
        · intro hplt
          obtain ⟨v, hvv, hm2⟩ := (rbyte_plain { m with offset := i30, data := .Naptr 0#u8 b1 s1 }
            (y1[cnt - 1]'(by omega)) rNext hs ho (by simp only; rw [hi30]; omega) hb2).2.1
            (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
            (by simp only; rw [hi30, hcnt_eq, ho1v, hE]; omega)
          simp only at hvv
          have hvo2 : v = o2 := UScalar.eq_of_val_eq (by rw [hvv, ho2v])
          subst hvo2
          obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := o1, data := .Naptr 0#u8 b0 s1 }
            bytes t1 y1 rest rl (.Naptr 0#u8 b1 s1) _ hs ho hdrop1 (by omega)
            (by simp only; rw [hE, hy1len, ho1v]; omega) (by simp only; rw [hy1len, ho1v]; omega)
            rfl hrl_b0 (by omega) hsk_b0
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm2)
          exact ⟨t2, v, s1,
            by rw [ht2, ht1, hrlv, show min b0.val y1.length = b0.val from hcnt_eq, h1min]; omega,
            by rw [ho2v, hi30, ho1v, hcnt_eq]; omega, hs1v, by rw [hstep1, hstep2]⟩
      · -- String runs past `rend`!
        have hcs : Dns.decodeCharString wire(msg) rend m.offset.val = .error .characterStringPastEnd := by
          simp [Dns.decodeCharString, hlt, hob0, hfit]
        rw [hcs]
        have hcnt_eq : cnt = y1.length := Nat.min_eq_right (by omega)
        let b2 := core.num.U8.saturating_sub b1 1#u8
        have hb2nz : b2 ≠ 0#u8 := fun h => by
          have := congrArg UScalar.val h; rw [DnsName.u8_sat_sub_val, hb1v, hcnt_eq, hy1len] at this
          simp at this; omega
        have hpb2 : ∀ x : U8, dns_message.DataRule.plain_byte (.Naptr 0#u8 b1 s1) x i30 =
            ok (.Ok (), .Naptr 0#u8 b2 s1) := by
          intro x; simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb1nz, b2, hb2nz]
        have hb2 := data_byte_of_plain _ _ (y1[cnt - 1]'(by omega)) i30 m.lengths m.labels
          (fun _ h => by cases h) rfl _ (hpb2 _)
        obtain ⟨m2, hm2, -, herr2⟩ := (rbyte_plain { m with offset := i30, data := .Naptr 0#u8 b1 s1 }
          (y1[cnt - 1]'(by omega)) (.Naptr 0#u8 b2 s1) hs ho (by simp only; rw [hi30]; omega) hb2).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hy1len, ho1v, hE]; omega) hs1 hs3 hcnt
          (.Err .Rdata) rfl
        obtain ⟨hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩ := herr2 .Rdata rfl
        obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := o1, data := .Naptr 0#u8 b0 s1 }
          bytes t1 y1 rest rl (.Naptr 0#u8 b1 s1) m2 hs ho hdrop1 (by omega)
          (by simp only; rw [hE, hy1len, ho1v]; omega) (by simp only; rw [hy1len, ho1v]; omega)
          rfl hrl_b0 (by omega) hsk_b0
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv] using hm2)
        exact ⟨t2, m2, by rw [hstep1, hstep2, DnsData.loop_out m2 bytes t2 _ hout2],
          .Rdata, hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩
    · -- Only 1 byte left (`rend = offset + 1`), but `b0 > 0` -> string runs past end!
      have hcs : Dns.decodeCharString wire(msg) rend m.offset.val = .error .characterStringPastEnd := by
        simp [Dns.decodeCharString, hlt, hob0, show ¬ m.offset.val + 1 + b0.val ≤ rend by omega]
      rw [hcs]
      obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0
        (.Naptr 0#u8 b0 s1) hs ho (by simp only; omega) hb0_rule).2.2 (fun _ h => by cases h)
        (by simp only; omega) hs1 hs3 hcnt (.Err .Rdata) rfl
      obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
      obtain ⟨t1, ht1, hstep1⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) m1
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      exact ⟨t1, m1, by rw [hstep1, DnsData.loop_out m1 bytes t1 _ hout1],
        .Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩

theorem loop_naptr (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (tbl : Dns.Table)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Naptr 4#u8 0#u8 0#u8)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      match Dns.decodeExtension wire(msg) true tbl .naptr m.offset.val rend with
      | .ok (_, tbl') =>
        t.val = taken.val + (rend - m.offset.val) ∧
        ∃ L', TableRep L' tbl' ∧
          Completed { m with offset := m.record.data.end, lengths := L' } m'
            (.Record (secOf m.section.val) m.record)
      | .error _ =>
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  let y := (msg.drop m.offset.val).take (rend - m.offset.val)
  have hylen : y.length = rend - m.offset.val := by simp [y]; omega
  let cnt := min 4 y.length
  have hcnt0 : 0 < cnt := by simp only [cnt]; omega
  let sk1 : U8 := mkU8 (4 - (cnt - 1))
  have hsk1v : sk1.val = 4 - (cnt - 1) := mkU8_val _ (by omega)
  have hsk1nz : sk1 ≠ 0#u8 := fun h => by
    have := congrArg UScalar.val h; rw [hsk1v] at this; simp at this; omega
  let sk2 := core.num.U8.saturating_sub sk1 1#u8
  have hsk2v : sk2.val = 4 - cnt := by rw [DnsName.u8_sat_sub_val, hsk1v]; simp; omega
  have hrl4 : dns_message.DataRule.run_length (.Naptr 4#u8 0#u8 0#u8) = ok 4#usize := by
    have h4c : UScalar.cast .Usize 4#u8 = 4#usize := UScalar.eq_of_val_eq (by rw [u8_to_usize_val]; rfl)
    simp [dns_message.DataRule.run_length, h4c, show (4#usize : Usize) ≠ 0#usize by decide]
  have hsk_fn : ∀ sk : Usize, sk.val = min (4#usize).val y.length - 1 →
      dns_message.DataRule.skip (.Naptr 4#u8 0#u8 0#u8) sk = ok (.Naptr sk1 0#u8 0#u8) := by
    intro sk hsk
    have heq : core.num.U8.saturating_sub 4#u8 (UScalar.cast .U8 sk) = sk1 := by
      apply UScalar.eq_of_val_eq
      rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk]; simp; omega), hsk, hsk1v]; rfl
    simp [dns_message.DataRule.skip, lift, heq]
  have hpb : ∀ (x : U8) (o : Usize),
      dns_message.DataRule.plain_byte (.Naptr sk1 0#u8 0#u8) x o = ok (.Ok (), .Naptr sk2 0#u8 0#u8) := by
    intro x o; simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hsk1nz, sk2]
  obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
    ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
  have hcs_bounds : ∀ p q a, Dns.decodeCharString wire(msg) rend p = .ok (a, q) → p < q ∧ q ≤ rend := by
    intro p q a h; simp only [Dns.decodeCharString] at h
    split at h
    · rename_i hc; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; omega
    · cases h
  by_cases hlt4 : m.offset.val + 4 < rend
  · have hcnt_eq : cnt = 4 := Nat.min_eq_left (by omega)
    have h4min : min (4#usize).val y.length = 4 := by show min 4 y.length = 4; omega
    have hsk2z : sk2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk2v, hcnt_eq]; rfl)
    obtain ⟨o4, ho4v, hm4⟩ := (rbyte_plain { m with offset := i30, data := .Naptr sk1 0#u8 0#u8 }
      (y[cnt - 1]'(by omega)) (.Naptr sk2 0#u8 0#u8) hs ho (by simp only; rw [hi30]; omega)
      (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.1
      (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hE]; omega)
    simp only at ho4v
    obtain ⟨t4, ht4, hstep4⟩ := run_loop_plain_step m bytes taken y rest 4#usize (.Naptr sk1 0#u8 0#u8) _
      hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
      (by rw [hd]; rfl) (by rw [hd]; exact hrl4) (by decide) (by rw [hd]; exact hsk_fn)
      (fun i3 hi3 => by
        have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30]; rfl)
        rw [this]; exact hm4)
    rw [hsk2z] at hstep4
    have hdrop4 : bytes.val.drop t4.val = (msg.drop o4.val).take (rend - o4.val) ++ rest := by
      rw [ht4, h4min, ← List.drop_drop, hdrop,
        List.drop_append_of_le_length (by rw [hylen]; omega), List.drop_take, List.drop_drop,
        show o4.val = m.offset.val + 4 by omega, show rend - m.offset.val - 4 = rend - (m.offset.val + 4) by omega]
    have hstr1 := loop_naptr_str msg bytes rest rend { m with offset := o4, data := .Naptr 0#u8 0#u8 0#u8 }
      t4 0#u8 (by decide) hs ho rfl hE (by simp only; omega) hlim (by omega) hdrop4 hs1 hs3 hcnt
    simp only [show o4.val = m.offset.val + 4 by omega] at hstr1
    simp only [Dns.decodeExtension, Dns.extensionLayout, show ¬ m.offset.val + 4 > rend by omega,
      ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Dns.RDataFormat.legacy, Bool.and_true]
    revert hstr1
    cases hc1 : Dns.decodeCharString wire(msg) rend (m.offset.val + 4) with
    | error _ =>
      rintro ⟨t', m', hrun', herr'⟩
      exact ⟨t', m', by rw [hstep4, hrun'], herr'⟩
    | ok r1 =>
      dsimp only
      obtain ⟨_, p1⟩ := r1
      have hp1b := hcs_bounds _ _ _ hc1
      rintro ⟨hp1_eq, hp1_lt⟩
      by_cases hp1e : p1 = rend
      · obtain ⟨t', m', hrun', herr'⟩ := hp1_eq hp1e
        have hc2 : Dns.decodeCharString wire(msg) rend p1 = .error .characterStringPastEnd := by
          simp [Dns.decodeCharString, hp1e]
        simp only [hc2, Bind.bind, Except.bind]
        exact ⟨t', m', by rw [hstep4, hrun'], herr'⟩
      · obtain ⟨t5, o5, s1, ht5, ho5, hs1v, hstep5⟩ := hp1_lt (by omega)
        simp only [show ¬ (0#u8 : U8).val = 2 by decide, ↓reduceIte] at hstep5
        have hs1e : s1 = 1#u8 := UScalar.eq_of_val_eq (by simpa using hs1v)
        subst hs1e
        have ho4' : o4.val = m.offset.val + 4 := by rw [ho4v, hi30]; simp only [hcnt_eq]
        have hdrop5 : bytes.val.drop t5.val = (msg.drop o5.val).take (rend - o5.val) ++ rest := by
          have ha1 : o4.val + (p1 - (m.offset.val + 4)) = o5.val := by rw [ho4', ho5]; omega
          have ha2 : rend - o4.val - (p1 - (m.offset.val + 4)) = rend - o5.val := by rw [ho4', ho5]; omega
          have hl1 : p1 - (m.offset.val + 4) ≤ ((msg.drop o4.val).take (rend - o4.val)).length := by
            simp only [List.length_take, List.length_drop]; rw [ho4']; omega
          rw [ht5, ← List.drop_drop, hdrop4, List.drop_append_of_le_length hl1,
            List.drop_take, List.drop_drop, ha1, ha2]
        have hstr2 := loop_naptr_str msg bytes rest rend { m with offset := o5, data := .Naptr 0#u8 0#u8 1#u8 }
          t5 1#u8 (by decide) hs ho rfl hE (by simp only; omega) hlim (by omega) hdrop5 hs1 hs3 hcnt
        simp only [ho5] at hstr2
        revert hstr2
        cases hc2 : Dns.decodeCharString wire(msg) rend p1 with
        | error _ =>
          rintro ⟨t', m', hrun', herr'⟩
          exact ⟨t', m', by rw [hstep4, hstep5, hrun'], herr'⟩
        | ok r2 =>
          dsimp only
          obtain ⟨_, p2⟩ := r2
          have hp2b := hcs_bounds _ _ _ hc2
          rintro ⟨hp2_eq, hp2_lt⟩
          by_cases hp2e : p2 = rend
          · obtain ⟨t', m', hrun', herr'⟩ := hp2_eq hp2e
            have hc3 : Dns.decodeCharString wire(msg) rend p2 = .error .characterStringPastEnd := by
              simp [Dns.decodeCharString, hp2e]
            simp only [hc3, Bind.bind, Except.bind]
            exact ⟨t', m', by rw [hstep4, hstep5, hrun'], herr'⟩
          · obtain ⟨t6, o6, s2, ht6, ho6, hs2v, hstep6⟩ := hp2_lt (by omega)
            simp only [show ¬ (1#u8 : U8).val = 2 by decide, ↓reduceIte] at hstep6
            have hs2e : s2 = 2#u8 := UScalar.eq_of_val_eq (by simpa using hs2v)
            subst hs2e
            have hdrop6 : bytes.val.drop t6.val = (msg.drop o6.val).take (rend - o6.val) ++ rest := by
              have ha1 : o5.val + (p2 - p1) = o6.val := by rw [ho5, ho6]; omega
              have ha2 : rend - o5.val - (p2 - p1) = rend - o6.val := by rw [ho5, ho6]; omega
              have hl1 : p2 - p1 ≤ ((msg.drop o5.val).take (rend - o5.val)).length := by
                simp only [List.length_take, List.length_drop]; rw [ho5]; omega
              rw [ht6, ← List.drop_drop, hdrop5, List.drop_append_of_le_length hl1,
                List.drop_take, List.drop_drop, ha1, ha2]
            have hstr3 := loop_naptr_str msg bytes rest rend { m with offset := o6, data := .Naptr 0#u8 0#u8 2#u8 }
              t6 2#u8 (by decide) hs ho rfl hE (by simp only; omega) hlim (by omega) hdrop6 hs1 hs3 hcnt
            simp only [ho6] at hstr3
            revert hstr3
            cases hc3 : Dns.decodeCharString wire(msg) rend p2 with
            | error _ =>
              rintro ⟨t', m', hrun', herr'⟩
              exact ⟨t', m', by rw [hstep4, hstep5, hstep6, hrun'], herr'⟩
            | ok r3 =>
              dsimp only
              obtain ⟨_, p3⟩ := r3
              have hp3b := hcs_bounds _ _ _ hc3
              rintro ⟨hp3_eq, hp3_lt⟩
              have hpref : m.offset.val + (p3 - m.offset.val) = p3 := by omega
              simp only [hpref, show ¬ p3 > rend by omega, ↓reduceIte]
              by_cases hp3e : p3 = rend
              · obtain ⟨t', m', hrun', herr'⟩ := hp3_eq hp3e
                have hfail : Dns.decodeName wire(msg) tbl rend p3 = .error .nameOutOfBounds := by
                  rw [DnsName.decodeName_eq, Dns.readLabels]; simp [hp3e]
                simp only [Dns.decodeRDataNames, ↓reduceIte, hfail, Bind.bind, Except.bind]
                exact ⟨t', m', by rw [hstep4, hstep5, hstep6, hrun'], herr'⟩
              · obtain ⟨t7, o7, _, ht7, ho7, _, hstep7⟩ := hp3_lt (by omega)
                have hstep7' : runLoop { m with offset := o6, data := .Naptr 0#u8 0#u8 2#u8 } bytes t6 true =
                    runLoop { m with offset := o7, data := .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o7, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ }
                      bytes t7 true := by
                  simpa [show (2#u8 : U8).val = 2 from rfl] using hstep7
                have hdrop7 : bytes.val.drop t7.val = (msg.drop o7.val).take (rend - o7.val) ++ rest := by
                  have ha1 : o6.val + (p3 - p2) = o7.val := by rw [ho6, ho7]; omega
                  have ha2 : rend - o6.val - (p3 - p2) = rend - o7.val := by rw [ho6, ho7]; omega
                  have hl1 : p3 - p2 ≤ ((msg.drop o6.val).take (rend - o6.val)).length := by
                    simp only [List.length_take, List.length_drop]; rw [ho6]; omega
                  rw [ht7, ← List.drop_drop, hdrop6, List.drop_append_of_le_length hl1,
                    List.drop_take, List.drop_drop, ha1, ha2]
                obtain ⟨tf, mf, hloop, hout⟩ := loop_names_zero_skip msg bytes rest rend (.Fixed 0#u8) .Allowed
                  (fun p => p = rend)
                  (fun fr hfr => by simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
                  (fun m0 tk0 sc0 hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 => by
                    obtain ⟨t', m'', hrun', hout'⟩ := tail_fixed_spec m0 bytes tk0
                      ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest 0#u8 sc0 hs0 ho0 hd0 hdr0
                      (by simp; omega) (by rw [hE0]; simp; omega) (by simp; omega) hs10 hs30 hcnt0
                    exact ⟨t', m'', hrun', fun h => by omega, fun _ => hout'.2 (by simp; omega)⟩)
                  hlim (by omega) 1 1#u8 rfl
                  { m with offset := o7, data := .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o7, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ }
                  t7 tbl hs ho rfl hrep (fun e he => by simp only; have := hprior e he; omega)
                  (by simp only; omega) hE (by simp only; omega) hdrop7 hs1 hs3 hcnt
                refine ⟨tf, mf, by rw [hstep4, hstep5, hstep6, hstep7', hloop], ?_⟩
                simp only [ho7, compBool] at hout
                revert hout
                cases Dns.decodeRDataNames wire(msg) true rend 1 p3 tbl with
                | error _ => exact id
                | ok r4 =>
                  obtain ⟨ns, pf, tbl2⟩ := r4
                  rintro ⟨hok4, herr4⟩
                  by_cases hpf : pf = rend
                  · simp only [Dns.expectEnd, hpf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
                    obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok4 hpf
                    have hsum : tf.val = taken.val + (rend - m.offset.val) := by
                      rw [htf, ht7, ht6, ht5, ht4, h4min]
                      dsimp only
                      have h1 : m.offset.val + 4 ≤ p1 := by omega
                      have h2 : p1 ≤ p2 := by omega
                      have h3 : p2 ≤ p3 := by omega
                      have h4 : p3 ≤ rend := by omega
                      have h5 : m.offset.val + 4 ≤ rend := by omega
                      clear * - h1 h2 h3 h4 h5
                      omega
                    exact ⟨hsum, L2, hrep2, hcomp2⟩
                  · simp only [Dns.expectEnd, hpf, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                      Bind.bind, Except.bind]
                    exact herr4 hpf
  · -- `rend ≤ m.offset.val + 4`: ends during or right after the 4 fixed bytes -> fails!
    have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
    obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Naptr sk1 0#u8 0#u8 }
      (y[cnt - 1]'(by omega)) (.Naptr sk2 0#u8 0#u8) hs ho (by simp only; rw [hi30]; omega)
      (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
      (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt
      (.Err .Rdata) rfl
    obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
    obtain ⟨t1, ht1, hstep1⟩ := run_loop_plain_step m bytes taken y rest 4#usize (.Naptr sk1 0#u8 0#u8) m1
      hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
      (by rw [hd]; rfl) (by rw [hd]; exact hrl4) (by decide) (by rw [hd]; exact hsk_fn)
      (fun i3 hi3 => by
        have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30]; rfl)
        rw [this]; exact hm1)
    refine ⟨t1, m1, by rw [hstep1, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
    by_cases heq4 : m.offset.val + 4 = rend
    · have hc1 : Dns.decodeCharString wire(msg) rend (m.offset.val + 4) = .error .characterStringPastEnd := by
        simp [Dns.decodeCharString, heq4]
      simp only [Dns.decodeExtension, Dns.extensionLayout, show ¬ m.offset.val + 4 > rend by omega,
        ↓reduceIte, hc1, Bind.bind, Except.bind]
      exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
    · simp only [Dns.decodeExtension, Dns.extensionLayout, show m.offset.val + 4 > rend by omega,
        ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
      exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩

/-! ## Dispatch table: `rdataFormat` vs `DataRule::new` and master `data_stage_rfc` -/

/-- Helper: `rdata_layout` for all `(kind, cls)` pairs not handled earlier in `DataRule::new`. -/
theorem decodeRData_oneName_eq (M : Dns.Bytes) (tbl : Dns.Table) (s e : Nat)
    (mk : Dns.Name → Dns.RData) :
    (do let (n, p, tbl') ← Dns.decodeName M tbl e s; Dns.expectEnd p e; pure (mk n, tbl')) =
      (match Dns.decodeRDataNames M true e 1 s tbl with
      | .ok ([n], p, tbl') => if p = e then .ok (mk n, tbl') else .error .rdataLengthMismatch
      | .ok (_, _, _) => .error .rdataLengthMismatch
      | .error err => .error err) := by
  simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd]
  cases Dns.decodeName M tbl e s with
  | error err => rfl
  | ok r =>
    obtain ⟨n, p, tbl'⟩ := r
    by_cases h : p = e <;> simp [h, throw, throwThe, MonadExceptOf.throw]

theorem decodeRData_twoNames_eq (M : Dns.Bytes) (tbl : Dns.Table) (s e k : Nat)
    (f : Dns.Name → Dns.Name → Nat → Dns.RData) :
    (do let (n1, p1, tbl1) ← Dns.decodeName M tbl e s
        let (n2, p2, tbl2) ← Dns.decodeName M tbl1 e p1
        Dns.expectEnd (p2 + k) e
        pure (f n1 n2 p2, tbl2)) =
      (match Dns.decodeRDataNames M true e 2 s tbl with
      | .ok ([n1, n2], p2, tbl2) => if p2 + k = e then .ok (f n1 n2 p2, tbl2) else .error .rdataLengthMismatch
      | .ok (_, _, _) => .error .rdataLengthMismatch
      | .error err => .error err) := by
  simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd]
  cases Dns.decodeName M tbl e s with
  | error err => rfl
  | ok r1 =>
    dsimp only
    obtain ⟨n1, p1, tbl1⟩ := r1
    cases Dns.decodeName M tbl1 e p1 with
    | error err => rfl
    | ok r2 =>
      dsimp only
      obtain ⟨n2, p2, tbl2⟩ := r2
      by_cases h : p2 + k = e <;> simp [h, throw, throwThe, MonadExceptOf.throw]

/-- For every non-OPT `(kind, cls)` whose `DataRule::new` returns `Names`,
running `DataRule::new` and either `record_done` (when `rdlen = 0`) or `runLoop` (when `rdlen > 0`)
matches `Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) start rend`! -/
theorem data_names_dispatch (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (tbl : Dns.Table)
    (skip left : U8) (tl : dns_message.Tail) (c : dns_message.Compressed)
    (tailSpec : Nat → Prop)
    (htail_empty : ∀ tr fr, dns_message.TailRule.new tl = ok tr →
      dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend))
    (htail_nonempty : ∀ (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan),
      dns_message.TailRule.new tl = ok tr →
      m0.stage = .Data → m0.out = none → m0.data = .Names 0#u8 0#u8 tr sc0 →
      m0.record.data.end.val = rend → m0.offset.val < rend →
      bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest →
      1 ≤ m0.section.val → m0.section.val ≤ 3 → m0.counts.val[m0.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
        DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
          (tailSpec m0.offset.val) m0.lengths)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (_hposle : m.offset.val ≤ rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (tr : dns_message.TailRule) (htr : dns_message.TailRule.new tl = ok tr)
    (s0 : Usize) (hs0 : s0.val = m.offset.val + skip.val)
    (ho : m.out = none) :
    let mData := { m with stage := .Data, data := .Names skip left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
    (m.offset.val = rend →
      ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
        ((skip.val = 0 ∧ left.val = 0 ∧ tailSpec rend) →
          res = .Ok () ∧ Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
            (.Record (secOf m.section.val) m.record)) ∧
        (¬ (skip.val = 0 ∧ left.val = 0 ∧ tailSpec rend) →
          ∃ err, res = .Err err ∧ m' = mData)) ∧
    (m.offset.val < rend →
      ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
        if m.offset.val + skip.val ≤ rend then
          match Dns.decodeRDataNames wire(msg) (compBool c)
              rend left.val (m.offset.val + skip.val) tbl with
          | .ok (_, p, tbl') =>
            (tailSpec p → t.val = taken.val + (rend - m.offset.val) ∧
              ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m'
                  (.Record (secOf m.section.val) m.record)) ∧
            (¬ tailSpec p → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
              m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)
          | .error _ =>
            ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
              m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
        else
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
  intro mData
  constructor
  · intro heq
    have hoff_eq : m.offset = m.record.data.end := UScalar.eq_of_val_eq (by rw [heq, hE])
    by_cases hsk0 : skip = 0#u8
    · by_cases hlf0 : left = 0#u8
      · obtain ⟨fr, hfr⟩ := tail_finish_ok tr
        have hfin : dns_message.DataRule.finish mData.data = ok fr := by
          simp [mData, dns_message.DataRule.finish, hsk0, hlf0, hfr]
        obtain ⟨res, m', hrd, hok, herr⟩ := record_done_spec mData hs1 hs3 hcnt fr hfin
        refine ⟨res, m', hrd, ?_, ?_⟩
        · intro hcond
          rcases fr with u | err
          · obtain ⟨rfl, hcomp⟩ := hok rfl
            exact ⟨rfl, Completed.of_stage_data (by simpa [mData, hoff_eq] using hcomp)⟩
          · have := (htail_empty tr (.Err err) htr hfr).mpr hcond.2.2; cases this
        · intro hnc
          rcases fr with u | err
          · exact absurd ⟨by rw [hsk0]; rfl, by rw [hlf0]; rfl, (htail_empty tr (.Ok ()) htr hfr).mp rfl⟩ hnc
          · exact ⟨err, herr err rfl⟩
      · have hfin : dns_message.DataRule.finish mData.data = ok (.Err .Rdata) := by
          simp [mData, dns_message.DataRule.finish, hsk0, hlf0]
        obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec mData hs1 hs3 hcnt (.Err .Rdata) hfin
        exact ⟨res, m', hrd, fun h => absurd (UScalar.eq_of_val_eq (by simpa using h.2.1)) hlf0,
          fun _ => ⟨.Rdata, herr .Rdata rfl⟩⟩
    · have hfin : dns_message.DataRule.finish mData.data = ok (.Err .Rdata) := by
        simp [mData, dns_message.DataRule.finish, hsk0]
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec mData hs1 hs3 hcnt (.Err .Rdata) hfin
      exact ⟨res, m', hrd, fun h => absurd (UScalar.eq_of_val_eq (by simpa using h.1)) hsk0,
        fun _ => ⟨.Rdata, herr .Rdata rfl⟩⟩
  · intro hlt
    exact loop_names_gen msg bytes rest rend skip left tr c tailSpec
      (fun fr hfr => htail_empty tr fr htr hfr)
      (fun m0 tk0 sc0 hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        htail_nonempty tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      mData taken tbl s0 hs0 rfl ho rfl hrep hprior h12 hE hlt hlim (by omega) hdrop hs1 hs3 hcnt

/-- Helpers to package `TailRule` instantiations for `data_names_dispatch`. -/
theorem tail_bitmaps_empty (tr : dns_message.TailRule) (fr : core.result.Result Unit dns_message.Error)
    (htr : dns_message.TailRule.new .Bitmaps = ok tr) (hfr : dns_message.TailRule.finish tr = ok fr) :
    fr = .Ok () ↔ False := by
  simp [dns_message.TailRule.new] at htr; subst htr
  simp [dns_message.TailRule.finish, dns_message.Bitmaps.whole, dns_message.whole] at hfr; subst hfr; simp

theorem tail_bitmaps_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Bitmaps = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val ≠ rend ∧ Dns.typeBitmaps wire(msg) rend m0.offset.val = true) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := DnsTail.bitmaps_from y y.length 0 ⟨none, 0#u8, 0#u8, 0#u8⟩ (by simp) (by omega) rfl
  rw [List.drop_zero] at hfin
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hin := Dns.Wire.typeBitmaps_in hat wire(y).length 0 (by simp) none
  simp only [List.length_map, hylen, Nat.add_zero, show m0.offset.val + (rend - m0.offset.val) = rend by omega] at hin
  have hiff : DnsTail.Accepts fin ↔ (m0.offset.val ≠ rend ∧ Dns.typeBitmaps wire(msg) rend m0.offset.val = true) := by
    rw [hacc, hylen, hin]; simp [show 0 < rend - m0.offset.val by omega, show m0.offset.val ≠ rend by omega]
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_svc_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .SvcParams = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (Dns.svcParams wire(msg) rend m0.offset.val = true) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := DnsTail.svc_from y y.length 0 ⟨none, 0#u8, 0#u16, 0#u16⟩ (by simp) (by omega) rfl
  rw [List.drop_zero] at hfin
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hin := Dns.Wire.svcParams_in hat wire(y).length 0 (by simp) none
  simp only [List.length_map, hylen, Nat.add_zero, show m0.offset.val + (rend - m0.offset.val) = rend by omega] at hin
  have hiff : DnsTail.Accepts fin ↔ Dns.svcParams wire(msg) rend m0.offset.val = true := by
    rw [hacc, hylen, hin]; rfl
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_tsig_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Tsig = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val + 10 ≤ rend ∧
         m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 ≤ rend ∧
         m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 +
           Dns.be16 wire(msg) (m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 4) = rend) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := tsig_fold_spec y
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hiff : DnsTail.Accepts fin ↔
      (m0.offset.val + 10 ≤ rend ∧
       m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 ≤ rend ∧
       m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 +
         Dns.be16 wire(msg) (m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 4) = rend) := by
    rw [hacc]
    constructor
    · rintro ⟨h10, h16, heq⟩
      have hb8 := Dns.Wire.at_be16_in hat (i := 8) (by simp; omega)
      have hb4 := Dns.Wire.at_be16_in hat (i := 10 + Dns.be16 wire(y) 8 + 4) (by simp; omega)
      rw [show m0.offset.val + (10 + Dns.be16 wire(y) 8 + 4) = m0.offset.val + 10 + Dns.be16 wire(y) 8 + 4 by omega] at hb4
      rw [hb8, hb4]; omega
    · rintro ⟨h10, h16, heq⟩
      have hb8 := Dns.Wire.at_be16_in hat (i := 8) (by simp; omega)
      rw [hb8] at h16 heq
      have hb4 := Dns.Wire.at_be16_in hat (i := 10 + Dns.be16 wire(y) 8 + 4) (by simp; omega)
      rw [show m0.offset.val + (10 + Dns.be16 wire(y) 8 + 4) = m0.offset.val + 10 + Dns.be16 wire(y) 8 + 4 by omega] at hb4
      rw [hb4] at heq; omega
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_nxt_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Nxt = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val ≠ rend ∧ (Dns.octet wire(msg) m0.offset.val < 128 →
          4 ≤ rend - m0.offset.val ∧ rend - m0.offset.val ≤ 16 ∧
          Dns.octet wire(msg) (rend - 1) ≠ 0 ∧ Dns.octet wire(msg) (m0.offset.val + 3) / 2 % 2 = 1)) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := nxt_fold_spec y
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have ho0' : Dns.octet wire(msg) m0.offset.val = Dns.octet wire(y) 0 := by
    simpa using Dns.Wire.at_octet_in hat (i := 0) (by simp; omega)
  have hiff : DnsTail.Accepts fin ↔
      (m0.offset.val ≠ rend ∧ (Dns.octet wire(msg) m0.offset.val < 128 →
        4 ≤ rend - m0.offset.val ∧ rend - m0.offset.val ≤ 16 ∧
        Dns.octet wire(msg) (rend - 1) ≠ 0 ∧ Dns.octet wire(msg) (m0.offset.val + 3) / 2 % 2 = 1)) := by
    rw [hacc, ho0']
    have hne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    simp only [hne, ne_eq, show m0.offset.val ≠ rend by omega, not_false_eq_true, true_and]
    constructor
    · intro h h128; obtain ⟨h4, h16, hlast, h3⟩ := h h128
      have o3 := Dns.Wire.at_octet_in hat (i := 3) (by simp; omega)
      have ol := Dns.Wire.at_octet_in hat (i := y.length - 1) (by simp; omega)
      rw [show m0.offset.val + (y.length - 1) = rend - 1 by omega] at ol
      rw [o3, ol]; omega
    · intro h h128; obtain ⟨h4, h16, hlast, h3⟩ := h h128
      have o3 := Dns.Wire.at_octet_in hat (i := 3) (by simp; omega)
      have ol := Dns.Wire.at_octet_in hat (i := y.length - 1) (by simp; omega)
      rw [show m0.offset.val + (y.length - 1) = rend - 1 by omega] at ol
      rw [ol] at hlast; rw [o3] at h3; omega
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_caa_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Caa = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val + 2 ≤ rend ∧ Dns.octet wire(msg) (m0.offset.val + 1) ≠ 0 ∧
         m0.offset.val + (2 + Dns.octet wire(msg) (m0.offset.val + 1)) ≤ rend ∧
         (Dns.slice wire(msg) (m0.offset.val + 2) (Dns.octet wire(msg) (m0.offset.val + 1))).all (fun b =>
           (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
           (97 ≤ b.toNat && b.toNat ≤ 122)) = true) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := caa_fold_spec y
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hiff : DnsTail.Accepts fin ↔
      (m0.offset.val + 2 ≤ rend ∧ Dns.octet wire(msg) (m0.offset.val + 1) ≠ 0 ∧
       m0.offset.val + (2 + Dns.octet wire(msg) (m0.offset.val + 1)) ≤ rend ∧
       (Dns.slice wire(msg) (m0.offset.val + 2) (Dns.octet wire(msg) (m0.offset.val + 1))).all (fun b =>
         (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
         (97 ≤ b.toNat && b.toNat ≤ 122)) = true) := by
    rw [hacc]
    constructor
    · rintro ⟨h2, hnz, hfit, hall⟩
      have o1 := Dns.Wire.at_octet_in hat (i := 1) (by simp; omega)
      have sl := Dns.Wire.at_slice_in hat (i := 2) (k := Dns.octet wire(y) 1) (by simp; omega)
      rw [o1, sl]; exact ⟨by omega, hnz, by omega, hall⟩
    · rintro ⟨h2, hnz, hfit, hall⟩
      have o1 := Dns.Wire.at_octet_in hat (i := 1) (by simp; omega)
      rw [o1] at hnz hfit hall
      have sl := Dns.Wire.at_slice_in hat (i := 2) (k := Dns.octet wire(y) 1) (by simp; omega)
      rw [sl] at hall; exact ⟨by omega, hnz, by omega, hall⟩
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem dataRule_new_nonchars (kind cls : U16) (len off : Usize)
    (h41 : kind ≠ 41#u16) (h13 : kind ≠ 13#u16) (h16 : kind ≠ 16#u16) :
    dns_message.DataRule.new kind cls len off = ((
      if cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨ (kind = 28#u16 ∧ len ≠ 16#usize) ∨ (kind = 11#u16 ∧ len < 5#usize)) then
        ok (core.result.Result.Err dns_message.Error.Rdata)
      else if cls = 1#u16 ∧ kind = 38#u16 then
        ok (core.result.Result.Ok dns_message.DataRule.A6)
      else if kind = 35#u16 then
        ok (core.result.Result.Ok (dns_message.DataRule.Naptr 4#u8 0#u8 0#u8))
      else do
        let o ← dns_message.rdata_layout kind cls
        match o with
        | none => ok (core.result.Result.Ok dns_message.DataRule.Opaque)
        | some layout => do
          let tr ← dns_message.TailRule.new layout.tail
          let i ← lift (core.convert.num.FromUsizeU8.from layout.skip)
          let o1 ← lift (Usize.checked_add off i)
          let r ← core.option.Option.ok_or o1 dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
            let ns ← dns_message.NameScan.new val layout.compressed
            ok (core.result.Result.Ok (dns_message.DataRule.Names layout.skip layout.names tr ns))
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) :
      Result (core.result.Result dns_message.DataRule dns_message.Error)) := by
  unfold dns_message.DataRule.new
  rw [ite_eq_right h41]
  split
  · exact absurd rfl h13
  · exact absurd rfl h16
  · rw [bind_ok, ite_eq_right (by decide : ¬ false = true)]
    by_cases hc : cls = 1#u16
    · subst hc
      rw [ite_eq_left rfl]
      split
      · have h1 : (1#16#uscalar : U16) = 1#u16 := rfl
        have h28 : (1#16#uscalar : U16) ≠ 28#u16 := by decide
        have h11 : (1#16#uscalar : U16) ≠ 11#u16 := by decide
        by_cases h4 : len = 4#usize <;> (simp [h4, h1, h28, h11]; try rfl)
      · have h1 : (28#16#uscalar : U16) ≠ 1#u16 := by decide
        have h28 : (28#16#uscalar : U16) = 28#u16 := rfl
        have h11 : (28#16#uscalar : U16) ≠ 11#u16 := by decide
        by_cases h16' : len = 16#usize <;> (simp [h16', h1, h28, h11]; try rfl)
      · have h1 : (11#16#uscalar : U16) ≠ 1#u16 := by decide
        have h28 : (11#16#uscalar : U16) ≠ 28#u16 := by decide
        have h11 : (11#16#uscalar : U16) = 11#u16 := rfl
        by_cases h5 : len < 5#usize <;> (simp [h5, h1, h28, h11]; try rfl)
      · rename_i hk1 hk28 hk11
        have h1' : kind ≠ 1#u16 := fun h => hk1 (by rw [h]; rfl)
        have h28' : kind ≠ 28#u16 := fun h => hk28 (by rw [h]; rfl)
        have h11' : kind ≠ 11#u16 := fun h => hk11 (by rw [h]; rfl)
        rw [bind_ok, ite_eq_right (by decide : ¬ false = true)]
        simp [h1', h28', h11']; rfl
    · simp [hc]; rfl

theorem dataRule_new_a (len off : Usize) :
    dns_message.DataRule.new 1#u16 1#u16 len off =
      if len = 4#usize then ok (.Ok .Opaque) else ok (.Err .Rdata) := by
  rw [dataRule_new_nonchars 1#u16 1#u16 len off (by decide) (by decide) (by decide)]
  have hrl : dns_message.rdata_layout 1#u16 1#u16 = ok none := rfl
  by_cases h : len = 4#usize <;> simp [h, hrl]

theorem dataRule_new_aaaa (len off : Usize) :
    dns_message.DataRule.new 28#u16 1#u16 len off =
      if len = 16#usize then ok (.Ok .Opaque) else ok (.Err .Rdata) := by
  rw [dataRule_new_nonchars 28#u16 1#u16 len off (by decide) (by decide) (by decide)]
  have hrl : dns_message.rdata_layout 28#u16 1#u16 = ok none := rfl
  by_cases h : len = 16#usize <;> simp [h, hrl]

theorem dataRule_new_wks (len off : Usize) :
    dns_message.DataRule.new 11#u16 1#u16 len off =
      if len < 5#usize then ok (.Err .Rdata) else ok (.Ok .Opaque) := by
  rw [dataRule_new_nonchars 11#u16 1#u16 len off (by decide) (by decide) (by decide)]
  have hrl : dns_message.rdata_layout 11#u16 1#u16 = ok none := rfl
  by_cases h : len < 5#usize <;> simp [h, hrl]

theorem dataRule_new_a6 (len off : Usize) :
    dns_message.DataRule.new 38#u16 1#u16 len off = ok (.Ok .A6) := by
  rw [dataRule_new_nonchars 38#u16 1#u16 len off (by decide) (by decide) (by decide)]
  simp

theorem dataRule_new_naptr (cls : U16) (len off : Usize) :
    dns_message.DataRule.new 35#u16 cls len off = ok (.Ok (.Naptr 4#u8 0#u8 0#u8)) := by
  rw [dataRule_new_nonchars 35#u16 cls len off (by decide) (by decide) (by decide)]
  simp

/-! ## Pure spec-level classification of `rdata_layout` vs `Dns.decodeRData`

Factored out of `data_stage_rfc` into small top-level lemmas so every kind arm
elaborates in a tiny local context with zero `subst` over `ReadMessage` hypotheses
and zero kernel unfolding of the full `rdata_layout` / `decodeRData` match trees. -/

/-- Classification of `(kind, cls)` layouts handled through `rdata_layout`. -/
inductive RDataKindSpec (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (kind cls : U16) : Prop
  | opaque
      (hlay : dns_message.rdata_layout kind cls = ok none)
      (hfmt : Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown)
  | fixed (sk lf fk : U8) (c : dns_message.Compressed)
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed fk, c⟩))
      (hsk18 : sk.val ≤ 18)
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl') ∧
              p + fk.val = rend
        | .error _ => ¬ (s + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl') ∧
              p + fk.val = rend))
  | rest (sk lf : U8) (c : dns_message.Compressed)
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩))
      (hsk18 : sk.val ≤ 18)
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl')
        | .error _ => ¬ (s + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl')))
  | nxt
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Nxt, .Allowed⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Allowed) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ (Dns.octet M p < 128 →
                4 ≤ rend - p ∧ rend - p ≤ 16 ∧ Dns.octet M (rend - 1) ≠ 0 ∧ Dns.octet M (p + 3) / 2 % 2 = 1))
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Allowed) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ (Dns.octet M p < 128 →
                4 ≤ rend - p ∧ rend - p ≤ 16 ∧ Dns.octet M (rend - 1) ≠ 0 ∧ Dns.octet M (p + 3) / 2 % 2 = 1))))
  | nsec
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Bitmaps, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ Dns.typeBitmaps M rend p = true)
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ Dns.typeBitmaps M rend p = true)))
  | svcb
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨2#u8, 1#u8, .SvcParams, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (2#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (2#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              Dns.svcParams M rend p = true
        | .error _ => ¬ (s + (2#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (2#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              Dns.svcParams M rend p = true))
  | tsig
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Tsig, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 10 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 + Dns.be16 M (p + 10 + Dns.be16 M (p + 8) + 4) = rend)
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 10 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 + Dns.be16 M (p + 10 + Dns.be16 M (p + 8) + 4) = rend)))
  | caa
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 0#u8, .Caa, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (0#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 2 ≤ rend ∧ Dns.octet M (p + 1) ≠ 0 ∧ p + (2 + Dns.octet M (p + 1)) ≤ rend ∧
                (Dns.slice M (p + 2) (Dns.octet M (p + 1))).all (fun b =>
                  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
                  (97 ≤ b.toNat && b.toNat ≤ 122)) = true)
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (0#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 2 ≤ rend ∧ Dns.octet M (p + 1) ≠ 0 ∧ p + (2 + Dns.octet M (p + 1)) ≤ rend ∧
                (Dns.slice M (p + 2) (Dns.octet M (p + 1))).all (fun b =>
                  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
                  (97 ≤ b.toNat && b.toNat ≤ 122)) = true)))

theorem rdata_spec_oneName (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (fmt : Dns.RDataFormat) (mk : Dns.Name → Dns.RData)
    (hsle : s ≤ rend)
    (hfmt : Dns.rdataFormat kind.val cls.val = fmt)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩))
    (hdec : Dns.decodeRData M true tbl fmt s rend =
      (do let (n, p, tbl') ← Dns.decodeName M tbl rend s; Dns.expectEnd p rend; pure (mk n, tbl'))) :
    RDataKindSpec M tbl s rend kind cls := by
  refine .fixed 0#u8 1#u8 0#u8 .Allowed hlay (by decide) (fun d hd => ?_)
  rw [hd, hfmt, hdec, decodeRData_oneName_eq]
  cases hdn : Dns.decodeRDataNames M true rend 1 s tbl with
  | error _ => simp [hdn, compBool]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    have hlen1 : ns.length = 1 := by
      simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
      cases hq : Dns.decodeName M tbl rend s with
      | error _ => rw [hq] at hdn; cases hdn
      | ok v =>
        obtain ⟨v0, v1, v2⟩ := v
        rw [hq] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
        rw [← hdn.1]; rfl
    rcases ns with _ | ⟨n0, _ | _⟩ <;> simp at hlen1
    by_cases hpe : p = rend <;> simp [hpe, hdn, compBool, hsle]

theorem rdata_spec_ext_fixed0 (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (fmt : Dns.RDataFormat) (sk lf : U8) (c : dns_message.Compressed)
    (hfmt : Dns.rdataFormat kind.val cls.val = fmt)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed 0#u8, c⟩)) (hsk18 : sk.val ≤ 18)
    (hdec : Dns.decodeRData M true tbl fmt s rend = Dns.decodeExtension M true tbl fmt s rend)
    (hexp : Dns.decodeExtension M true tbl fmt s rend =
      (if s + sk.val > rend then .error .rdataLengthMismatch else
       match Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
       | .error err => .error err
       | .ok (ns, q, tbl') => if q = rend then
           .ok (.fields (Dns.slice M s sk.val) ns (Dns.slice M q (rend - q)), tbl')
         else .error .rdataLengthMismatch)) :
    RDataKindSpec M tbl s rend kind cls := by
  refine .fixed sk lf 0#u8 c hlay hsk18 (fun d hd => ?_)
  rw [hd, hfmt, hdec, hexp]
  by_cases hfit : s + sk.val ≤ rend
  · simp only [show ¬ s + sk.val > rend by omega, hfit, ↓reduceIte, true_and]
    cases hdn : Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
    | error _ => simp [hdn]
    | ok r =>
      obtain ⟨ns, q, tbl'⟩ := r
      by_cases hqe : q = rend <;> simp [hqe, hdn]
  · simp [show s + sk.val > rend by omega, hfit]

theorem rdata_spec_ext_rest (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (fmt : Dns.RDataFormat) (sk lf : U8) (c : dns_message.Compressed)
    (hfmt : Dns.rdataFormat kind.val cls.val = fmt)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩)) (hsk18 : sk.val ≤ 18)
    (hdec : Dns.decodeRData M true tbl fmt s rend = Dns.decodeExtension M true tbl fmt s rend)
    (hexp : Dns.decodeExtension M true tbl fmt s rend =
      (if s + sk.val > rend then .error .rdataLengthMismatch else
       match Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
       | .error err => .error err
       | .ok (ns, q, tbl') =>
           .ok (.fields (Dns.slice M s sk.val) ns (Dns.slice M q (rend - q)), tbl'))) :
    RDataKindSpec M tbl s rend kind cls := by
  refine .rest sk lf c hlay hsk18 (fun d hd => ?_)
  rw [hd, hfmt, hdec, hexp]
  by_cases hfit : s + sk.val ≤ rend
  · simp only [show ¬ s + sk.val > rend by omega, hfit, ↓reduceIte, true_and]
    cases hdn : Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
    | error _ => simp [hdn]
    | ok r => obtain ⟨ns, q, tbl'⟩ := r; simp [hdn]
  · simp [show s + sk.val > rend by omega, hfit]

theorem rdata_layout_250 (cls : U16) :
    dns_message.rdata_layout 250#u16 cls = ok (some ⟨0#u8, 1#u8, .Tsig, .Refused⟩) := by
  by_cases hc : cls = 1#u16
  · subst hc; rfl
  · suffices h : ∀ k : U16, k = 250#u16 →
        dns_message.rdata_layout k cls = ok (some ⟨0#u8, 1#u8, .Tsig, .Refused⟩) from h 250#u16 rfl
    intro k hk
    unfold dns_message.rdata_layout
    split
    all_goals first
      | (exfalso; revert hk; decide)
      | (split
         · exact absurd rfl hc
         · subst hk; rfl)

theorem rdata_layout_257 (cls : U16) :
    dns_message.rdata_layout 257#u16 cls = ok (some ⟨0#u8, 0#u8, .Caa, .Refused⟩) := by
  by_cases hc : cls = 1#u16
  · subst hc; rfl
  · suffices h : ∀ k : U16, k = 257#u16 →
        dns_message.rdata_layout k cls = ok (some ⟨0#u8, 0#u8, .Caa, .Refused⟩) from h 257#u16 rfl
    intro k hk
    unfold dns_message.rdata_layout
    split
    all_goals first
      | (exfalso; revert hk; decide)
      | (split
         · exact absurd rfl hc
         · subst hk; rfl)

theorem rdataFormat_opaque_of_other (kind cls : U16)
    (hnot13 : kind ≠ 13#u16) (hnot16 : kind ≠ 16#u16)
    (hA : ¬ (cls = 1#u16 ∧ kind = 1#u16))
    (hAAAA : ¬ (cls = 1#u16 ∧ kind = 28#u16))
    (hWKS : ¬ (cls = 1#u16 ∧ kind = 11#u16))
    (hA6 : ¬ (cls = 1#u16 ∧ kind = 38#u16))
    (hNAPTR : kind ≠ 35#u16)
    (h2 : kind ≠ 2#u16) (h3 : kind ≠ 3#u16) (h4 : kind ≠ 4#u16) (h5 : kind ≠ 5#u16)
    (h6 : kind ≠ 6#u16) (h7 : kind ≠ 7#u16) (h8 : kind ≠ 8#u16) (h9 : kind ≠ 9#u16)
    (h12 : kind ≠ 12#u16) (h14 : kind ≠ 14#u16) (h15 : kind ≠ 15#u16) (h17 : kind ≠ 17#u16)
    (h18 : kind ≠ 18#u16) (h21 : kind ≠ 21#u16) (h24 : kind ≠ 24#u16)
    (h25 : kind ≠ 25#u16) (h48 : kind ≠ 48#u16) (h60 : kind ≠ 60#u16)
    (h43 : kind ≠ 43#u16) (h59 : kind ≠ 59#u16)
    (h30 : kind ≠ 30#u16) (h39 : kind ≠ 39#u16) (h46 : kind ≠ 46#u16) (h47 : kind ≠ 47#u16)
    (h250 : kind ≠ 250#u16) (h257 : kind ≠ 257#u16)
    (h26 : ¬ (kind = 26#u16 ∧ cls = 1#u16))
    (h33 : ¬ (kind = 33#u16 ∧ cls = 1#u16))
    (h36 : ¬ (kind = 36#u16 ∧ cls = 1#u16))
    (h64 : ¬ (kind = 64#u16 ∧ cls = 1#u16))
    (h65 : ¬ (kind = 65#u16 ∧ cls = 1#u16)) :
    Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown := by
  have hv : ∀ (n : Nat) (u : U16), u.val = n → kind ≠ u → kind.val ≠ n :=
    fun n u hu hne h => hne (UScalar.eq_of_val_eq (h.trans hu.symm))
  have hcv : cls.val = 1 → cls = 1#u16 := fun h => UScalar.eq_of_val_eq h
  have h2' : kind.val ≠ 2 := hv 2 2#u16 rfl h2
  have h3' : kind.val ≠ 3 := hv 3 3#u16 rfl h3
  have h4' : kind.val ≠ 4 := hv 4 4#u16 rfl h4
  have h5' : kind.val ≠ 5 := hv 5 5#u16 rfl h5
  have h6' : kind.val ≠ 6 := hv 6 6#u16 rfl h6
  have h7' : kind.val ≠ 7 := hv 7 7#u16 rfl h7
  have h8' : kind.val ≠ 8 := hv 8 8#u16 rfl h8
  have h9' : kind.val ≠ 9 := hv 9 9#u16 rfl h9
  have h12' : kind.val ≠ 12 := hv 12 12#u16 rfl h12
  have h13' : kind.val ≠ 13 := hv 13 13#u16 rfl hnot13
  have h14' : kind.val ≠ 14 := hv 14 14#u16 rfl h14
  have h15' : kind.val ≠ 15 := hv 15 15#u16 rfl h15
  have h16' : kind.val ≠ 16 := hv 16 16#u16 rfl hnot16
  have h17' : kind.val ≠ 17 := hv 17 17#u16 rfl h17
  have h18' : kind.val ≠ 18 := hv 18 18#u16 rfl h18
  have h21' : kind.val ≠ 21 := hv 21 21#u16 rfl h21
  have h24' : kind.val ≠ 24 := hv 24 24#u16 rfl h24
  have h25' : kind.val ≠ 25 := hv 25 25#u16 rfl h25
  have h48' : kind.val ≠ 48 := hv 48 48#u16 rfl h48
  have h60' : kind.val ≠ 60 := hv 60 60#u16 rfl h60
  have h30' : kind.val ≠ 30 := hv 30 30#u16 rfl h30
  have h35' : kind.val ≠ 35 := hv 35 35#u16 rfl hNAPTR
  have h39' : kind.val ≠ 39 := hv 39 39#u16 rfl h39
  have h43' : kind.val ≠ 43 := hv 43 43#u16 rfl h43
  have h59' : kind.val ≠ 59 := hv 59 59#u16 rfl h59
  have h46' : kind.val ≠ 46 := hv 46 46#u16 rfl h46
  have h47' : kind.val ≠ 47 := hv 47 47#u16 rfl h47
  have h250' : kind.val ≠ 250 := hv 250 250#u16 rfl h250
  have h257' : kind.val ≠ 257 := hv 257 257#u16 rfl h257
  unfold Dns.rdataFormat
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
    Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt,
    Dns.RRType.aaaa, Dns.RRClass.inet,
    h2', h3', h4', h5', h6', h7', h8', h9', h12', h13', h14', h15', h16', h17', h18', h21',
    h24', h25', h48', h60', h30', h35', h39', h43', h59', h46', h47', h250', h257',
    or_self, ↓reduceIte]
  by_cases hc1 : cls = 1#u16
  · have h1' : kind.val ≠ 1 := hv 1 1#u16 rfl (fun h => hA ⟨hc1, h⟩)
    have h11' : kind.val ≠ 11 := hv 11 11#u16 rfl (fun h => hWKS ⟨hc1, h⟩)
    have h26' : kind.val ≠ 26 := hv 26 26#u16 rfl (fun h => h26 ⟨h, hc1⟩)
    have h28' : kind.val ≠ 28 := hv 28 28#u16 rfl (fun h => hAAAA ⟨hc1, h⟩)
    have h33' : kind.val ≠ 33 := hv 33 33#u16 rfl (fun h => h33 ⟨h, hc1⟩)
    have h36' : kind.val ≠ 36 := hv 36 36#u16 rfl (fun h => h36 ⟨h, hc1⟩)
    have h38' : kind.val ≠ 38 := hv 38 38#u16 rfl (fun h => hA6 ⟨hc1, h⟩)
    have h64' : kind.val ≠ 64 := hv 64 64#u16 rfl (fun h => h64 ⟨h, hc1⟩)
    have h65' : kind.val ≠ 65 := hv 65 65#u16 rfl (fun h => h65 ⟨h, hc1⟩)
    simp only [h1', h11', h26', h28', h33', h36', h38', h64', h65', or_self, ↓reduceIte]
    by_cases h10 : kind.val = 10 <;> simp [h10]
  · have hcv' : cls.val ≠ 1 := fun h => hc1 (hcv h)
    simp only [hcv', ↓reduceIte]
    by_cases h1 : kind.val = 1
    · simp [h1]
    simp only [h1, ↓reduceIte]
    by_cases h10 : kind.val = 10
    · simp [h10]
    simp only [h10, ↓reduceIte]
    by_cases h11 : kind.val = 11
    · simp [h11]
    simp only [h11, ↓reduceIte]
    by_cases h26' : kind.val = 26
    · simp [h26']
    simp only [h26', ↓reduceIte]
    by_cases h28' : kind.val = 28
    · simp [h28']
    simp only [h28', ↓reduceIte]
    by_cases h33' : kind.val = 33
    · simp [h33']
    simp only [h33', ↓reduceIte]
    by_cases h36' : kind.val = 36
    · simp [h36']
    simp only [h36', ↓reduceIte]
    by_cases h38' : kind.val = 38
    · simp [h38']
    simp only [h38', ↓reduceIte]
    by_cases h645 : kind.val = 64 ∨ kind.val = 65 <;> simp [h645]

theorem rdata_layout_none (kind cls : U16)
    (h2 : kind ≠ 2#u16) (h3 : kind ≠ 3#u16) (h4 : kind ≠ 4#u16) (h5 : kind ≠ 5#u16)
    (h6 : kind ≠ 6#u16) (h7 : kind ≠ 7#u16) (h8 : kind ≠ 8#u16) (h9 : kind ≠ 9#u16)
    (h12 : kind ≠ 12#u16) (h14 : kind ≠ 14#u16) (h15 : kind ≠ 15#u16) (h17 : kind ≠ 17#u16)
    (h18 : kind ≠ 18#u16) (h21 : kind ≠ 21#u16) (h24 : kind ≠ 24#u16)
    (h25 : kind ≠ 25#u16) (h48 : kind ≠ 48#u16) (h60 : kind ≠ 60#u16)
    (h43 : kind ≠ 43#u16) (h59 : kind ≠ 59#u16)
    (h30 : kind ≠ 30#u16) (h39 : kind ≠ 39#u16) (h46 : kind ≠ 46#u16) (h47 : kind ≠ 47#u16)
    (h250 : kind ≠ 250#u16) (h257 : kind ≠ 257#u16)
    (h26 : ¬ (kind = 26#u16 ∧ cls = 1#u16))
    (h33 : ¬ (kind = 33#u16 ∧ cls = 1#u16))
    (h36 : ¬ (kind = 36#u16 ∧ cls = 1#u16))
    (h64 : ¬ (kind = 64#u16 ∧ cls = 1#u16))
    (h65 : ¬ (kind = 65#u16 ∧ cls = 1#u16)) :
    dns_message.rdata_layout kind cls = ok none := by
  unfold dns_message.rdata_layout
  split
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h7
  · exact absurd rfl h8
  · exact absurd rfl h9
  · exact absurd rfl h12
  · exact absurd rfl h6
  · exact absurd rfl h14
  · exact absurd rfl h17
  · exact absurd rfl h15
  · exact absurd rfl h18
  · exact absurd rfl h21
  · exact absurd rfl h24
  · exact absurd rfl h25
  · exact absurd rfl h48
  · exact absurd rfl h60
  · exact absurd rfl h43
  · exact absurd rfl h59
  · split
    · exact absurd ⟨rfl, rfl⟩ h26
    · rename_i hne; split
      · exact absurd rfl hne
      · rfl
  · exact absurd rfl h30
  · split
    · exact absurd ⟨rfl, rfl⟩ h33
    · rename_i hne; split
      · exact absurd rfl hne
      · rfl
  · split
    · exact absurd ⟨rfl, rfl⟩ h36
    · rename_i hne; split
      · exact absurd rfl hne
      · rfl
  · exact absurd rfl h39
  · exact absurd rfl h46
  · exact absurd rfl h47
  · split
    · split
      · exact absurd ⟨rfl, rfl⟩ h64
      · exact absurd ⟨rfl, rfl⟩ h65
      · split
        · exact absurd rfl h250
        · exact absurd rfl h257
        · rfl
    · split
      · exact absurd rfl h250
      · exact absurd rfl h257
      · rfl

theorem rdata_spec_soa (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 6#u16 cls := by
  have hfmt : Dns.rdataFormat (6#u16).val cls.val = .soa := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa]
  refine .fixed 0#u8 2#u8 20#u8 .Allowed rfl (by decide) (fun d hd => ?_)
  rw [hd, hfmt]
  have hdec : Dns.decodeRData M true tbl .soa s rend =
      (do let (mn, p, tbl') ← Dns.decodeName M tbl rend s
          let (rn, p, tbl') ← Dns.decodeName M tbl' rend p
          Dns.expectEnd (p + 20) rend
          pure (.soa mn rn (Dns.bits 32 (Dns.be32 M p)) (Dns.bits 32 (Dns.be32 M (p + 4)))
            (Dns.bits 32 (Dns.be32 M (p + 8))) (Dns.bits 32 (Dns.be32 M (p + 12)))
            (Dns.bits 32 (Dns.be32 M (p + 16))), tbl')) := rfl
  have heq := decodeRData_twoNames_eq M tbl s rend 20
    (fun mn rn p => .soa mn rn (Dns.bits 32 (Dns.be32 M p)) (Dns.bits 32 (Dns.be32 M (p + 4)))
      (Dns.bits 32 (Dns.be32 M (p + 8))) (Dns.bits 32 (Dns.be32 M (p + 12)))
      (Dns.bits 32 (Dns.be32 M (p + 16))))
  rw [hdec, heq]
  cases hdn : Dns.decodeRDataNames M true rend 2 s tbl with
  | error _ => simp [hdn, compBool]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    have hlen2 : ns.length = 2 := by
      simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
      cases h1 : Dns.decodeName M tbl rend s with
      | error _ => rw [h1] at hdn; cases hdn
      | ok v1 =>
        obtain ⟨n1, p1, t1⟩ := v1
        rw [h1] at hdn; dsimp only at hdn
        cases h2 : Dns.decodeName M t1 rend p1 with
        | error _ => rw [h2] at hdn; cases hdn
        | ok v2 =>
          obtain ⟨n2, p2, t2⟩ := v2
          rw [h2] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
          rw [← hdn.1]; rfl
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;> simp at hlen2
    by_cases hpe : p + 20 = rend <;> simp [hpe, hdn, compBool, hsle]

theorem rdata_spec_minfo (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 14#u16 cls := by
  have hfmt : Dns.rdataFormat (14#u16).val cls.val = .minfo := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo]
  refine .fixed 0#u8 2#u8 0#u8 .Allowed rfl (by decide) (fun d hd => ?_)
  rw [hd, hfmt]
  have hdec : Dns.decodeRData M true tbl .minfo s rend =
      (do let (a, p, tbl') ← Dns.decodeName M tbl rend s
          let (b, p, tbl') ← Dns.decodeName M tbl' rend p
          Dns.expectEnd p rend
          pure (.minfo a b, tbl')) := rfl
  have heq := decodeRData_twoNames_eq M tbl s rend 0 (fun a b _ => .minfo a b)
  simp only [Nat.add_zero] at heq
  rw [hdec, heq]
  cases hdn : Dns.decodeRDataNames M true rend 2 s tbl with
  | error _ => simp [hdn, compBool]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    have hlen2 : ns.length = 2 := by
      simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
      cases h1 : Dns.decodeName M tbl rend s with
      | error _ => rw [h1] at hdn; cases hdn
      | ok v1 =>
        obtain ⟨n1, p1, t1⟩ := v1
        rw [h1] at hdn; dsimp only at hdn
        cases h2 : Dns.decodeName M t1 rend p1 with
        | error _ => rw [h2] at hdn; cases hdn
        | ok v2 =>
          obtain ⟨n2, p2, t2⟩ := v2
          rw [h2] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
          rw [← hdn.1]; rfl
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;> simp at hlen2
    by_cases hpe : p = rend <;> simp [hpe, hdn, compBool, hsle]

theorem rdata_spec_mx (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) :
    RDataKindSpec M tbl s rend 15#u16 cls := by
  have hfmt : Dns.rdataFormat (15#u16).val cls.val = .mx := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx]
  refine .fixed 2#u8 1#u8 0#u8 .Allowed rfl (by decide) (fun d hd => ?_)
  rw [hd, hfmt]; simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure]
  by_cases hfit : s + 2 ≤ rend
  · simp only [show ¬ s + 2 > rend by omega, hfit, ↓reduceIte, true_and]
    have heq := decodeRData_oneName_eq M tbl (s + 2) rend (fun x => .mx (Dns.bits 16 (Dns.be16 M s)) x)
    simp only [Bind.bind, Except.bind, pure, Except.pure] at heq; rw [heq]
    cases hdn : Dns.decodeRDataNames M true rend 1 (s + 2) tbl with
    | error _ => simp [hdn, compBool]
    | ok r =>
      obtain ⟨ns, p, tbl'⟩ := r
      have hlen1 : ns.length = 1 := by
        simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
        cases h1 : Dns.decodeName M tbl rend (s + 2) with
        | error _ => rw [h1] at hdn; cases hdn
        | ok v1 =>
          obtain ⟨n1, p1, t1⟩ := v1
          rw [h1] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
          rw [← hdn.1]; rfl
      rcases ns with _ | ⟨n0, _ | _⟩ <;> simp at hlen1
      by_cases hpe : p = rend <;> simp [hpe, hdn, compBool, hfit]
  · simp [show s + 2 > rend by omega, hfit, throw, throwThe, MonadExceptOf.throw]

theorem rdata_spec_nxt (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 30#u16 cls := by
  have hfmt : Dns.rdataFormat (30#u16).val cls.val = .nxt := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .nxt rfl (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_true, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show ¬ s + 0 > rend by omega,
    show s + 0 ≤ rend by omega, ↓reduceIte, true_and, compBool]
  cases hdn : Dns.decodeRDataNames M true rend 1 (s + 0) tbl with
  | error _ => simp [hdn]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    by_cases hpe : p = rend
    · simp [hpe, hdn, throw, throwThe, MonadExceptOf.throw]
    · simp only [hpe, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases h128 : Dns.octet M p < 128
      · simp only [h128, ↓reduceIte, forall_const]
        by_cases hbad : rend - p < 4 ∨ rend - p > 16 ∨ Dns.octet M (rend - 1) = 0 ∨ Dns.octet M (p + 3) / 2 % 2 ≠ 1
        · simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          rintro ⟨ns', p', tbl'', hdn', hcond⟩
          obtain ⟨-, rfl, -⟩ := hdn'; omega
        · simp only [hbad, ↓reduceIte]
          exact ⟨ns, p, rfl, by omega⟩
      · simp [h128, hpe]

theorem rdata_spec_nsec (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 47#u16 cls := by
  have hfmt : Dns.rdataFormat (47#u16).val cls.val = .nsec := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .nsec rfl (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show ¬ s + 0 > rend by omega,
    show s + 0 ≤ rend by omega, ↓reduceIte, true_and, compBool]
  cases hdn : Dns.decodeRDataNames M false rend 1 (s + 0) tbl with
  | error _ => simp [hdn]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    by_cases hbad : p = rend ∨ (!Dns.typeBitmaps M rend p) = true
    · simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      rintro ⟨ns', p', tbl'', hdn', hne, hbm⟩
      obtain ⟨-, rfl, -⟩ := hdn'
      rcases hbad with rfl | hbm'
      · exact hne rfl
      · rw [hbm] at hbm'; cases hbm'
    · simp only [hbad, ↓reduceIte]
      have hne : p ≠ rend := fun h => hbad (Or.inl h)
      have hbm : Dns.typeBitmaps M rend p = true := by
        cases hb : Dns.typeBitmaps M rend p
        · exact absurd (Or.inr (by simp [hb])) hbad
        · rfl
      exact ⟨ns, p, rfl, hne, hbm⟩

theorem rdata_spec_svcb (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind : U16) (hk : kind = 64#u16 ∨ kind = 65#u16) :
    RDataKindSpec M tbl s rend kind 1#u16 := by
  have hfmt : Dns.rdataFormat kind.val (1#u16).val = .svcb := by
    rcases hk with rfl | rfl <;>
      simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
        Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
        Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt,
        Dns.RRType.aaaa]
  have hlay : dns_message.rdata_layout kind 1#u16 = ok (some ⟨2#u8, 1#u8, .SvcParams, .Refused⟩) := by
    rcases hk with rfl | rfl <;> rfl
  refine .svcb hlay (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (2#u8 : U8).val = 2 from rfl,
    show (1#u8 : U8).val = 1 from rfl, compBool]
  by_cases hfit : s + 2 ≤ rend
  · simp only [show ¬ s + 2 > rend by omega, hfit, ↓reduceIte, true_and]
    cases hdn : Dns.decodeRDataNames M false rend 1 (s + 2) tbl with
    | error _ => simp [hdn]
    | ok r =>
      obtain ⟨ns, p, tbl'⟩ := r
      cases hsp : Dns.svcParams M rend p with
      | false => simp [hsp, hdn, throw, throwThe, MonadExceptOf.throw]
      | true => simp [hsp, hdn]
  · simp [show s + 2 > rend by omega, hfit, throw, throwThe, MonadExceptOf.throw]

theorem rdata_spec_tsig (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 250#u16 cls := by
  have hfmt : Dns.rdataFormat (250#u16).val cls.val = .tsig := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .tsig (rdata_layout_250 cls) (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show ¬ s + 0 > rend by omega,
    show s + 0 ≤ rend by omega, ↓reduceIte, true_and, compBool]
  cases hdn : Dns.decodeRDataNames M false rend 1 (s + 0) tbl with
  | error _ => simp [hdn]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    by_cases h10 : p + 10 ≤ rend
    · simp only [show ¬ p + 10 > rend by omega, h10, ↓reduceIte, true_and]
      by_cases h16 : p + 10 + Dns.be16 M (p + 8) + 6 ≤ rend
      · simp only [show ¬ p + 10 + Dns.be16 M (p + 8) + 6 > rend by omega, h16, ↓reduceIte, true_and]
        by_cases heq : p + 10 + Dns.be16 M (p + 8) + 6 +
            Dns.be16 M (p + 10 + Dns.be16 M (p + 8) + 4) = rend
        · simp [Dns.expectEnd, heq, h10, h16, pure, Except.pure]
        · simp only [Dns.expectEnd, heq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          rintro ⟨ns', p', tbl'', hdn', -, -, heq'⟩
          obtain ⟨-, rfl, -⟩ := hdn'; exact heq heq'
      · simp only [show p + 10 + Dns.be16 M (p + 8) + 6 > rend by omega, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
        rintro ⟨ns', p', tbl'', hdn', -, h16', -⟩
        obtain ⟨-, rfl, -⟩ := hdn'; exact h16 h16'
    · simp only [show p + 10 > rend by omega, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      rintro ⟨ns', p', tbl'', hdn', h10', -⟩
      obtain ⟨-, rfl, -⟩ := hdn'; exact h10 h10'

theorem rdata_spec_caa (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 257#u16 cls := by
  have hfmt : Dns.rdataFormat (257#u16).val cls.val = .caa := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .caa (rdata_layout_257 cls) (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    Nat.add_zero, Dns.decodeRDataNames, hsle, true_and, compBool]
  by_cases h2 : s + 2 ≤ rend ∧ Dns.octet M (s + 1) ≠ 0
  · have hnotbad : ¬ (s + 2 > rend ∨ Dns.octet M (s + 1) = 0) := by omega
    simp only [hnotbad, ↓reduceIte]
    simp only [h2.1, h2.2, ne_eq, not_false_eq_true, true_and]
    by_cases hfit : s + (2 + Dns.octet M (s + 1)) ≤ rend
    · simp only [show ¬ s + (2 + Dns.octet M (s + 1)) > rend by omega,
        hfit, ↓reduceIte, Nat.add_sub_cancel_left]
      cases hall : (Dns.slice M (s + 2) (Dns.octet M (s + 1))).all
          (fun b => (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
            (97 ≤ b.toNat && b.toNat ≤ 122)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
        rintro ⟨ns, p, tbl', heq, -, -, -, hall'⟩
        obtain ⟨-, rfl, -⟩ := heq; rw [hall] at hall'; cases hall'
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨[], s, rfl, h2.1, h2.2, hfit, hall⟩
    · simp only [show s + (2 + Dns.octet M (s + 1)) > rend by omega,
        ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      rintro ⟨ns, p, tbl', heq, -, -, hfit', -⟩
      obtain ⟨-, rfl, -⟩ := heq; exact hfit hfit'
  · have hbad : s + 2 > rend ∨ Dns.octet M (s + 1) = 0 := by omega
    simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
    rintro ⟨ns, p, tbl', heq, h2', hnz', -⟩
    obtain ⟨-, rfl, -⟩ := heq; exact h2 ⟨h2', hnz'⟩

theorem rdata_kind_classify (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (hsle : s ≤ rend)
    (hnot13 : kind ≠ 13#u16) (hnot16 : kind ≠ 16#u16)
    (hA : ¬ (cls = 1#u16 ∧ kind = 1#u16))
    (hAAAA : ¬ (cls = 1#u16 ∧ kind = 28#u16))
    (hWKS : ¬ (cls = 1#u16 ∧ kind = 11#u16))
    (hA6 : ¬ (cls = 1#u16 ∧ kind = 38#u16))
    (hNAPTR : kind ≠ 35#u16) :
    RDataKindSpec M tbl s rend kind cls := by
  -- Standard 1-name types: NS(2), MD(3), MF(4), CNAME(5), MB(7), MG(8), MR(9), PTR(12)
  by_cases h2 : kind = 2#u16
  · subst h2; exact rdata_spec_oneName M tbl s rend 2#u16 cls .ns .ns hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns]) rfl rfl
  by_cases h3 : kind = 3#u16
  · subst h3; exact rdata_spec_oneName M tbl s rend 3#u16 cls .md .md hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md]) rfl rfl
  by_cases h4 : kind = 4#u16
  · subst h4; exact rdata_spec_oneName M tbl s rend 4#u16 cls .mf .mf hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf]) rfl rfl
  by_cases h5 : kind = 5#u16
  · subst h5; exact rdata_spec_oneName M tbl s rend 5#u16 cls .cname .cname hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname]) rfl rfl
  by_cases h7 : kind = 7#u16
  · subst h7; exact rdata_spec_oneName M tbl s rend 7#u16 cls .mb .mb hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb]) rfl rfl
  by_cases h8 : kind = 8#u16
  · subst h8; exact rdata_spec_oneName M tbl s rend 8#u16 cls .mg .mg hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg]) rfl rfl
  by_cases h9 : kind = 9#u16
  · subst h9; exact rdata_spec_oneName M tbl s rend 9#u16 cls .mr .mr hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr]) rfl rfl
  by_cases h12k : kind = 12#u16
  · subst h12k; exact rdata_spec_oneName M tbl s rend 12#u16 cls .ptr .ptr hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr]) rfl rfl
  -- SOA(6), MINFO(14), MX(15)
  by_cases h6 : kind = 6#u16
  · subst h6; exact rdata_spec_soa M tbl s rend cls hsle
  by_cases h14 : kind = 14#u16
  · subst h14; exact rdata_spec_minfo M tbl s rend cls hsle
  by_cases h15 : kind = 15#u16
  · subst h15; exact rdata_spec_mx M tbl s rend cls
  -- Extension fixed-0-tail formats: RP(17), AFSDB(18), RT(21), PX(26,IN), SRV(33,IN), KX(36,IN), DNAME(39)
  by_cases h17 : kind = 17#u16
  · subst h17
    exact rdata_spec_ext_fixed0 M tbl s rend 17#u16 cls .rp 0#u8 2#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (0#u8 : U8).val = 0 from rfl,
          show (2#u8 : U8).val = 2 from rfl, compBool, show ¬ s + 0 > rend by omega, ↓reduceIte]
        cases Dns.decodeRDataNames M true rend 2 (s + 0) tbl with
        | error _ => rfl
        | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h18 : kind = 18#u16
  · subst h18
    exact rdata_spec_ext_fixed0 M tbl s rend 18#u16 cls .afsdb 2#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h21 : kind = 21#u16
  · subst h21
    exact rdata_spec_ext_fixed0 M tbl s rend 21#u16 cls .rt 2#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h26 : kind = 26#u16 ∧ cls = 1#u16
  · obtain ⟨rfl, rfl⟩ := h26
    exact rdata_spec_ext_fixed0 M tbl s rend 26#u16 1#u16 .px 2#u8 2#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 2 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h33 : kind = 33#u16 ∧ cls = 1#u16
  · obtain ⟨rfl, rfl⟩ := h33
    exact rdata_spec_ext_fixed0 M tbl s rend 33#u16 1#u16 .srv 6#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (6#u8 : U8).val = 6 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 6 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 6) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h36 : kind = 36#u16 ∧ cls = 1#u16
  · obtain ⟨rfl, rfl⟩ := h36
    exact rdata_spec_ext_fixed0 M tbl s rend 36#u16 1#u16 .kx 2#u8 1#u8 .Refused
      (by simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M false rend 1 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h39 : kind = 39#u16
  · subst h39
    exact rdata_spec_ext_fixed0 M tbl s rend 39#u16 cls .dname 0#u8 1#u8 .Refused
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (0#u8 : U8).val = 0 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool, show ¬ s + 0 > rend by omega, ↓reduceIte]
        cases Dns.decodeRDataNames M false rend 1 (s + 0) tbl with
        | error _ => rfl
        | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  -- Extension Rest-tail formats: SIG(24), KEY(25,48,60), DS(43,59), RRSIG(46)
  by_cases h24 : kind = 24#u16
  · subst h24
    exact rdata_spec_ext_rest M tbl s rend 24#u16 cls .sig 18#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, show (18#u8 : U8).val = 18 from rfl, show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 18 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 18) tbl <;> rfl)
  by_cases h46 : kind = 46#u16
  · subst h46
    exact rdata_spec_ext_rest M tbl s rend 46#u16 cls .rrsig 18#u8 1#u8 .Refused
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      rfl (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
          Bind.bind, Except.bind, pure, Except.pure, show (18#u8 : U8).val = 18 from rfl, show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 18 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M false rend 1 (s + 18) tbl <;> rfl)
  by_cases hkey : kind = 25#u16 ∨ kind = 48#u16 ∨ kind = 60#u16
  · have hfmt : Dns.rdataFormat kind.val cls.val = .key := by
      rcases hkey with rfl | rfl | rfl <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    have hlay : dns_message.rdata_layout kind cls = ok (some ⟨4#u8, 0#u8, .Rest, .Refused⟩) := by
      rcases hkey with rfl | rfl | rfl <;> rfl
    exact rdata_spec_ext_rest M tbl s rend kind cls .key 4#u8 0#u8 .Refused hfmt hlay (by decide) rfl (by
      simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
        Bind.bind, Except.bind, pure, Except.pure, show (4#u8 : U8).val = 4 from rfl, show (0#u8 : U8).val = 0 from rfl, compBool]
      by_cases h : s + 4 > rend
      · simp [h, throw, throwThe, MonadExceptOf.throw]
      · simp [h, Dns.decodeRDataNames, pure, Except.pure])
  by_cases hds : kind = 43#u16 ∨ kind = 59#u16
  · have hfmt : Dns.rdataFormat kind.val cls.val = .ds := by
      rcases hds with rfl | rfl <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    have hlay : dns_message.rdata_layout kind cls = ok (some ⟨4#u8, 0#u8, .Rest, .Refused⟩) := by
      rcases hds with rfl | rfl <;> rfl
    exact rdata_spec_ext_rest M tbl s rend kind cls .ds 4#u8 0#u8 .Refused hfmt hlay (by decide) rfl (by
      simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
        Bind.bind, Except.bind, pure, Except.pure, show (4#u8 : U8).val = 4 from rfl, show (0#u8 : U8).val = 0 from rfl, compBool]
      by_cases h : s + 4 > rend
      · simp [h, throw, throwThe, MonadExceptOf.throw]
      · simp [h, Dns.decodeRDataNames, pure, Except.pure])
  -- Specialized tail extension formats: NXT(30), NSEC(47), SVCB(64/65, IN), TSIG(250), CAA(257)
  by_cases h30 : kind = 30#u16
  · subst h30; exact rdata_spec_nxt M tbl s rend cls hsle
  by_cases h47 : kind = 47#u16
  · subst h47; exact rdata_spec_nsec M tbl s rend cls hsle
  by_cases hsvcb : (kind = 64#u16 ∨ kind = 65#u16) ∧ cls = 1#u16
  · obtain ⟨hksv, rfl⟩ := hsvcb; exact rdata_spec_svcb M tbl s rend kind hksv
  by_cases h250 : kind = 250#u16
  · subst h250; exact rdata_spec_tsig M tbl s rend cls hsle
  by_cases h257 : kind = 257#u16
  · subst h257; exact rdata_spec_caa M tbl s rend cls hsle
  -- Catch-all: every remaining `(kind, cls)` is NULL or Unknown (Opaque)!
  have hlay_none : dns_message.rdata_layout kind cls = ok none :=
    rdata_layout_none kind cls h2 h3 h4 h5 h6 h7 h8 h9 h12k h14 h15 h17 h18 h21 h24
      (fun h => hkey (Or.inl h)) (fun h => hkey (Or.inr (Or.inl h))) (fun h => hkey (Or.inr (Or.inr h)))
      (fun h => hds (Or.inl h)) (fun h => hds (Or.inr h)) h30 h39 h46 h47 h250 h257
      h26 h33 h36 (fun h => hsvcb ⟨Or.inl h.1, h.2⟩) (fun h => hsvcb ⟨Or.inr h.1, h.2⟩)
  have hfmt_opq : Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown :=
    rdataFormat_opaque_of_other kind cls hnot13 hnot16 hA hAAAA hWKS hA6 hNAPTR
      h2 h3 h4 h5 h6 h7 h8 h9 h12k h14 h15 h17 h18 h21 h24
      (fun h => hkey (Or.inl h)) (fun h => hkey (Or.inr (Or.inl h))) (fun h => hkey (Or.inr (Or.inr h)))
      (fun h => hds (Or.inl h)) (fun h => hds (Or.inr h)) h30 h39 h46 h47 h250 h257
      h26 h33 h36 (fun h => hsvcb ⟨Or.inl h.1, h.2⟩) (fun h => hsvcb ⟨Or.inr h.1, h.2⟩)
  exact .opaque hlay_none hfmt_opq

/-- **Complete RDATA / OPT stage theorem for `ReadMessage`.**
From `fixed_done` having just read a record's 10 fixed bytes (`kind`, `cls`, `rdlen`),
running `DataRule::new` and then either `record_done` (when `rdlen = 0`) or `ReadMessage::run`
over the RDATA `[start, rend)` (when `rdlen > 0` and `rend ≤ msg.length`):
- for TYPE 41 (OPT): succeeds iff `Dns.decodeOptions wire(msg) rend start = .ok opts`,
  preserving `lengths` (`tbl`) and advancing `offset` to `rend`.
- for every other TYPE/CLASS: succeeds iff
  `Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) start rend = .ok (rd, tbl')`,
  updating `lengths` to represent `tbl'` and advancing `offset` to `rend`. -/
theorem data_stage_rfc (msg : List U8) (bytes : Slice U8) (rest : List U8)
    (kind cls rdlen : U16) (m : RM) (taken : Usize) (tbl : Dns.Table)
    (rend : Nat) (hrend : rend = m.offset.val + rdlen.val)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take rdlen.val ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) (ho : m.out = none) :
    ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
    match rNew with
    | .Err _ =>
      kind ≠ 41#u16 ∧
      ∀ rd tbl', Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend ≠ .ok (rd, tbl')
    | .Ok rule =>
      let mData := { m with stage := .Data, data := rule }
      (rdlen = 0#u16 →
        ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then
            res = .Ok () ∧ (∃ opts, Dns.decodeOptions wire(msg) rend m.offset.val = .ok opts) ∧
            Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
              (.Record (secOf m.section.val) m.record)
          else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') =>
              res = .Ok () ∧ TableRep m.lengths tbl' ∧
              Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
                (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
      (rdlen ≠ 0#u16 →
        ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then
            match Dns.decodeOptions wire(msg) rend m.offset.val with
            | .ok _ =>
              t.val = taken.val + rdlen.val ∧
              Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
                (.Record (secOf m.section.val) m.record)
            | .error _ =>
              ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
          else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') =>
              t.val = taken.val + rdlen.val ∧
              ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m'
                  (.Record (secOf m.section.val) m.record)
            | .error _ =>
              ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
  have hlen_val : (core.convert.num.FromUsizeU16.from rdlen).val = rdlen.val :=
    core.convert.num.FromUsizeU16.from_val_eq rdlen
  have hrd_sub : rend - m.offset.val = rdlen.val := by omega
  have hdrop' : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest := by
    rw [hrd_sub]; exact hdrop
  let y := (msg.drop m.offset.val).take rdlen.val
  have hylen : y.length = rdlen.val := by simp [y]; omega
  have hpost_y : wire(msg).drop m.offset.val = wire(y) ++ wire(msg.drop rend) := by
    simpa [y, hrd_sub] using wire_drop_take_append msg m.offset.val rend (by omega)
  -- Case 1: OPT (kind = 41)
  by_cases hk41 : kind = 41#u16
  · subst hk41
    refine ⟨.Ok (.Options 0#u8 0#u16 0#u16), by simp [dns_message.DataRule.new], ?_, ?_⟩
    · intro h0; subst h0
      have hoff_eq : m.offset = m.record.data.end := UScalar.eq_of_val_eq (by rw [hE, hrend]; rfl)
      obtain ⟨res, m', hrd, hok, -⟩ := record_done_spec { m with stage := .Data, data := .Options 0#u8 0#u16 0#u16 }
        hs1 hs3 hcnt (.Ok ()) rfl
      obtain ⟨rfl, hcomp⟩ := hok rfl
      refine ⟨.Ok (), m', hrd, ?_⟩
      simp only [↓reduceIte]
      exact ⟨trivial, ⟨[], by rw [Dns.decodeOptions]; simp [hrend]⟩, Completed.of_stage_data (by simpa [hoff_eq] using hcomp)⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hok, herr⟩ := loop_options_from bytes rest y.length
        { m with stage := .Data, data := .Options 0#u8 0#u16 0#u16 } taken y 0#u16 0#u16 rfl
        (by omega) hdrop rfl ho rfl (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      have hsh := DnsFraming.decodeOptions_shift (wire(msg.take m.offset.val)) wire(y) (wire(msg.drop rend)) 0
      have hjoin : wire(msg.take m.offset.val) ++ wire(y) ++ wire(msg.drop rend) = wire(msg) := by
        rw [List.append_assoc, ← hpost_y, List.map_take, List.take_append_drop]
      simp only [hjoin, List.length_map, List.length_take, Nat.min_eq_left (by omega : m.offset.val ≤ msg.length),
        hylen, Nat.add_zero, ← hrend] at hsh
      refine ⟨t, m', hrun, ?_⟩
      simp only [↓reduceIte, hsh]
      cases hdo : Dns.decodeOptions wire(y) rdlen.val 0 with
      | ok opts =>
        obtain ⟨ht, hcomp⟩ := hok ⟨opts, by simpa [hylen] using hdo⟩
        exact ⟨by rw [ht, hylen], hcomp⟩
      | error _ =>
        exact herr (by rintro ⟨opts, h⟩; rw [hylen, hdo] at h; cases h)
  -- Case 2: TXT (16) and HINFO (13)
  by_cases hkchars : kind = 16#u16 ∨ kind = 13#u16
  · have hnew := DnsChars.new_chars kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset hkchars
    refine ⟨.Ok (.Characters 0#u8 0#usize (decide (kind = 13#u16))), hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hfin : dns_message.DataRule.finish (.Characters 0#u8 0#usize (decide (kind = 13#u16))) = ok (.Err .Rdata) := by
        rcases hkchars with rfl | rfl <;> simp [dns_message.DataRule.finish]
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec
        { m with stage := .Data, data := .Characters 0#u8 0#usize (decide (kind = 13#u16)) }
        hs1 hs3 hcnt (.Err .Rdata) hfin
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have hspec_err : ∃ err, Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend = .error err := by
        rcases hkchars with rfl | rfl
        · rw [show (16#u16 : U16).val = 16 from rfl, DnsChars.fmt_txt, hrend]
          exact ⟨.txtWithoutStrings, by simp [Dns.decodeRData, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]⟩
        · rw [show (13#u16 : U16).val = 13 from rfl, DnsChars.fmt_hinfo, hrend]
          exact ⟨.characterStringPastEnd, by simp [Dns.decodeRData, Dns.decodeCharString, Bind.bind, Except.bind]⟩
      obtain ⟨err, herr'⟩ := hspec_err; rw [herr']; exact ⟨.Rdata, herr .Rdata rfl⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      have hchars_rfc : ∃ st, List.foldlM DnsChars.step (.Characters 0#u8 0#usize (decide (kind = 13#u16)), m.lengths, m.labels, m.offset) y = ok st ∧
          (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔
            ∃ v, Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend = .ok v) := by
        rcases hkchars with rfl | rfl
        · obtain ⟨rule, hrule, st, hf, hiff⟩ := DnsChars.txt_rfc y wire(msg) m.offset.val (wire(msg.drop rend))
            hpost_y cls (core.convert.num.FromUsizeU16.from rdlen) m.offset m.lengths m.labels true tbl
            (by rw [hylen]; omega) (by rw [hylen]; omega)
          rw [hnew, ok.injEq, core.result.Result.Ok.injEq] at hrule; subst hrule
          exact ⟨st, by rw [← DnsChars.step_eq_fun] at hf; exact hf, by rw [hrend, ← hylen]; exact hiff⟩
        · obtain ⟨rule, hrule, st, hf, hiff⟩ := DnsChars.hinfo_rfc y wire(msg) m.offset.val (wire(msg.drop rend))
            hpost_y cls (core.convert.num.FromUsizeU16.from rdlen) m.offset m.lengths m.labels true tbl
            (by rw [hylen]; omega) (by rw [hylen]; omega)
          rw [hnew, ok.injEq, core.result.Result.Ok.injEq] at hrule; subst hrule
          exact ⟨st, by rw [← DnsChars.step_eq_fun] at hf; exact hf, by rw [hrend, ← hylen]; exact hiff⟩
      obtain ⟨st, hfold, hiff⟩ := hchars_rfc
      obtain ⟨t, m', hrun, hok, herr⟩ := loop_chars_exact bytes rest y.length
        { m with stage := .Data, data := .Characters 0#u8 0#usize (decide (kind = 13#u16)) }
        taken y 0#u8 0#usize (decide (kind = 13#u16)) st rfl (by omega) hdrop rfl ho rfl
        (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) (by simp; rw [hylen]; omega) hs1 hs3 hcnt hfold
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have htbl_keep : ∀ rd tbl', Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend = .ok (rd, tbl') → tbl' = tbl := by
        intro rd tbl' h
        rcases hkchars with rfl | rfl
        · rw [show (16#u16 : U16).val = 16 from rfl, DnsChars.fmt_txt] at h
          simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          · cases hcs : Dns.decodeCharStrings wire(msg) rend m.offset.val with
            | error _ => rw [hcs] at h; cases h
            | ok v => rw [hcs] at h; simp at h; exact h.2.symm
        · rw [show (13#u16 : U16).val = 13 from rfl, DnsChars.fmt_hinfo] at h
          simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure] at h
          cases h1 : Dns.decodeCharString wire(msg) rend m.offset.val with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; dsimp only at h
            cases h2 : Dns.decodeCharString wire(msg) rend v1.2 with
            | error _ => rw [h2] at h; cases h
            | ok v2 =>
              rw [h2] at h; dsimp only at h
              cases h3 : Dns.expectEnd v2.2 rend with
              | error _ => rw [h3] at h; cases h
              | ok v3 => rw [h3] at h; simp at h; exact h.2.symm
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        obtain ⟨rd, tbl'⟩ := r
        have hte := htbl_keep rd tbl' hdr; subst tbl'
        obtain ⟨ht, hcomp⟩ := hok (hiff.mpr ⟨(rd, tbl), hdr⟩)
        exact ⟨by rw [ht, hylen], m.lengths, hrep, hcomp⟩
      | error _ =>
        exact herr (fun h => by obtain ⟨v, hv⟩ := hiff.mp h; rw [hdr] at hv; cases hv)
  -- Helper: `DataRule.new` step when `kind ≠ 41, 13, 16`
  have hnot13 : kind ≠ 13#u16 := fun h => hkchars (Or.inr h)
  have hnot16 : kind ≠ 16#u16 := fun h => hkchars (Or.inl h)
  -- Case 3: Class IN special fixed-length / A6 types (`kind ∈ {1, 28, 11, 38}` and `cls = 1`)
  by_cases hA : cls = 1#u16 ∧ kind = 1#u16
  · obtain ⟨rfl, rfl⟩ := hA
    have hfmt : Dns.rdataFormat (1#u16).val (1#u16).val = .a := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRClass.inet]
    by_cases h4 : rdlen = 4#u16
    · subst h4
      have hnew : dns_message.DataRule.new 1#u16 1#u16 (core.convert.num.FromUsizeU16.from 4#u16) m.offset = ok (.Ok .Opaque) := by
        rw [dataRule_new_a, ite_eq_left (UScalar.eq_of_val_eq (by rw [hlen_val]; rfl))]
      refine ⟨.Ok .Opaque, hnew, (fun h => by cases h), fun _ => ?_⟩
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by rw [hylen]; decide) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (1#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.expectEnd, hrend, show (4#u16 : U16).val = 4 from rfl, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨by rw [ht, hylen]; rfl, m.lengths, hrep, hcomp⟩
    · have hne4 : core.convert.num.FromUsizeU16.from rdlen ≠ 4#usize := fun h => h4 (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val h; rw [hlen_val] at this; exact this))
      have hnew : dns_message.DataRule.new 1#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Err .Rdata) := by
        rw [dataRule_new_a, ite_eq_right hne4]
      refine ⟨.Err .Rdata, hnew, by decide, fun rd tbl' h => ?_⟩
      rw [hfmt] at h
      have hne : m.offset.val + 4 ≠ rend := fun he => h4 (UScalar.eq_of_val_eq (show rdlen.val = 4 by omega))
      simp [Dns.decodeRData, Dns.expectEnd, hne, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  by_cases hAAAA : cls = 1#u16 ∧ kind = 28#u16
  · obtain ⟨rfl, rfl⟩ := hAAAA
    have hfmt : Dns.rdataFormat (28#u16).val (1#u16).val = .aaaa := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
        Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    by_cases h16 : rdlen = 16#u16
    · subst h16
      have hnew : dns_message.DataRule.new 28#u16 1#u16 (core.convert.num.FromUsizeU16.from 16#u16) m.offset = ok (.Ok .Opaque) := by
        rw [dataRule_new_aaaa, ite_eq_left (UScalar.eq_of_val_eq (by rw [hlen_val]; rfl))]
      refine ⟨.Ok .Opaque, hnew, (fun h => by cases h), fun _ => ?_⟩
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by rw [hylen]; decide) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (28#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.expectEnd, hrend, show (16#u16 : U16).val = 16 from rfl, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨by rw [ht, hylen]; rfl, m.lengths, hrep, hcomp⟩
    · have hne16 : core.convert.num.FromUsizeU16.from rdlen ≠ 16#usize := fun h => h16 (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val h; rw [hlen_val] at this; exact this))
      have hnew : dns_message.DataRule.new 28#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Err .Rdata) := by
        rw [dataRule_new_aaaa, ite_eq_right hne16]
      refine ⟨.Err .Rdata, hnew, by decide, fun rd tbl' h => ?_⟩
      rw [hfmt] at h
      have hne : m.offset.val + 16 ≠ rend := fun he => h16 (UScalar.eq_of_val_eq (show rdlen.val = 16 by omega))
      simp [Dns.decodeRData, Dns.expectEnd, hne, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  by_cases hWKS : cls = 1#u16 ∧ kind = 11#u16
  · obtain ⟨rfl, rfl⟩ := hWKS
    have hfmt : Dns.rdataFormat (11#u16).val (1#u16).val = .wks := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRClass.inet]
    by_cases h5 : 5 ≤ rdlen.val
    · have hnlt5 : ¬ (core.convert.num.FromUsizeU16.from rdlen < 5#usize) := by
        simp [UScalar.lt_equiv, hlen_val]; omega
      have hnew : dns_message.DataRule.new 11#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Ok .Opaque) := by
        rw [dataRule_new_wks, ite_eq_right hnlt5]
      refine ⟨.Ok .Opaque, hnew, (fun h => by subst h; simp at h5), fun _ => ?_⟩
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by omega) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (11#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        show ¬ m.offset.val + 5 > rend by omega, pure, Except.pure]
      exact ⟨by rw [ht, hylen], m.lengths, hrep, hcomp⟩
    · have hlt5 : core.convert.num.FromUsizeU16.from rdlen < 5#usize := by
        simp [UScalar.lt_equiv, hlen_val]; omega
      have hnew : dns_message.DataRule.new 11#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Err .Rdata) := by
        rw [dataRule_new_wks, ite_eq_left hlt5]
      refine ⟨.Err .Rdata, hnew, by decide, fun rd tbl' h => ?_⟩
      rw [hfmt] at h
      simp [Dns.decodeRData, show m.offset.val + 5 > rend by omega, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hA6 : cls = 1#u16 ∧ kind = 38#u16
  · obtain ⟨rfl, rfl⟩ := hA6
    have hfmt : Dns.rdataFormat (38#u16).val (1#u16).val = .a6 := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
        Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    have hnew : dns_message.DataRule.new 38#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Ok .A6) :=
      dataRule_new_a6 _ _
    refine ⟨.Ok .A6, hnew, ?_, ?_⟩
    · intro h0; subst h0
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec { m with stage := .Data, data := .A6 }
        hs1 hs3 hcnt (.Err .Rdata) rfl
      refine ⟨res, m', hrd, ?_⟩
      simp only [show ¬ (38#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.decodeExtension, Dns.extensionLayout, hrend, show (0#u16 : U16).val = 0 from rfl,
        Nat.add_zero, true_or, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
      exact ⟨.Rdata, herr .Rdata rfl⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := loop_a6 msg bytes rest rend { m with stage := .Data, data := .A6 }
        taken tbl rfl ho rfl hrep hprior h12 hE (by simp only; omega) hlim hmax hdrop' hs1 hs3 hcnt
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (38#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData]
      rw [hrd_sub] at hout; exact hout
  -- Case 4: NAPTR (35, any class)
  by_cases hNAPTR : kind = 35#u16
  · subst hNAPTR
    have hfmt : Dns.rdataFormat (35#u16).val cls.val = .naptr := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
        Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    have hnew : dns_message.DataRule.new 35#u16 cls (core.convert.num.FromUsizeU16.from rdlen) m.offset =
        ok (.Ok (.Naptr 4#u8 0#u8 0#u8)) :=
      dataRule_new_naptr cls _ _
    refine ⟨.Ok (.Naptr 4#u8 0#u8 0#u8), hnew, ?_, ?_⟩
    · intro h0; subst h0
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec { m with stage := .Data, data := .Naptr 4#u8 0#u8 0#u8 }
        hs1 hs3 hcnt (.Err .Rdata) rfl
      refine ⟨res, m', hrd, ?_⟩
      simp only [show ¬ (35#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.decodeExtension, Dns.extensionLayout, hrend, show (0#u16 : U16).val = 0 from rfl,
        Nat.add_zero, show m.offset.val + 4 > m.offset.val by omega, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, Bind.bind, Except.bind]
      exact ⟨.Rdata, herr .Rdata rfl⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := loop_naptr msg bytes rest rend
        { m with stage := .Data, data := .Naptr 4#u8 0#u8 0#u8 } taken tbl rfl ho rfl hrep hprior
        h12 hE (by simp only; omega) hlim hmax hdrop' hs1 hs3 hcnt
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (35#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData]
      rw [hrd_sub] at hout; exact hout
  -- Case 5: Everything else goes through `rdata_layout kind cls`!
  have hnew_layout : dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = (do
      let o ← dns_message.rdata_layout kind cls
      match o with
      | none => ok (.Ok .Opaque)
      | some layout => do
        let tr ← dns_message.TailRule.new layout.tail
        let i ← lift (core.convert.num.FromUsizeU8.from layout.skip)
        let o1 ← lift (Usize.checked_add m.offset i)
        let r ← core.option.Option.ok_or o1 dns_message.Error.Length
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let ns ← dns_message.NameScan.new val layout.compressed
          ok (.Ok (.Names layout.skip layout.names tr ns))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) := by
    rw [dataRule_new_nonchars kind cls _ m.offset hk41 hnot13 hnot16]
    have h1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 4#usize) ∨
        (kind = 28#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 16#usize) ∨
        (kind = 11#u16 ∧ core.convert.num.FromUsizeU16.from rdlen < 5#usize))) := by
      rintro ⟨hc, ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩⟩
      · exact hA ⟨hc, hk⟩
      · exact hAAAA ⟨hc, hk⟩
      · exact hWKS ⟨hc, hk⟩
    rw [ite_eq_right h1, ite_eq_right hA6, ite_eq_right hNAPTR]
  -- Helper for any layout row `(sk, lf, tl, c)` with `sk ≤ 18`!
  have hrow_ok : ∀ (sk lf : U8) (tl : dns_message.Tail) (c : dns_message.Compressed),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, tl, c⟩) → sk.val ≤ 18 →
      ∃ tr s0, dns_message.TailRule.new tl = ok tr ∧ s0.val = m.offset.val + sk.val ∧
        dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset =
          ok (.Ok (.Names sk lf tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩)) := by
    intro sk lf tl c hlay hsk18
    obtain ⟨s0, hs0, hs0v⟩ := DnsName.usize_add_some m.offset (core.convert.num.FromUsizeU8.from sk)
      (by rw [core.convert.num.FromUsizeU8.from_val_eq]; omega)
    obtain ⟨tr, htr⟩ : ∃ tr, dns_message.TailRule.new tl = ok tr := by cases tl <;> exact ⟨_, rfl⟩
    refine ⟨tr, s0, htr, by rw [hs0v, core.convert.num.FromUsizeU8.from_val_eq], ?_⟩
    rw [hnew_layout, hlay, bind_ok]
    simp [htr, lift, hs0, core.option.Option.ok_or, Library.result_branch_ok, dns_message.NameScan.new]
  -- Helper for opaque (`rdata_layout = ok none`) when `rdataFormat = .null` or `.unknown`.
  have hopaque_done : dns_message.rdata_layout kind cls = ok none →
      (Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro hnone hfmt
    refine ⟨.Ok .Opaque, by rw [hnew_layout, hnone, bind_ok], ?_, ?_⟩
    · intro h0; subst h0
      have hoff_eq : m.offset = m.record.data.end := UScalar.eq_of_val_eq (by rw [hE, hrend]; rfl)
      obtain ⟨res, m', hrd, hok, -⟩ := record_done_spec { m with stage := .Data, data := .Opaque } hs1 hs3 hcnt (.Ok ()) rfl
      obtain ⟨rfl, hcomp⟩ := hok rfl
      refine ⟨.Ok (), m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      rcases hfmt with hfmt | hfmt <;>
        (rw [hfmt]; simp only [Dns.decodeRData, pure, Except.pure]; exact ⟨trivial, hrep, Completed.of_stage_data (by simpa [hoff_eq] using hcomp)⟩)
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by omega) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      rcases hfmt with hfmt | hfmt <;>
        (rw [hfmt]; simp only [Dns.decodeRData, pure, Except.pure]; exact ⟨by rw [ht, hylen], m.lengths, hrep, hcomp⟩)
  -- Helper for standard `Names` row with Fixed(k) tail (`k ∈ {0, 20}`)!
  have hfixed_names : ∀ (sk lf fk : U8) (c : dns_message.Compressed),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed fk, c⟩) → sk.val ≤ 18 →
      (∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend →
        match d with
        | .ok (_, tbl') => m.offset.val + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ p + fk.val = rend
        | .error _ => ¬ (m.offset.val + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ p + fk.val = rend)) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro sk lf fk c hlay hsk18 hequiv
    obtain ⟨tr, s0, htr, hs0v, hnew⟩ := hrow_ok sk lf (.Fixed fk) c hlay hsk18
    obtain ⟨h0_disp, hpos_disp⟩ := data_names_dispatch msg bytes rest rend m taken tbl sk lf (.Fixed fk) c
      (fun p => p + fk.val = rend)
      (fun tr' fr htr' hfr => by
        simp [dns_message.TailRule.new] at htr'; subst htr'
        simp only [dns_message.TailRule.finish, dns_message.whole] at hfr
        by_cases h : fk = 0#u8
        · subst h; simp at hfr; subst hfr; simp
        · have hnz : fk.val ≠ 0 := fun h0 => h (UScalar.eq_of_val_eq (by simpa using h0))
          simp [h] at hfr; subst hfr; simp [hnz])
      (fun tr' m0 tk0 sc0 htr' hs0' ho0' hd0' hE0' hlt0' hdr0' hs10' hs30' hcnt0' => by
        simp [dns_message.TailRule.new] at htr'; subst htr'
        obtain ⟨t', m'', hrun', hout'⟩ := tail_fixed_spec m0 bytes tk0
          ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest fk sc0 hs0' ho0' hd0' hdr0'
          (by simp; omega) (by rw [hE0']; simp; omega) (by simp; omega) hs10' hs30' hcnt0'
        have heqlen : ((msg.drop m0.offset.val).take (rend - m0.offset.val)).length = fk.val ↔ m0.offset.val + fk.val = rend := by
          simp; omega
        exact ⟨t', m'', hrun', fun h => hout'.1 (heqlen.mpr h), fun h => hout'.2 (fun h' => h (heqlen.mp h'))⟩)
      hrep hprior h12 hE (by omega) hlim hmax hdrop' hs1 hs3 hcnt tr htr s0 hs0v ho
    refine ⟨_, hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hrend0 : rend = m.offset.val := by simpa [show (0#u16 : U16).val = 0 from rfl] using hrend
      obtain ⟨res, m', hrd, hok0, herr0⟩ := h0_disp hrend0.symm
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hpf⟩ := heq
        have hsk0 : sk.val = 0 := by omega
        have hlf0 : lf.val = 0 := by
          cases hlv : lf.val with
          | zero => rfl
          | succ k' =>
            rw [hlv, show m.offset.val + sk.val = rend by omega] at hdn
            have hfail : ∀ t, Dns.decodeName wire(msg) t rend rend = .error .nameOutOfBounds :=
              fun t => by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
            simp [Dns.decodeRDataNames, hfail, Bind.bind, Except.bind] at hdn
        rw [hlf0, show m.offset.val + sk.val = rend by omega] at hdn
        simp [Dns.decodeRDataNames, pure, Except.pure] at hdn
        obtain ⟨-, rfl, rfl⟩ := hdn
        have hok := hok0 ⟨hsk0, hlf0, hpf⟩
        exact ⟨hok.1, hrep, hok.2⟩
      | error _ =>
        rw [hdr] at heq
        refine herr0 ?_
        rintro ⟨hsk0, hlf0, hpf⟩; apply heq
        refine ⟨by omega, [], rend, tbl, ?_, hpf⟩
        rw [hlf0, show m.offset.val + sk.val = rend by omega]; rfl
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := hpos_disp (by omega)
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hpf⟩ := heq
        rw [ite_eq_left hfit, hdn] at hout
        obtain ⟨ht, L', hrep', hcomp'⟩ := hout.1 hpf
        exact ⟨by rw [ht, hrd_sub], L', hrep', hcomp'⟩
      | error _ =>
        rw [hdr] at heq
        by_cases hfit : m.offset.val + sk.val ≤ rend
        · rw [ite_eq_left hfit] at hout
          revert hout
          cases hdn : Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl with
          | error _ => exact id
          | ok r2 =>
            obtain ⟨ns, p, tbl'⟩ := r2
            rintro ⟨-, herr2⟩
            exact herr2 (fun hpf => heq ⟨hfit, ns, p, tbl', hdn, hpf⟩)
        · rw [ite_eq_right hfit] at hout; exact hout
  -- Helper for `Names` row with `Rest` tail (SIG, RRSIG, KEY, DS)!
  have hrest_names : ∀ (sk lf : U8) (c : dns_message.Compressed),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩) → sk.val ≤ 18 →
      (∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend →
        match d with
        | .ok (_, tbl') => m.offset.val + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl')
        | .error _ => ¬ (m.offset.val + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl'))) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro sk lf c hlay hsk18 hequiv
    obtain ⟨tr, s0, htr, hs0v, hnew⟩ := hrow_ok sk lf .Rest c hlay hsk18
    obtain ⟨h0_disp, hpos_disp⟩ := data_names_dispatch msg bytes rest rend m taken tbl sk lf .Rest c
      (fun _ => True)
      (fun tr' fr htr' hfr => by simp [dns_message.TailRule.new] at htr'; subst htr'; simp [dns_message.TailRule.finish] at hfr; subst hfr; simp)
      (fun tr' m0 tk0 sc0 htr' hs0' ho0' hd0' hE0' hlt0' hdr0' hs10' hs30' hcnt0' => by
        simp [dns_message.TailRule.new] at htr'; subst htr'
        exact tail_rest_spec m0 bytes tk0 ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest sc0
          hs0' ho0' hd0' hdr0' (by simp; omega) (by rw [hE0']; simp; omega) (by simp; omega) hs10' hs30' hcnt0')
      hrep hprior h12 hE (by omega) hlim hmax hdrop' hs1 hs3 hcnt tr htr s0 hs0v ho
    refine ⟨_, hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hrend0 : rend = m.offset.val := by simpa [show (0#u16 : U16).val = 0 from rfl] using hrend
      obtain ⟨res, m', hrd, hok0, herr0⟩ := h0_disp hrend0.symm
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn⟩ := heq
        have hsk0 : sk.val = 0 := by omega
        have hlf0 : lf.val = 0 := by
          cases hlv : lf.val with
          | zero => rfl
          | succ k' =>
            rw [hlv, show m.offset.val + sk.val = rend by omega] at hdn
            have hfail : ∀ t, Dns.decodeName wire(msg) t rend rend = .error .nameOutOfBounds :=
              fun t => by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
            simp [Dns.decodeRDataNames, hfail, Bind.bind, Except.bind] at hdn
        rw [hlf0, show m.offset.val + sk.val = rend by omega] at hdn
        simp [Dns.decodeRDataNames, pure, Except.pure] at hdn
        obtain ⟨-, rfl, rfl⟩ := hdn
        have hok := hok0 ⟨hsk0, hlf0, trivial⟩
        exact ⟨hok.1, hrep, hok.2⟩
      | error _ =>
        rw [hdr] at heq
        refine herr0 ?_
        rintro ⟨hsk0, hlf0, _⟩; apply heq
        refine ⟨by omega, [], rend, tbl, ?_⟩
        rw [hlf0, show m.offset.val + sk.val = rend by omega]; rfl
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := hpos_disp (by omega)
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn⟩ := heq
        rw [ite_eq_left hfit, hdn] at hout
        obtain ⟨ht, L', hrep', hcomp'⟩ := hout.1 trivial
        exact ⟨by rw [ht, hrd_sub], L', hrep', hcomp'⟩
      | error _ =>
        rw [hdr] at heq
        by_cases hfit : m.offset.val + sk.val ≤ rend
        · rw [ite_eq_left hfit] at hout
          revert hout
          cases hdn : Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl with
          | error _ => exact id
          | ok r2 =>
            obtain ⟨ns, p, tbl'⟩ := r2
            exfalso; exact heq ⟨hfit, ns, p, tbl', hdn⟩
        · rw [ite_eq_right hfit] at hout; exact hout
  -- Helper for extension formats with specialized tails (NXT, NSEC, SVCB, TSIG, CAA)
  have hext_names : ∀ (sk lf : U8) (tl : dns_message.Tail) (c : dns_message.Compressed)
      (tailSpec : Nat → Prop),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, tl, c⟩) → sk.val ≤ 18 →
      (∀ tr fr, dns_message.TailRule.new tl = ok tr →
        dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend)) →
      (∀ (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan),
        dns_message.TailRule.new tl = ok tr →
        m0.stage = .Data → m0.out = none → m0.data = .Names 0#u8 0#u8 tr sc0 →
        m0.record.data.end.val = rend → m0.offset.val < rend →
        bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest →
        1 ≤ m0.section.val → m0.section.val ≤ 3 → m0.counts.val[m0.section.val]! ≠ 0#u16 →
        ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
          DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
            (tailSpec m0.offset.val) m0.lengths) →
      (∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend →
        match d with
        | .ok (_, tbl') => m.offset.val + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ tailSpec p
        | .error _ => ¬ (m.offset.val + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ tailSpec p)) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro sk lf tl c tailSpec hlay hsk18 hte htn hequiv
    obtain ⟨tr, s0, htr, hs0v, hnew⟩ := hrow_ok sk lf tl c hlay hsk18
    obtain ⟨h0_disp, hpos_disp⟩ := data_names_dispatch msg bytes rest rend m taken tbl sk lf tl c
      tailSpec hte htn hrep hprior h12 hE (by omega) hlim hmax hdrop' hs1 hs3 hcnt tr htr s0 hs0v ho
    refine ⟨_, hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hrend0 : rend = m.offset.val := by simpa [show (0#u16 : U16).val = 0 from rfl] using hrend
      obtain ⟨res, m', hrd, hok0, herr0⟩ := h0_disp hrend0.symm
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hts⟩ := heq
        have hsk0 : sk.val = 0 := by omega
        have hlf0 : lf.val = 0 := by
          cases hlv : lf.val with
          | zero => rfl
          | succ k' =>
            rw [hlv, show m.offset.val + sk.val = rend by omega] at hdn
            have hfail : ∀ t, Dns.decodeName wire(msg) t rend rend = .error .nameOutOfBounds :=
              fun t => by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
            simp [Dns.decodeRDataNames, hfail, Bind.bind, Except.bind] at hdn
        rw [hlf0, show m.offset.val + sk.val = rend by omega] at hdn
        simp [Dns.decodeRDataNames, pure, Except.pure] at hdn
        obtain ⟨-, rfl, rfl⟩ := hdn
        have hok := hok0 ⟨hsk0, hlf0, hts⟩
        exact ⟨hok.1, hrep, hok.2⟩
      | error _ =>
        rw [hdr] at heq
        refine herr0 ?_
        rintro ⟨hsk0, hlf0, hts⟩; apply heq
        refine ⟨by omega, [], rend, tbl, ?_, hts⟩
        rw [hlf0, show m.offset.val + sk.val = rend by omega]; rfl
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := hpos_disp (by omega)
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hts⟩ := heq
        rw [ite_eq_left hfit, hdn] at hout
        obtain ⟨ht, L', hrep', hcomp'⟩ := hout.1 hts
        exact ⟨by rw [ht, hrd_sub], L', hrep', hcomp'⟩
      | error _ =>
        rw [hdr] at heq
        by_cases hfit : m.offset.val + sk.val ≤ rend
        · rw [ite_eq_left hfit] at hout
          revert hout
          cases hdn : Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl with
          | error _ => exact id
          | ok r2 =>
            obtain ⟨ns, p, tbl'⟩ := r2
            rintro ⟨-, herr2⟩
            exact herr2 (fun hts => heq ⟨hfit, ns, p, tbl', hdn, hts⟩)
        · rw [ite_eq_right hfit] at hout; exact hout
  -- Dispatch every remaining `(kind, cls)` via the pre-proved pure spec classification!
  suffices hweak :
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) by
    obtain ⟨rNew, hnew, hr⟩ := hweak
    refine ⟨rNew, hnew, ?_⟩
    cases rNew with
    | Err _ => exact hr.elim
    | Ok rule => simpa only [hk41, ↓reduceIte] using hr
  rcases rdata_kind_classify wire(msg) tbl m.offset.val rend kind cls (by omega)
      hnot13 hnot16 hA hAAAA hWKS hA6 hNAPTR with
    ⟨hlay, hfmt⟩ | ⟨sk, lf, fk, c, hlay, hsk18, heq⟩ | ⟨sk, lf, c, hlay, hsk18, heq⟩ |
    ⟨hlay, heq⟩ | ⟨hlay, heq⟩ | ⟨hlay, heq⟩ | ⟨hlay, heq⟩ | ⟨hlay, heq⟩
  · exact hopaque_done hlay hfmt
  · exact hfixed_names sk lf fk c hlay hsk18 heq
  · exact hrest_names sk lf c hlay hsk18 heq
  · exact hext_names 0#u8 1#u8 .Nxt .Allowed
      (fun p => p ≠ rend ∧ (Dns.octet wire(msg) p < 128 →
        4 ≤ rend - p ∧ rend - p ≤ 16 ∧ Dns.octet wire(msg) (rend - 1) ≠ 0 ∧ Dns.octet wire(msg) (p + 3) / 2 % 2 = 1))
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.Nxt.whole, dns_message.whole] at hfr; subst hfr; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_nxt_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 0#u8 1#u8 .Bitmaps .Refused
      (fun p => p ≠ rend ∧ Dns.typeBitmaps wire(msg) rend p = true)
      hlay (by decide)
      (fun tr fr htr hfr => by rw [tail_bitmaps_empty tr fr htr hfr]; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_bitmaps_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 2#u8 1#u8 .SvcParams .Refused
      (fun p => Dns.svcParams wire(msg) rend p = true)
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr
        rw [Dns.svcParams]; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_svc_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 0#u8 1#u8 .Tsig .Refused
      (fun p => p + 10 ≤ rend ∧
        p + 10 + Dns.be16 wire(msg) (p + 8) + 6 ≤ rend ∧
        p + 10 + Dns.be16 wire(msg) (p + 8) + 6 +
          Dns.be16 wire(msg) (p + 10 + Dns.be16 wire(msg) (p + 8) + 4) = rend)
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_tsig_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 0#u8 0#u8 .Caa .Refused
      (fun p => p + 2 ≤ rend ∧ Dns.octet wire(msg) (p + 1) ≠ 0 ∧
        p + (2 + Dns.octet wire(msg) (p + 1)) ≤ rend ∧
        (Dns.slice wire(msg) (p + 2) (Dns.octet wire(msg) (p + 1))).all (fun b =>
          (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
          (97 ≤ b.toNat && b.toNat ≤ 122)) = true)
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_caa_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq

/-! ## Truncated RDATA / OPT (`msg.length < m.record.data.end`)

When the wire message ends before `m.record.data.end`, `runLoop` from `Stage.Data`
never calls `record_done`: it either fails with `out = some (.Err e), stage = .Done`
or consumes all remaining bytes and stays in `stage = .Data, out = none` (so `end`
reports `Flaw::Cut`), always preserving `opt_seen`, `section`, `have`, and `fixed`. -/

/-- Well-formedness invariant on `TailRule` ensuring `TailRule.byte` never panics. -/
def ValidTail : dns_message.TailRule → Prop
  | .Tsig t => (t.part = .Head → t.have.val ≤ 9) ∧ (t.part = .Mac → t.have.val = 0) ∧
      (t.part = .Trailer → t.have.val ≤ 5)
  | _ => True

/-- Well-formedness invariant on `DataRule` at wire offset `off`. -/
def ValidRule (d : dns_message.DataRule) (off : Nat) : Prop :=
  match d with
  | .Failed _ => False
  | .Opaque => True
  | .Characters _ _ _ => True
  | .Naptr _ _ _ => True
  | .A6 => True
  | .Options head _ _ => head.val ≤ 4
  | .Names sk lf tr sc =>
    (lf ≠ 0#u8 → sc = ⟨.Ok false, mkUsize (off + sk.val), 0#u8, 0#u8, none, 0#usize, sc.compressed⟩) ∧
    ValidTail tr

theorem tailRule_new_valid (tl : dns_message.Tail) (tr : dns_message.TailRule)
    (h : dns_message.TailRule.new tl = ok tr) : ValidTail tr := by
  cases tl <;> simp [dns_message.TailRule.new] at h <;> subst h <;> simp [ValidTail]

theorem dataRule_new_valid (kind cls : U16) (len off : Usize) (rule : dns_message.DataRule)
    (h : dns_message.DataRule.new kind cls len off = ok (.Ok rule)) :
    ValidRule rule off.val := by
  by_cases h41 : kind = 41#u16
  · subst h41; simp [dns_message.DataRule.new] at h; subst h; simp [ValidRule]
  by_cases h13 : kind = 13#u16
  · subst h13
    rw [DnsChars.new_chars 13#u16 cls len off (Or.inr rfl), ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; simp [ValidRule]
  by_cases h16 : kind = 16#u16
  · subst h16
    rw [DnsChars.new_chars 16#u16 cls len off (Or.inl rfl), ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; simp [ValidRule]
  rw [dataRule_new_nonchars kind cls len off h41 h13 h16] at h
  split_ifs at h
  · simp at h
  · simp at h; subst h; simp [ValidRule]
  · simp at h; subst h; simp [ValidRule]
  · obtain ⟨o, -, ho⟩ := DnsNameRun.bind_ok_inv h
    cases o with
    | none => simp at ho; subst ho; simp [ValidRule]
    | some lay =>
      obtain ⟨tr, htr, h1⟩ := DnsNameRun.bind_ok_inv ho
      simp only [lift, bind_ok] at h1
      cases hca : Usize.checked_add off (core.convert.num.FromUsizeU8.from lay.skip) with
      | none =>
        simp [hca, core.option.Option.ok_or, Library.result_branch_err,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h1
      | some v =>
        simp only [hca, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
          dns_message.NameScan.new, ok.injEq, core.result.Result.Ok.injEq] at h1
        subst h1
        have hvv : v.val = off.val + lay.skip.val := by
          have hs := Usize.checked_add_bv_spec off (core.convert.num.FromUsizeU8.from lay.skip)
          rw [hca] at hs
          rw [← core.convert.num.FromUsizeU8.from_val_eq lay.skip]
          exact hs.2.1
        have hvle : off.val + lay.skip.val ≤ Usize.max := by rw [← hvv]; scalar_tac
        have hvmk : v = mkUsize (off.val + lay.skip.val) :=
          UScalar.eq_of_val_eq (by rw [hvv, mkUsize_val _ hvle])
        exact ⟨fun _ => by simp [hvmk], tailRule_new_valid _ _ htr⟩

theorem at_name_names (sk lf : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names sk lf tr sc) = ok (sk == 0#u8 && lf != 0#u8) := by
  simp only [dns_message.DataRule.at_name]
  split
  · have h0 : (0#8#uscalar : U8) = 0#u8 := rfl
    by_cases h : lf != 0#u8 <;> simp [h0, h]
  · rename_i hne
    have h0 : sk ≠ 0#u8 := fun h => hne (by rw [h]; rfl)
    simp [h0]

theorem tailRule_run_length_pos (tr : dns_message.TailRule) :
    ∃ rl : Usize, dns_message.TailRule.run_length tr = ok rl ∧ 1 ≤ rl.val := by
  cases tr with
  | Fixed c =>
    simp only [dns_message.TailRule.run_length]
    by_cases h : c != 0#u8
    · rw [ite_eq_left h]
      refine ⟨UScalar.cast .Usize c, rfl, ?_⟩
      rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at h
      have : c.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
      omega
    · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
  | Rest => exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
  | Bitmaps b =>
    simp only [dns_message.TailRule.run_length]
    split
    · by_cases h : b.left != 0#u8
      · rw [ite_eq_left h]
        refine ⟨UScalar.cast .Usize b.left, rfl, ?_⟩
        rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at h
        have : b.left.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
      · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
    · exact ⟨1#usize, rfl, by decide⟩
  | SvcParams sp =>
    simp only [dns_message.TailRule.run_length]
    split
    · by_cases h : sp.left != 0#u16
      · rw [ite_eq_left h]
        refine ⟨UScalar.cast .Usize sp.left, rfl, ?_⟩
        rw [UScalar.cast_val_eq]; simp only [bne_iff_ne, ne_eq] at h
        have : sp.left.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        have hb : sp.left.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        rw [Nat.mod_eq_of_lt hb]; omega
      · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
    · exact ⟨1#usize, rfl, by decide⟩
  | Tsig t =>
    simp only [dns_message.TailRule.run_length]
    cases t.part with
    | Head | Trailer | Done => exact ⟨1#usize, rfl, by decide⟩
    | Mac | Other =>
      by_cases h : t.left != 0#u16
      · rw [ite_eq_left h]
        refine ⟨UScalar.cast .Usize t.left, rfl, ?_⟩
        rw [UScalar.cast_val_eq]; simp only [bne_iff_ne, ne_eq] at h
        have : t.left.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        have hb : t.left.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        rw [Nat.mod_eq_of_lt hb]; omega
      · rw [ite_eq_right h]; exact ⟨1#usize, rfl, by decide⟩
  | Nxt _ => exact ⟨1#usize, rfl, by decide⟩
  | Caa c =>
    simp only [dns_message.TailRule.run_length]
    split
    · exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
    · exact ⟨1#usize, rfl, by decide⟩

theorem dataRule_run_length_pos (d : dns_message.DataRule) (off : Nat)
    (hv : ValidRule d off) (hnot : dns_message.DataRule.at_name d = ok false) :
    ∃ rl : Usize, dns_message.DataRule.run_length d = ok rl ∧ 1 ≤ rl.val ∧
      (∀ sk lf tr sc, d = .Names sk lf tr sc → sk ≠ 0#u8 → rl.val = sk.val) := by
  cases d with
  | Failed _ => cases hv
  | Opaque =>
    exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac,
      fun _ _ _ _ h => by cases h⟩
  | Characters left _ _ =>
    simp only [dns_message.DataRule.run_length, lift, bind_ok]
    by_cases h : UScalar.cast .Usize left = 0#usize
    · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide, fun _ _ _ _ h => by cases h⟩
    · rw [ite_eq_right h]
      refine ⟨UScalar.cast .Usize left, rfl, ?_, fun _ _ _ _ h => by cases h⟩
      have : (UScalar.cast .Usize left).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
  | Naptr sk lf _ =>
    simp only [dns_message.DataRule.run_length]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs, bind_ok]
      have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h => by
        have hv1 := congrArg UScalar.val h; rw [u8_to_usize_val] at hv1
        simp only [bne_iff_ne, ne_eq] at hs; exact hs (UScalar.eq_of_val_eq hv1)
      rw [ite_eq_right hne]
      refine ⟨UScalar.cast .Usize sk, rfl, ?_, fun _ _ _ _ h => by cases h⟩
      rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at hs
      have : sk.val ≠ 0 := fun hz => hs (UScalar.eq_of_val_eq hz); omega
    · rw [ite_eq_right hs, bind_ok]
      by_cases h : UScalar.cast .Usize lf = 0#usize
      · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide, fun _ _ _ _ h => by cases h⟩
      · rw [ite_eq_right h]
        refine ⟨UScalar.cast .Usize lf, rfl, ?_, fun _ _ _ _ h => by cases h⟩
        have : (UScalar.cast .Usize lf).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
  | A6 => exact ⟨1#usize, by simp [dns_message.DataRule.run_length], by decide, fun _ _ _ _ h => by cases h⟩
  | Options i _ lf =>
    simp only [dns_message.DataRule.run_length]
    split
    · rw [bind_ok]
      by_cases h : UScalar.cast .Usize lf = 0#usize
      · rw [ite_eq_left h]; exact ⟨1#usize, rfl, by decide, fun _ _ _ _ h => by cases h⟩
      · rw [ite_eq_right h]
        refine ⟨UScalar.cast .Usize lf, rfl, ?_, fun _ _ _ _ h => by cases h⟩
        have : (UScalar.cast .Usize lf).val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz); omega
    · rw [bind_ok]; exact ⟨1#usize, by simp, by decide, fun _ _ _ _ h => by cases h⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.run_length]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : UScalar.cast .Usize sk ≠ 0#usize := fun h => by
        have hv1 := congrArg UScalar.val h; rw [u8_to_usize_val] at hv1
        simp only [bne_iff_ne, ne_eq] at hs; exact hs (UScalar.eq_of_val_eq hv1)
      rw [ite_eq_right hne]
      refine ⟨UScalar.cast .Usize sk, rfl, ?_, ?_⟩
      · rw [u8_to_usize_val]; simp only [bne_iff_ne, ne_eq] at hs
        have : sk.val ≠ 0 := fun hz => hs (UScalar.eq_of_val_eq hz); omega
      · intro sk' _ _ _ heq _; cases heq; exact u8_to_usize_val sk
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [at_name_names] at hnot
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hnot
        exact hnot
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨rl, hrl, hpos⟩ := tailRule_run_length_pos tr
      exact ⟨rl, hrl, hpos, fun _ _ _ _ heq hne => by cases heq; exact absurd hsk0 hne⟩

theorem tailRule_skip_valid (tr : dns_message.TailRule) (k : Usize) (hv : ValidTail tr) :
    ∃ tr', dns_message.TailRule.skip tr k = ok tr' ∧ ValidTail tr' := by
  cases tr with
  | Fixed _ | Rest | Bitmaps _ | SvcParams _ | Nxt _ | Caa _ =>
    simp [dns_message.TailRule.skip, lift, ValidTail]
  | Tsig t =>
    exact ⟨.Tsig { t with left := core.num.U16.saturating_sub t.left (UScalar.cast .U16 k) },
      by simp [dns_message.TailRule.skip, lift], hv⟩

theorem dataRule_skip_valid (d : dns_message.DataRule) (off : Nat) (k : Usize)
    (hv : ValidRule d off) (hnot : dns_message.DataRule.at_name d = ok false)
    (hk : ∀ sk lf tr sc, d = .Names sk lf tr sc → sk ≠ 0#u8 → k.val < sk.val) :
    ∃ d', dns_message.DataRule.skip d k = ok d' ∧ ValidRule d' (off + k.val) ∧
      dns_message.DataRule.at_name d' = ok false := by
  cases d with
  | Failed _ => cases hv
  | Opaque => exact ⟨.Opaque, rfl, trivial, rfl⟩
  | Characters l c p =>
    simp [dns_message.DataRule.skip, lift, ValidRule, dns_message.DataRule.at_name]
  | Naptr sk lf st =>
    by_cases hs : sk != 0#u8 <;>
      simp [dns_message.DataRule.skip, hs, lift, ValidRule, dns_message.DataRule.at_name]
  | A6 => exact ⟨.A6, rfl, trivial, rfl⟩
  | Options head len left =>
    exact ⟨.Options head len (core.num.U16.saturating_sub left (UScalar.cast .U16 k)),
      by simp [dns_message.DataRule.skip, lift], hv, rfl⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.skip]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : sk ≠ 0#u8 := by simp only [bne_iff_ne, ne_eq] at hs; exact hs
      have hklt := hk sk lf tr sc rfl hne
      have hsk256 : sk.val < 256 := by scalar_tac
      have hkv : (UScalar.cast .U8 k).val = k.val := u8_cast_val k (by omega)
      have hsub : (core.num.U8.saturating_sub sk (UScalar.cast .U8 k)).val = sk.val - k.val := by
        rw [DnsName.u8_sat_sub_val, hkv]
      have hsub_ne : core.num.U8.saturating_sub sk (UScalar.cast .U8 k) ≠ 0#u8 := fun h => by
        have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
      refine ⟨_, rfl, ⟨fun hlf => ?_, hv.2⟩, ?_⟩
      · have hsum : off + k.val + (core.num.U8.saturating_sub sk (UScalar.cast .U8 k)).val = off + sk.val := by
          rw [hsub]; omega
        rw [hsum]; exact hv.1 hlf
      · rw [at_name_names]; simp [hsub_ne]
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [at_name_names] at hnot
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hnot
        exact hnot
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨tr', htr', hv'⟩ := tailRule_skip_valid tr k hv.2
      rw [htr', bind_ok]
      exact ⟨_, rfl, ⟨fun h => absurd hlf0 h, hv'⟩, by rw [at_name_names]; simp [hsk0, hlf0]⟩

theorem tailRule_byte_valid (tr : dns_message.TailRule) (b : U8) (hv : ValidTail tr) :
    ∃ r tr', dns_message.TailRule.byte tr b = ok (r, tr') ∧ ValidTail tr' := by
  cases tr with
  | Fixed left =>
    simp only [dns_message.TailRule.byte]
    by_cases h0 : left = 0#u8
    · rw [ite_eq_left h0]; exact ⟨_, _, rfl, trivial⟩
    · rw [ite_eq_right h0]
      have hpos : 1 ≤ left.val := by
        have : left.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq hz); omega
      obtain ⟨l1, hl1, _⟩ := Library.ok_of_spec (U8.sub_spec (x := left) (y := 1#u8) (by simpa using hpos))
      rw [hl1, bind_ok]; exact ⟨_, _, rfl, trivial⟩
  | Rest => exact ⟨_, _, rfl, trivial⟩
  | Bitmaps bm =>
    simp only [dns_message.TailRule.byte, dns_message.Bitmaps.byte]
    split
    · cases bm.previous with
      | none => simp [ValidTail]
      | some before => by_cases h : b ≤ before <;> simp [h, ValidTail]
    · by_cases h0 : b = 0#u8
      · simp [h0, ValidTail]
      · by_cases h32 : b > 32#u8 <;> simp [h0, h32, ValidTail]
    · simp only [lift, bind_ok]
      by_cases hi : core.num.U8.saturating_sub bm.left 1#u8 = 0#u8
      · by_cases hb : b = 0#u8 <;> simp [hi, hb, ValidTail]
      · simp [hi, ValidTail]
  | SvcParams sp =>
    simp only [dns_message.TailRule.byte, dns_message.SvcParams.byte]
    split
    · simp [lift, ValidTail]
    · obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
        (U16.ShiftLeft_IScalar_spec (x := sp.key) (y := 8#i32) (by decide) (by decide))
      simp [hs1, lift, ValidTail]
    · obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
        (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
      simp [hs1, lift, ValidTail]
    · simp only [lift, bind_ok]
      cases sp.previous with
      | none => by_cases h0 : (sp.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [h0, ValidTail]
      | some before =>
        by_cases hle : sp.key ≤ before
        · simp [hle, ValidTail]
        · by_cases h0 : (sp.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [hle, h0, ValidTail]
    · simp only [lift, bind_ok]
      by_cases h0 : core.num.U16.saturating_sub sp.left 1#u16 = 0#u16 <;> simp [h0, ValidTail]
  | Tsig t =>
    simp only [dns_message.TailRule.byte, dns_message.Tsig.byte]
    cases hp : t.part with
    | Head =>
      have h9 := hv.1 hp
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U8.add_spec (x := t.have) (y := 1#u8) (by rw [U8.max_eq]; simp; omega))
      rw [hi, bind_ok]
      by_cases h9e : i = 9#u8
      · rw [ite_eq_left h9e]
        obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
          (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
        simp [lift, hs1, ValidTail, h9e]
      · rw [ite_eq_right h9e]
        by_cases h10 : i = 10#u8
        · rw [ite_eq_left h10]; simp only [lift, bind_ok]
          by_cases hz : (t.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [hz, ValidTail]
        · rw [ite_eq_right h10]
          have hi9 : i.val ≤ 9 := by
            have hne10 : i.val ≠ 10 := fun h => h10 (UScalar.eq_of_val_eq h)
            simp at hiv; omega
          simp [ValidTail, hp, hi9]
    | Mac =>
      have h0 := hv.2.1 hp
      simp only [lift, bind_ok]
      by_cases hz : core.num.U16.saturating_sub t.left 1#u16 = 0#u16 <;> simp [hz, ValidTail, hp, h0]
    | Trailer =>
      have h5 := hv.2.2 hp
      simp only [hp]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U8.add_spec (x := t.have) (y := 1#u8) (by rw [U8.max_eq]; simp; omega))
      rw [hi, bind_ok]
      by_cases h5e : i = 5#u8
      · rw [ite_eq_left h5e]
        obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
          (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
        simp [lift, hs1, ValidTail, h5e]
      · rw [ite_eq_right h5e]
        by_cases h6 : i = 6#u8
        · rw [ite_eq_left h6]; simp only [lift, bind_ok]
          by_cases hz : (t.left ||| core.convert.num.FromU16U8.from b) = 0#u16 <;> simp [hz, ValidTail]
        · rw [ite_eq_right h6]
          have hi5 : i.val ≤ 5 := by
            have hne6 : i.val ≠ 6 := fun h => h6 (UScalar.eq_of_val_eq h)
            simp at hiv; omega
          simp [ValidTail, hp, hi5]
    | Other =>
      simp only [lift, bind_ok]
      by_cases hz : core.num.U16.saturating_sub t.left 1#u16 = 0#u16 <;> simp [hz, ValidTail, hp]
    | Done => simp [ValidTail, hp]
  | Nxt nxt =>
    simp only [dns_message.TailRule.byte, dns_message.Nxt.byte]
    by_cases h0 : nxt.count = 0#u16 <;> by_cases h3 : nxt.count = 3#u16 <;>
      simp [h0, h3, lift, ValidTail]
  | Caa c =>
    simp only [dns_message.TailRule.byte, dns_message.Caa.byte]
    split
    · simp [ValidTail]
    · by_cases h0 : b = 0#u8 <;> simp [h0, ValidTail]
    · obtain ⟨al, hal⟩ : ∃ al, dns_message.ascii_alphanumeric b = ok al := by
        unfold dns_message.ascii_alphanumeric
        repeat (split_ifs <;> try exact ⟨_, rfl⟩)
      rw [hal, bind_ok]
      cases al with
      | false => simp [ValidTail]
      | true =>
        simp only [lift, bind_ok]
        by_cases h0 : core.num.U8.saturating_sub c.left 1#u8 = 0#u8 <;> simp [h0, ValidTail]
    · simp [ValidTail]

theorem dataRule_plain_byte_valid (d : dns_message.DataRule) (b : U8) (off : Usize)
    (hv : ValidRule d off.val) (hnot : dns_message.DataRule.at_name d = ok false)
    (hmax : off.val + 20 ≤ Usize.max) :
    ∃ r d', dns_message.DataRule.plain_byte d b off = ok (r, d') ∧
      (r = .Ok () → ValidRule d' (off.val + 1)) := by
  cases d with
  | Failed _ => cases hv
  | Opaque => exact ⟨_, _, rfl, fun _ => trivial⟩
  | Characters left count pair =>
    simp only [dns_message.DataRule.plain_byte]
    by_cases hl : left != 0#u8
    · rw [ite_eq_left hl]; simp only [lift, bind_ok]; exact ⟨_, _, rfl, fun _ => trivial⟩
    · rw [ite_eq_right hl]; simp only [lift, bind_ok]
      cases hca : Usize.checked_add count 1#usize with
      | none =>
        simp [core.option.Option.ok_or, Library.result_branch_err,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some v =>
        simp only [core.option.Option.ok_or, Library.result_branch_ok, bind_ok]
        cases pair with
        | false => exact ⟨_, _, rfl, fun _ => trivial⟩
        | true => by_cases hv2 : v > 2#usize <;> simp [hv2, ValidRule]
  | Naptr sk lf st =>
    simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte]
    obtain ⟨sk1, lf1, st1, hstep⟩ : ∃ sk1 lf1 st1,
        (if sk != 0#u8 then do
          let skip2 ← lift (core.num.U8.saturating_sub sk 1#u8); ok (skip2, lf, st)
         else do
          let (i, i1) ← if lf != 0#u8 then do
            let left2 ← lift (core.num.U8.saturating_sub lf 1#u8); ok (left2, st)
            else do let strings2 ← lift (core.num.U8.saturating_add st 1#u8); ok (b, strings2)
          ok (sk, i, i1)) = ok (sk1, lf1, st1) := by
      by_cases hs : sk != 0#u8
      · exact ⟨core.num.U8.saturating_sub sk 1#u8, lf, st, by simp [hs, lift]⟩
      · by_cases hl : lf != 0#u8
        · exact ⟨sk, core.num.U8.saturating_sub lf 1#u8, st, by simp [hs, hl, lift]⟩
        · exact ⟨sk, b, core.num.U8.saturating_add st 1#u8, by simp [hs, hl, lift]⟩
    rw [hstep, bind_ok]
    by_cases h1 : sk1 = 0#u8
    · by_cases h2 : lf1 = 0#u8
      · by_cases h3 : st1 = 3#u8
        · obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some off (by omega)
          have homk : o1 = mkUsize (off.val + 1 + (0#u8 : U8).val) :=
            UScalar.eq_of_val_eq (by rw [ho1v, mkUsize_val _ (by simp; omega)]; simp)
          refine ⟨.Ok (), .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, .Allowed⟩, ?_,
            fun _ => ⟨fun _ => by simp [homk], trivial⟩⟩
          simp [h1, h2, h3, lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, dns_message.NameScan.new]
        · exact ⟨.Ok (), .Naptr sk1 lf1 st1, by simp [h1, h2, h3], fun _ => trivial⟩
      · exact ⟨.Ok (), .Naptr sk1 lf1 st1, by simp [h1, h2], fun _ => trivial⟩
    · exact ⟨.Ok (), .Naptr sk1 lf1 st1, by simp [h1], fun _ => trivial⟩
  | A6 =>
    simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte]
    by_cases h128 : b > 128#u8
    · rw [ite_eq_left h128]; exact ⟨_, _, rfl, fun h => by cases h⟩
    · rw [ite_eq_right h128]
      have hble : b.val ≤ 128 := by simp only [GT.gt, UScalar.lt_equiv] at h128; simp at h128; omega
      obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (U8.div_spec (x := b) (y := 8#u8) (by decide))
      have hqle : q.val ≤ 16 := by simp at hqv; omega
      obtain ⟨suf, hsuf, hsufv⟩ := Library.ok_of_spec (U8.sub_spec (x := 16#u8) (y := q) (by simp; omega))
      have hsufle : suf.val ≤ 16 := by simp at hsufv; omega
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := 1#usize) (y := UScalar.cast .Usize suf) (by rw [u8_to_usize_val]; simp; omega))
      have hi2v' : i2.val = 1 + suf.val := by rw [u8_to_usize_val] at hi2v; simpa using hi2v
      obtain ⟨nm, hnm, hnmv⟩ := DnsName.usize_add_some off i2 (by omega)
      rw [hq, bind_ok, hsuf, bind_ok]
      simp only [lift, bind_ok, hi2, hnm]
      have hmk : nm = mkUsize (off.val + 1 + suf.val) :=
        UScalar.eq_of_val_eq (by rw [hnmv, hi2v', mkUsize_val _ (by omega)]; omega)
      by_cases hb0 : b = 0#u8 <;>
        (simp only [hb0, ↓reduceIte, bind_ok, dns_message.NameScan.new];
         exact ⟨_, _, rfl, fun _ => ⟨fun _ => by simp [hmk], trivial⟩⟩)
  | Options head len left =>
    simp only [dns_message.DataRule.plain_byte]
    by_cases h4 : head = 4#u8
    · rw [ite_eq_left h4]; simp only [lift, bind_ok]
      by_cases hz : core.num.U16.saturating_sub left 1#u16 = 0#u16
      · rw [ite_eq_left hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule]⟩
      · rw [ite_eq_right hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule, h4]⟩
    · rw [ite_eq_right h4]
      have hlt4 : head.val < 4 := by
        have hne4 : head.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
        have : head.val ≤ 4 := hv; omega
      obtain ⟨len1, hlen1⟩ : ∃ len1,
          (if head = 2#u8 then do
            let i ← lift (core.convert.num.FromU16U8.from b); i <<< 8#i32
           else if head = 3#u8 then do
            let i ← lift (core.convert.num.FromU16U8.from b); ok (len ||| i)
           else ok len) = ok len1 := by
        by_cases h2 : head = 2#u8
        · obtain ⟨s1, hs1, _⟩ := Library.ok_of_spec
            (U16.ShiftLeft_IScalar_spec (x := core.convert.num.FromU16U8.from b) (y := 8#i32) (by decide) (by decide))
          exact ⟨s1, by simp [h2, lift, hs1]⟩
        · by_cases h3 : head = 3#u8
          · exact ⟨len ||| core.convert.num.FromU16U8.from b, by simp [h2, h3, lift]⟩
          · exact ⟨len, by simp [h2, h3, lift]⟩
      obtain ⟨hd1, hhd1, hhd1v⟩ := Library.ok_of_spec
        (U8.add_spec (x := head) (y := 1#u8) (by rw [U8.max_eq]; simp; omega))
      rw [hlen1, bind_ok, hhd1, bind_ok]
      by_cases he4 : hd1 = 4#u8
      · rw [ite_eq_left he4]
        by_cases hz : len1 = 0#u16
        · rw [ite_eq_left hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule]⟩
        · rw [ite_eq_right hz]; exact ⟨_, _, rfl, fun _ => by simp [ValidRule, he4]⟩
      · rw [ite_eq_right he4]
        exact ⟨_, _, rfl, fun _ => by simp only [ValidRule]; simp at hhd1v; omega⟩
  | Names sk lf tr sc =>
    simp only [dns_message.DataRule.plain_byte]
    by_cases hs : sk != 0#u8
    · rw [ite_eq_left hs]; simp only [lift, bind_ok]
      have hne : sk ≠ 0#u8 := by simp only [bne_iff_ne, ne_eq] at hs; exact hs
      have hpos : 1 ≤ sk.val := by
        have : sk.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz); omega
      refine ⟨_, _, rfl, fun _ => ⟨fun hlf => ?_, hv.2⟩⟩
      have hsub : (core.num.U8.saturating_sub sk 1#u8).val = sk.val - 1 := by
        rw [DnsName.u8_sat_sub_val]; rfl
      have hsum : off.val + 1 + (core.num.U8.saturating_sub sk 1#u8).val = off.val + sk.val := by
        rw [hsub]; omega
      rw [hsum]; exact hv.1 hlf
    · have hsk0 : sk = 0#u8 := by simp only [bne_iff_ne, ne_eq, not_not] at hs; exact hs
      have hlf0 : lf = 0#u8 := by
        rw [at_name_names] at hnot
        simp only [hsk0, beq_self_eq_true, Bool.true_and, ok.injEq, bne_eq_false_iff_eq] at hnot
        exact hnot
      rw [ite_eq_right hs, ite_eq_right (by simp [hlf0])]
      obtain ⟨r, tr', htb, hv'⟩ := tailRule_byte_valid tr b hv.2
      rw [htb, bind_ok]
      cases r with
      | Ok u =>
        exact ⟨.Ok (), .Names sk lf tr' sc, by simp [Library.result_branch_ok],
          fun _ => ⟨fun h => absurd hlf0 h, hv'⟩⟩
      | Err e =>
        exact ⟨.Err e, .Names sk lf tr' sc,
          by simp [Library.result_branch_err,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from],
          fun h => by cases h⟩

theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split_ifs with h
  · have : b.val < a.val := by simpa [UScalar.lt_equiv] using h
    omega
  · have : ¬ (b.val < a.val) := by simpa [UScalar.lt_equiv] using h
    omega

theorem usize_sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem data_stage_truncated (msg : List U8) (bytes : Slice U8) (m : RM) (taken : Usize)
    (tbl : Dns.Table) (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val)
    (h12 : 12 ≤ m.offset.val)
    (hs : m.stage = .Data) (ho : m.out = none) (hv : ValidRule m.data m.offset.val)
    (hle : m.offset.val ≤ msg.length) (hcut : msg.length < m.record.data.end.val)
    (hmax : m.record.data.end.val + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = msg.drop m.offset.val)
    (htle : taken.val ≤ bytes.val.length) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧
      m'.have = m.have ∧ m'.fixed = m.fixed ∧ 12 ≤ m'.offset.val ∧
      ((∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done) ∨
       (m'.out = none ∧ m'.stage = .Data ∧ t.val = bytes.val.length)) := by
  suffices hgen : ∀ (n : Nat) (m : RM) (taken : Usize) (tbl : Dns.Table),
      msg.length - m.offset.val = n →
      TableRep m.lengths tbl → Prior tbl m.offset.val → 12 ≤ m.offset.val →
      m.stage = .Data → m.out = none → ValidRule m.data m.offset.val →
      m.offset.val ≤ msg.length → msg.length < m.record.data.end.val →
      m.record.data.end.val + 32 ≤ Usize.max →
      bytes.val.drop taken.val = msg.drop m.offset.val → taken.val ≤ bytes.val.length →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧
        m'.have = m.have ∧ m'.fixed = m.fixed ∧ 12 ≤ m'.offset.val ∧
        ((∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done) ∨
         (m'.out = none ∧ m'.stage = .Data ∧ t.val = bytes.val.length)) by
    exact hgen (msg.length - m.offset.val) m taken tbl rfl hrep hprior h12 hs ho hv hle hcut hmax hdrop htle
  have hbl_max : bytes.val.length ≤ Usize.max := by scalar_tac
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m taken tbl hn hrep hprior h12 hs ho hv hle hcut hmax hdrop htle
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, hs, ho]
  have hlen_rem : bytes.val.length - taken.val = n := by
    have := congrArg List.length hdrop; simp at this; omega
  have hget_rem : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      bytes { start := taken } = ok (some (Slice.drop bytes taken)) :=
    DnsData.get_from bytes taken htle
  have hrem_val : (Slice.drop bytes taken).val = msg.drop m.offset.val := by
    simpa [Slice.drop] using hdrop
  have hrem_len : (Slice.drop bytes taken).length = n := by
    simp [Slice.length, hrem_val]; omega
  have hend_val : (core.num.Usize.saturating_sub m.record.data.end m.offset).val =
      m.record.data.end.val - m.offset.val := usize_sat_sub_val _ _
  have hat_ex : ∃ b, dns_message.DataRule.at_name m.data = ok b := by
    cases m.data with
    | Names sk lf tr sc => exact ⟨_, at_name_names sk lf tr sc⟩
    | _ => exact ⟨false, rfl⟩
  -- Empty remainder (`n = 0`): `run_stage` returns `(0, m)` and `run_loop` stops!
  by_cases hn0 : n = 0
  · have hrem_nil : (Slice.drop bytes taken).val = [] := by
      rw [← List.length_eq_zero_iff]; exact hrem_len.trans hn0
    have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        (Slice.drop bytes taken) 0#usize = ok none := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hrem_nil]
    obtain ⟨part0, htake0, hpart0_val⟩ := DnsData.get_to (Slice.drop bytes taken) 0#usize (by simp)
    have hpart0_nil : part0.val = [] := by rw [hpart0_val]; simp
    have hrm0 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (0#usize, m) := by
      unfold dns_message.ReadMessage.run_data
      obtain ⟨b, hb⟩ := hat_ex
      simp only [lift, bind_ok, hb]
      cases b with
      | true =>
        cases hd : m.data with
        | Failed _ | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Options _ _ _ =>
          simp [hd, dns_message.DataRule.at_name] at hb
        | Names sk lf tr sc =>
          rw [hd, at_name_names, ok.injEq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
          obtain ⟨rfl, hlf0⟩ := hb
          have hsc : sc.result = .Ok false := by rw [hd] at hv; rw [hv.1 hlf0]
          have hmin0 : core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken))
              (core.num.Usize.saturating_sub m.record.data.end m.offset) = 0#usize := by
            apply UScalar.eq_of_val_eq
            simp [core.cmp.impls.OrdUsize.min, Slice.len_val, hrem_len, hlen_rem, hn0]
          have hnr0 : dns_message.NameScan.run sc part0 m.offset m.lengths m.labels =
              ok (0#usize, sc, m.lengths, m.labels) := by
            rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]
            have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
                part0 0#usize = ok none := by
              simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hpart0_nil]
            cases sc; simp_all
          have hdn0 : (dns_message.DataRule.Names 0#u8 lf tr sc).run_name part0 m.offset m.lengths m.labels =
              ok (0#usize, .Names 0#u8 lf tr sc, m.lengths, m.labels) := by
            unfold dns_message.DataRule.run_name
            simp [hnr0, hsc]
          have hsat0 : core.num.Usize.saturating_add m.offset 0#usize = m.offset := by
            apply UScalar.eq_of_val_eq
            rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
          have hneE : m.offset ≠ m.record.data.end := fun h => by
            have := congrArg UScalar.val h; omega
          simp [hd, lift, hmin0, htake0, hdn0, hsat0, hneE, dns_message.ReadMessage.settle]
          cases m; simp at hd; subst hd; rfl
      | false =>
        obtain ⟨rl, hrl, -, -⟩ := dataRule_run_length_pos m.data m.offset.val hv hb
        have hmin0 : core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min
            (Slice.len (Slice.drop bytes taken)) rl)
            (core.num.Usize.saturating_sub m.record.data.end m.offset) = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [ord_usize_min_val, ord_usize_min_val, Slice.len_val, hrem_len, hn0]
          simp
        have hcs0 : Usize.checked_sub 0#usize 1#usize = none := by
          have hsub := Usize.checked_sub_bv_spec 0#usize 1#usize
          split at hsub
          · simp at hsub
          · assumption
        simp [lift, hrl, hmin0, htake0, hcs0]
    refine ⟨taken, m, ?_, rfl, rfl, rfl, rfl, h12, Or.inr ⟨ho, hs, by omega⟩⟩
    conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    have hsat : core.num.Usize.saturating_add taken 0#usize = taken := by
      apply UScalar.eq_of_val_eq
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp
      omega
    simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrm0, hget0, lift, hsat]
    rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
    simp
  -- Non-empty remainder (`n > 0`):
  have hn_pos : 0 < n := by omega
  obtain ⟨b, hb⟩ := hat_ex
  cases b with
  | true =>
    cases hd : m.data with
    | Failed _ | Opaque | Characters _ _ _ | Naptr _ _ _ | A6 | Options _ _ _ =>
      simp [hd, dns_message.DataRule.at_name] at hb
    | Names sk lf tr sc =>
      rw [hd, at_name_names, ok.injEq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
      obtain ⟨rfl, hlf0⟩ := hb
      rw [hd] at hv
      have hsc_eq : sc = ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩ := by
        have h1 := hv.1 hlf0
        have hmk : mkUsize (m.offset.val + (0#u8 : U8).val) = m.offset :=
          UScalar.eq_of_val_eq (by rw [mkUsize_val _ (by simp; omega)]; simp)
        rw [hmk] at h1; exact h1
      have hmin : (core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken))
          (core.num.Usize.saturating_sub m.record.data.end m.offset)).val = n := by
        rw [ord_usize_min_val, Slice.len_val, hrem_len, hend_val]; omega
      obtain ⟨part, hget_part, hpart_take⟩ := DnsData.get_to (Slice.drop bytes taken)
        (core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken))
          (core.num.Usize.saturating_sub m.record.data.end m.offset)) (by rw [hmin, Slice.drop]; simp; omega)
      have hpart_val : part.val = (msg.drop m.offset.val).take (msg.length - m.offset.val) := by
        rw [hpart_take, hrem_val, hmin, hn]
      obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg m.offset msg.length sc.compressed
        tbl m.lengths m.labels hrep hprior (le_refl _) (by omega)
      have hmax_part : m.offset.val + part.val.length ≤ Usize.max := by
        rw [hpart_val]; simp; omega
      obtain ⟨t, hnr, hst_off, htle_part, hopen_all⟩ := DnsNameRun.run_fold _ part m.offset
        m.lengths m.labels hmax_part st (by rw [hpart_val]; exact hfold)
      have hnr' : dns_message.NameScan.run sc part m.offset m.lengths m.labels =
          ok (t, st.1, st.2.1, st.2.2.1) := by
        rw [hsc_eq]; exact hnr
      have ht_le_n : t.val ≤ n := by rw [hpart_val] at htle_part; simp at htle_part; omega
      have ho_val : (core.num.Usize.saturating_add m.offset t).val = m.offset.val + t.val := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
      have hneE : core.num.Usize.saturating_add m.offset t ≠ m.record.data.end := fun h => by
        have := congrArg UScalar.val h; rw [ho_val] at this; omega
      have ht_pos : 0 < t.val := by
        have hlt_off : m.offset.val < st.2.2.2.val :=
          (nameScan_fold_props part.val _ st hmax_part (by rw [hpart_val]; exact hfold)).2.2 rfl
            (by intro hnil; have := congrArg List.length hnil; rw [hpart_val] at this; simp at this; omega)
        omega
      have ht_val_nz : t.val ≠ 0 := by omega
      have ht_ne0 : t != 0#usize := by
        simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at ht_pos; simp at ht_pos
      have ht1_val : (core.num.Usize.saturating_add taken t).val = taken.val + t.val := by
        rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
      have hcomp_st : st.1.compressed = sc.compressed :=
        (nameScan_fold_props part.val _ st hmax_part (by rw [hpart_val]; exact hfold)).1
      have hat_m : dns_message.DataRule.at_name m.data = ok true := by
        rw [hd, at_name_names]; simp [hlf0]
      rcases hres : st.1.result with (_ | _) | err
      · -- Still open (`Ok false`): consumed ALL `n` bytes (`t.val = n`), next iteration stops at empty!
        have ht_eq_n : t.val = n := by
          have := hopen_all hres; rw [hpart_val] at this; simp at this; omega
        let m1 : RM := { m with
          lengths := st.2.1,
          offset := core.num.Usize.saturating_add m.offset t,
          labels := st.2.2.1,
          data := .Names 0#u8 lf tr st.1 }
        have hdn1 : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
            ok (t, .Names 0#u8 lf tr st.1, st.2.1, st.2.2.1) := by
          rw [hd]; unfold dns_message.DataRule.run_name; simp [hnr', hres]
        have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (t, m1) := by
          simp [dns_message.ReadMessage.run_data, lift, hat_m, hget_part, hdn1, hneE,
            dns_message.ReadMessage.settle, m1]
        let tk1 := core.num.Usize.saturating_add taken t
        have htk1_end : tk1.val = bytes.val.length := by rw [ht1_val, ht_eq_n]; omega
        have hget_rem1 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            bytes { start := tk1 } = ok (some (Slice.drop bytes tk1)) :=
          DnsData.get_from bytes tk1 (by omega)
        have hrem1_nil : (Slice.drop bytes tk1).val = [] := by
          simp [Slice.drop, htk1_end]
        have hget0_1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
            (Slice.drop bytes tk1) 0#usize = ok none := by
          simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hrem1_nil]
        obtain ⟨part0_1, htake0_1, hpart0_1_val⟩ := DnsData.get_to (Slice.drop bytes tk1) 0#usize (by simp)
        have hpart0_1_nil : part0_1.val = [] := by rw [hpart0_1_val]; simp
        have hmin0_1 : core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes tk1))
            (core.num.Usize.saturating_sub m1.record.data.end m1.offset) = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [ord_usize_min_val, Slice.len_val, Slice.length, hrem1_nil]
          simp
        have hnr0_1 : dns_message.NameScan.run st.1 part0_1 m1.offset m1.lengths m1.labels =
            ok (0#usize, st.1, m1.lengths, m1.labels) := by
          rw [dns_message.NameScan.run, dns_message.NameScan.run_loop]
          have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
              part0_1 0#usize = ok none := by
            simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hpart0_1_nil]
          cases hst1 : st.1
          simp only [hst1] at hres
          simp [hres, hg0]
        have hsat0_1 : core.num.Usize.saturating_add m1.offset 0#usize = m1.offset := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp [m1, ho_val]; omega
        have hneE1 : m1.offset ≠ m1.record.data.end := hneE
        have hdn0_1 : dns_message.DataRule.run_name m1.data part0_1 m1.offset m1.lengths m1.labels =
            ok (0#usize, .Names 0#u8 lf tr st.1, m1.lengths, m1.labels) := by
          change dns_message.DataRule.run_name (.Names 0#u8 lf tr st.1) part0_1 m1.offset m1.lengths m1.labels = _
          unfold dns_message.DataRule.run_name; simp [hnr0_1, hres]
        have hrd0_1 : dns_message.ReadMessage.run_data m1 (Slice.drop bytes tk1) = ok (0#usize, m1) := by
          have hat1 : dns_message.DataRule.at_name m1.data = ok true := by
            simp only [m1]; rw [at_name_names]; simp [hlf0]
          simp [dns_message.ReadMessage.run_data, lift, hat1, hmin0_1, htake0_1, hdn0_1, hsat0_1, hneE1,
            dns_message.ReadMessage.settle]
          rfl
        have hsat_tk1 : core.num.Usize.saturating_add tk1 0#usize = tk1 := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp [htk1_end, hbl_max]
        have hfull1 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m1 = ok false := by
          simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full, m1, hs, ho]
        refine ⟨tk1, m1, ?_, rfl, rfl, rfl, rfl, by simp [m1, ho_val]; omega, Or.inr ⟨ho, hs, htk1_end⟩⟩
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, ht_ne0, ht_val_nz, lift]
        change dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop m1 bytes tk1 true = ok (tk1, m1)
        conv_lhs => rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull1, hget_rem1, dns_message.ReadMessage.run_stage, show m1.stage = .Data from hs,
          hrd0_1, hget0_1, lift, hsat_tk1]
        rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp
      · -- Name completed (`Ok true`): decodeName succeeded, update `tbl` and recurse on `n - t < n`!
        revert hout
        cases hdn : Dns.decodeName wire(msg) (DnsName.tblRead sc.compressed tbl) msg.length m.offset.val with
        | error _ => intro h; exact absurd hres h
        | ok rdn =>
          obtain ⟨_, e, tbl'⟩ := rdn
          rintro ⟨-, he_eq, hrep'⟩
          let o1 := core.num.Usize.saturating_add m.offset t
          have ho1e : o1.val = e := by rw [ho_val, ← hst_off, he_eq]
          let lf1 := core.num.U8.saturating_sub lf 1#u8
          let m1 : RM := { m with
            lengths := st.2.1,
            offset := o1,
            labels := st.2.2.1,
            data := .Names 0#u8 lf1 tr ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩ }
          have hdn1 : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
              ok (t, .Names 0#u8 lf1 tr ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩,
                  st.2.1, st.2.2.1) := by
            rw [hd]; unfold dns_message.DataRule.run_name
            simp [hnr', hres, dns_message.DataRule.name_taken, hcomp_st, dns_message.NameScan.new, o1, lf1, lift]
          have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (t, m1) := by
            simp [dns_message.ReadMessage.run_data, lift, hat_m, hget_part, hdn1, hneE,
              dns_message.ReadMessage.settle, m1, o1, lf1]
          let tk1 := core.num.Usize.saturating_add taken t
          have hstep : runLoop m bytes taken true = runLoop m1 bytes tk1 true := by
            conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
            simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, ht_ne0, ht_val_nz, lift, runLoop, tk1]
          have hprior' : Prior (tbl' ++ DnsName.extra sc.compressed tbl) o1.val := by
            rw [ho1e]
            intro p hp
            simp only [List.mem_append] at hp
            rcases hp with hp | hp
            · exact (decodeName_bounds wire(msg) (DnsName.tblRead sc.compressed tbl) msg.length
                m.offset.val h12 (fun q hq => by
                  cases hc : sc.compressed <;> simp [DnsName.tblRead, hc] at hq
                  exact hprior q hq) _ _ _ hdn).2.2 p hp
            · cases hc : sc.compressed <;> simp [DnsName.extra, hc] at hp
              have := hprior p hp
              have := (decodeName_bounds wire(msg) (DnsName.tblRead sc.compressed tbl) msg.length
                m.offset.val h12 (fun q hq => by
                  cases hc2 : sc.compressed <;> simp [DnsName.tblRead, hc2] at hq
                  exact hprior q hq) _ _ _ hdn).1
              omega
          have hv1 : ValidRule m1.data m1.offset.val := by
            refine ⟨fun _ => ?_, hv.2⟩
            have hmk : mkUsize o1.val = o1 := UScalar.eq_of_val_eq (mkUsize_val _ (by omega))
            simp [m1, hmk]
          have hdrop1 : bytes.val.drop tk1.val = msg.drop m1.offset.val := by
            rw [ht1_val, ← List.drop_drop, hdrop, List.drop_drop, ho_val]
          obtain ⟨tf, mf, hloop, hopt, hsec, hhv, hfx, hoff12, hout1⟩ :=
            ih (msg.length - m1.offset.val) (by simp only [m1, ho_val]; omega) m1 tk1
              (tbl' ++ DnsName.extra sc.compressed tbl) rfl hrep' hprior' (by simp only [m1, ho_val]; omega)
              hs ho hv1 (by simp only [m1, ho_val]; omega) hcut hmax hdrop1 (by rw [ht1_val]; omega)
          exact ⟨tf, mf, by rw [hstep, hloop], hopt, hsec, hhv, hfx, hoff12, hout1⟩
      · -- Name failed (`Err err`): settles to `Stage.Done, out = some (.Err err)`!
        let m1 : RM := { m with
          lengths := st.2.1,
          offset := core.num.Usize.saturating_add m.offset t,
          stage := .Done,
          labels := st.2.2.1,
          data := .Failed err,
          out := some (.Err err) }
        have hdn1 : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
            ok (t, .Failed err, st.2.1, st.2.2.1) := by
          rw [hd]; unfold dns_message.DataRule.run_name; simp [hnr', hres]
        have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (t, m1) := by
          simp [dns_message.ReadMessage.run_data, lift, hat_m, hget_part, hdn1,
            dns_message.ReadMessage.settle, m1]
        refine ⟨core.num.Usize.saturating_add taken t, m1, ?_, rfl, rfl, rfl, rfl,
          by simp [m1, ho_val]; omega, Or.inl ⟨err, rfl, rfl⟩⟩
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, ht_ne0, ht_val_nz, lift]
        exact DnsData.loop_out m1 bytes _ (.Err err) rfl
  | false =>
    obtain ⟨rl, hrl, hrl_pos, hrl_names⟩ := dataRule_run_length_pos m.data m.offset.val hv hb
    let count := core.cmp.impls.OrdUsize.min
      (core.cmp.impls.OrdUsize.min (Slice.len (Slice.drop bytes taken)) rl)
      (core.num.Usize.saturating_sub m.record.data.end m.offset)
    have hcnt_val : count.val = min n rl.val := by
      simp only [count]; rw [ord_usize_min_val, ord_usize_min_val, Slice.len_val, hrem_len, hend_val]; omega
    have hcnt_pos : 1 ≤ count.val := by omega
    have hcnt_val_nz : count.val ≠ 0 := by omega
    have hcnt_le_n : count.val ≤ n := by omega
    have hcnt_ne0 : count != 0#usize := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hcnt_pos; simp at hcnt_pos
    obtain ⟨part, hget_part, hpart_take⟩ := DnsData.get_to (Slice.drop bytes taken) count
      (by simp [Slice.drop]; omega)
    obtain ⟨sk, hsk, hskv⟩ := DnsData.usize_sub_some count 1#usize (by simp; omega)
    have hskv' : sk.val = count.val - 1 := by simpa using hskv
    have hsk_lt : sk.val < part.val.length := by
      rw [hpart_take]; simp [hrem_len]; omega
    let last := part.val[sk.val]'hsk_lt
    have hget_last : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        part sk = ok (some last) := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hsk_lt, last]
    let i3 := core.num.Usize.saturating_add m.offset sk
    have hi3v : i3.val = m.offset.val + sk.val := by
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
    obtain ⟨dr, hdr, hvd, hnot_dr⟩ := dataRule_skip_valid m.data m.offset.val sk hv hb
      (fun sk' lf' tr' sc' heq hne => by have := hrl_names sk' lf' tr' sc' heq hne; omega)
    obtain ⟨r, dr', hpb, hvd'⟩ := dataRule_plain_byte_valid dr last i3 (by rw [hi3v]; exact hvd)
      hnot_dr (by omega)
    have hnotf_dr : ∀ e, dr ≠ .Failed e := by
      cases dr with
      | Failed _ => cases hvd
      | _ => intro _ h; cases h
    have hadv := data_byte_of_plain dr dr' last i3 m.lengths m.labels hnotf_dr hnot_dr r hpb
    obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some i3 (by omega)
    have ho1_eq : o1.val = m.offset.val + count.val := by omega
    have ho1_neE : o1 ≠ m.record.data.end := fun h => by
      have := congrArg UScalar.val h; omega
    have hbyte_step : ∃ m1,
        dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
          { m with offset := i3, data := dr } last = ok m1 ∧
        m1.opt_seen = m.opt_seen ∧ m1.section = m.section ∧
        m1.have = m.have ∧ m1.fixed = m.fixed ∧ 12 ≤ m1.offset.val ∧
        ((∃ err, m1.out = some (.Err err) ∧ m1.stage = .Done) ∨
         (m1 = { m with offset := o1, data := dr' } ∧ ValidRule dr' o1.val)) := by
      cases r with
      | Err err =>
        have hrb : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
            { m with offset := i3, data := dr } last =
            ok { m with offset := o1, stage := .Done, data := .Failed err, out := some (.Err err) } := by
          simp [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte,
            dns_message.ReadMessage.advance_byte, hs, ho,
            dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full,
            lift, ho1, core.option.Option.ok_or, Library.result_branch_ok, hadv,
            dns_message.ReadMessage.settle]
        exact ⟨_, hrb, rfl, rfl, rfl, rfl, by simp [ho1_eq]; omega, Or.inl ⟨err, rfl, rfl⟩⟩
      | Ok _ =>
        have hvd'' := hvd' rfl
        have hnotf : ∀ e, dr' ≠ .Failed e := fun e h => by rw [h] at hvd''; exact hvd''
        have hrb : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
            { m with offset := i3, data := dr } last =
            ok { m with offset := o1, data := dr' } := by
          unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte
            dns_message.ReadMessage.advance_byte
          simp only [hs, ho, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full,
            core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, ho1,
            core.option.Option.ok_or, Library.result_branch_ok, hadv]
          cases dr' with
          | Failed e => exact absurd rfl (hnotf e)
          | _ => simp [ho1_neE, dns_message.ReadMessage.settle, hs, ho]
        exact ⟨_, hrb, rfl, rfl, rfl, rfl, by simp [ho1_eq]; omega, Or.inr ⟨rfl, by rw [ho1v]; exact hvd''⟩⟩
    obtain ⟨m1, hm1, hopt1, hsec1, hhv1, hfx1, hoff12_1, hcase1⟩ := hbyte_step
    have hrd1 : dns_message.ReadMessage.run_data m (Slice.drop bytes taken) = ok (count, m1) := by
      unfold dns_message.ReadMessage.run_data
      simp only [lift, bind_ok, hb, Bool.false_eq_true, ↓reduceIte, hrl, hget_part, hsk,
        hget_last, hdr, hm1, count, i3, last]
    let tk1 := core.num.Usize.saturating_add taken count
    have htk1v : tk1.val = taken.val + count.val := by
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; exact Nat.min_eq_right (by omega)
    rcases hcase1 with ⟨err, hout1, hst1⟩ | ⟨rfl, hvd1⟩
    · refine ⟨tk1, m1, ?_, hopt1, hsec1, hhv1, hfx1, hoff12_1, Or.inl ⟨err, hout1, hst1⟩⟩
      conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, hcnt_ne0, hcnt_val_nz, lift]
      exact DnsData.loop_out m1 bytes tk1 (.Err err) hout1
    · have hstep : runLoop m bytes taken true = runLoop { m with offset := o1, data := dr' } bytes tk1 true := by
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        simp [hfull, hget_rem, dns_message.ReadMessage.run_stage, hs, hrd1, hcnt_ne0, hcnt_val_nz, lift, runLoop, tk1]
      have hdrop1 : bytes.val.drop tk1.val = msg.drop o1.val := by
        rw [htk1v, ← List.drop_drop, hdrop, List.drop_drop, ho1_eq]
      obtain ⟨tf, mf, hloop, hopt, hsec, hhv, hfx, hoff12, hout1⟩ :=
        ih (msg.length - o1.val) (by omega) { m with offset := o1, data := dr' } tk1 tbl
          rfl hrep (fun e he => by simp only; have := hprior e he; omega) (by simp only; omega)
          hs ho hvd1 (by simp only; omega) hcut hmax hdrop1 (by omega)
      exact ⟨tf, mf, by rw [hstep, hloop], hopt, hsec, hhv, hfx, hoff12, hout1⟩

end DnsRData
