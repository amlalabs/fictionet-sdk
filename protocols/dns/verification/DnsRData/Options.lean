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


end DnsRData
