import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsFraming
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Read.Be16
import DnsEngine.Effect.Responder.Read.Start

/-! # The header words the responder reads

* `be16_answers`, `be16_value`: `responder::read::be16` answers inside the
  query, and its answer is the spec's `Dns.be16` of the query's octets.
* `start_reads`: the query `responder::read::start` makes holds the header's
  ID, flag word and QDCOUNT (RFC 1035 4.1.1), and nothing taken yet.

Each reads its call through the call's effect lemma. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-- `be16` answers when both octets are inside the query. -/
theorem be16_answers (x : Slice U8) (at_ : Std.Usize) (h : at_.val + 2 ≤ x.val.length) :
    ∃ v, responder.read.be16 x at_ = ok v := by
  have h0 : at_.val < x.length := by change at_.val < x.val.length; omega
  obtain ⟨at1, -, hat1v⟩ := DnsEffect.Lib.ok_of_spec
    (UScalar.add_spec (x := at_) (y := 1#usize) (by have := x.property; scalar_tac))
  have hat : at1.val = at_.val + 1 := by simpa using hat1v
  have h1 : at1.val < x.length := by change at1.val < x.val.length; omega
  have hb0 : (x.val[at_.val]'h0).val < 256 := by scalar_tac
  have hb1 : (x.val[at1.val]'h1).val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 (x.val[at_.val]'h0)).val = (x.val[at_.val]'h0).val := by scalar_tac
  have hc1 : (UScalar.cast .U16 (x.val[at1.val]'h1)).val = (x.val[at1.val]'h1).val := by scalar_tac
  obtain ⟨hi, -, hhiv0, -⟩ := DnsEffect.Lib.ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (x.val[at_.val]'h0)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hhiv : hi.val = (x.val[at_.val]'h0).val * 256 := by
    rw [hc0, Nat.shiftLeft_eq] at hhiv0
    have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
    rw [hsize, show (8#i32).toNat = 8 by decide] at hhiv0
    rw [hhiv0, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hi ||| UScalar.cast .U16 (x.val[at1.val]'h1), (DnsEffect.Responder.Read.be16_effect _ _ _).mpr
    (.read (DnsEffect.Responder.Names.octet_of_lt h0) hat (DnsEffect.Responder.Names.octet_of_lt h1) ?_)⟩
  rw [UScalar.val_or, hhiv, hc1]
  have hshift : (x.val[at_.val]'h0).val * 256 = (x.val[at_.val]'h0).val <<< 8 := by
    rw [Nat.shiftLeft_eq]
  rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt hb1, Nat.shiftLeft_eq]

/-- What `be16` answers inside the query is the spec's `Dns.be16`. -/
theorem be16_value {x : Slice U8} {at_ : Std.Usize} {v : Std.U16} (h : at_.val + 2 ≤ x.val.length)
    (run : responder.read.be16 x at_ = ok v) : v.val = Dns.be16 wire(x.val) at_.val := by
  cases (DnsEffect.Responder.Read.be16_effect x at_ v).mp run with
  | @read hi lo next _ high after low value =>
    have h0 : at_.val < x.length := by change at_.val < x.val.length; omega
    have h1 : next.val < x.length := by change next.val < x.val.length; omega
    have ehi : responder.names.octet x at_ = ok (x.val[at_.val]!) := by
      rw [DnsEffect.Responder.Names.octet_of_lt h0, getElem!_pos x.val at_.val h0]
    have elo : responder.names.octet x next = ok (x.val[next.val]!) := by
      rw [DnsEffect.Responder.Names.octet_of_lt h1, getElem!_pos x.val next.val h1]
    rw [value, DnsEffect.Lib.ok_inj (high.symm.trans ehi), DnsEffect.Lib.ok_inj (low.symm.trans elo),
      DnsFraming.be16_at x.val at_.val h, after]

/-- The query `start` makes: the header's ID, flag word and QDCOUNT, no
question or OPT taken yet. -/
structure StartReads (q : Slice U8) (Q : responder.read.Query) : Prop where
  id_val : Q.id.val = Dns.be16 wire(q.val) 0
  flags_val : Q.flags.val = Dns.be16 wire(q.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 wire(q.val) 4
  questions_zero : Q.questions.val = 0
  opts_zero : Q.opts.val = 0
  first_none : Q.first = none
  opt_none : Q.opt = none

theorem start_reads {q : Slice U8} {Q : responder.read.Query} (h12 : 12 ≤ q.val.length)
    (run : responder.read.start q = ok Q) : StartReads q Q := by
  cases (DnsEffect.Responder.Read.start_effect q Q).mp run with
  | read id flags qdcount started =>
    exact {
      id_val := by rw [started.id]; exact be16_value (by simp; omega) id
      flags_val := by rw [started.flags]; exact be16_value (by simp; omega) flags
      qdcount_val := by rw [started.qdcount]; exact be16_value (by simp; omega) qdcount
      questions_zero := by rw [started.questions]; rfl
      opts_zero := by rw [started.opts]; rfl
      first_none := started.first
      opt_none := started.opt }

/-- `start` answers on a query of at least a header's 12 octets. -/
theorem start_total (q : Slice U8) (h12 : 12 ≤ q.val.length) :
    ∃ Q, responder.read.start q = ok Q := by
  obtain ⟨i, hi⟩ := be16_answers q 0#usize (by simp; omega)
  obtain ⟨f, hf⟩ := be16_answers q 2#usize (by simp; omega)
  obtain ⟨c, hc⟩ := be16_answers q 4#usize (by simp; omega)
  exact DnsEffect.Responder.Read.start_answers q hi hf hc

end DnsResponderRead
