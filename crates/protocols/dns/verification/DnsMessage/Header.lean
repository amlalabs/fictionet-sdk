import FictionetProtoDns
import FictionetProtoDnsPz
import PzBe
import PzProofs
import Library
import Dns.Witnesses.Fixtures
import Dns.Facts.Profiles
import DnsFraming
import DnsName
import DnsNameRun
import DnsData
import DnsRData

/-! # Whole-message DNS parsing: `ReadMessage` against `Dns.decodeWith`

Connects the Aeneas translation of `Message::parser` and `ReadMessage::{run, next,
end, opt_present}` in `crates/protocols/dns/src/dns/message.rs` end-to-end across all five
sections (Header → Question → Answer → Authority → Additional) against the RFC spec:
`Dns.decodeWith`, `Dns.decodeLenient`, `Dns.decode`, `Dns.Valid`,
`Dns.ReceiverDecodes`, `Dns.ReceiverDecompressionRecommended`, `Dns.RR.RDataValid`,
`Dns.receivedQuestions`, `Dns.optScan`, `Dns.scanSection`, `Dns.recoveredOpt`, and
`Dns.recoverAdditionalOpt`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

abbrev RM := dns_message.ReadMessage

/-! ## Arithmetic & wire-encoding helpers -/

theorem be32_at (l : List U8) (k : Nat) (h : k + 4 ≤ l.length) :
    Dns.be32 wire(l) k =
      ((l[k]!.val * 256 + l[k + 1]!.val) * 256 + l[k + 2]!.val) * 256 + l[k + 3]!.val := by
  induction k generalizing l with
  | zero =>
    match l, h with
    | a :: b :: c :: d :: rest, _ =>
      simp [Dns.be32, Dns.slice, Dns.beNat, DnsFraming.ofW_toNat]
    | [], h | [_], h | [_, _], h | [_, _, _], h => simp at h
  | succ k ih =>
    match l, h with
    | _ :: rest, h =>
      have := ih rest (by simp at h; omega)
      simpa [Dns.be32, Dns.slice] using this
    | [], h => simp at h

theorem be16_eq_41_iff (a b : U8) :
    a.val * 256 + b.val = 41 ↔ a = 0#u8 ∧ b = 41#u8 := by
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  constructor
  · intro h
    exact ⟨UScalar.eq_of_val_eq (by show a.val = 0; omega),
           UScalar.eq_of_val_eq (by show b.val = 41; omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem decodeName_len1_iff (M : Dns.Bytes) (tbl : Dns.Table) (limit pos : Nat)
    (n : Dns.Name) (e : Nat) (tbl' : Dns.Table)
    (h : Dns.decodeName M tbl limit pos = .ok (n, e, tbl')) :
    e - pos = 1 ↔ Dns.octet M pos = 0 := by
  rw [DnsName.decodeName_eq] at h
  cases hrl : Dns.readLabels M tbl limit pos with
  | error _ => rw [hrl] at h; simp [Bind.bind, Except.bind] at h
  | ok r =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    rw [hrl] at h
    by_cases hlong : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · simp [Bind.bind, Except.bind, hlong, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [Bind.bind, Except.bind, hlong, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      by_cases hlt : pos < limit
      · generalize hb : Dns.octet M pos = b
        by_cases h0 : b = 0
        · rw [DnsName.rl_root M tbl limit pos hlt (by rw [hb, h0])] at hrl
          simp only [Except.ok.injEq, Prod.mk.injEq] at hrl
          obtain ⟨-, -, -, rfl⟩ := hrl
          simp [h0]
        · by_cases h64 : b < 64
          · rw [DnsName.rl_label M tbl limit pos b hlt hb h0 h64] at hrl
            by_cases hfit : pos + 1 + b ≤ limit
            · rw [ite_eq_left hfit] at hrl
              cases hrl2 : Dns.readLabels M tbl limit (pos + 1 + b) with
              | error _ => rw [hrl2] at hrl; simp [Bind.bind, Except.bind] at hrl
              | ok r2 =>
                obtain ⟨ls2, tpos2, tail2, e2⟩ := r2
                rw [hrl2] at hrl
                simp only [Bind.bind, Except.bind, pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hrl
                obtain ⟨-, -, -, rfl⟩ := hrl
                have hge := (DnsRData.readLabels_bounds M tbl limit _ (pos + 1 + b) rfl ls2 tpos2 tail2 e2 hrl2).1
                have : e2 - pos ≠ 1 := by omega
                simp [this, h0]
            · rw [ite_eq_right hfit] at hrl; cases hrl
          · by_cases h192 : 192 ≤ b
            · rw [DnsName.rl_ptr M tbl limit pos b hlt hb h192] at hrl
              by_cases hfit : pos + 2 ≤ limit
              · rw [ite_eq_left hfit] at hrl
                cases hlu : List.lookup ((b - 192) * 256 + Dns.octet M (pos + 1)) tbl with
                | none => rw [hlu] at hrl; cases hrl
                | some t =>
                  rw [hlu] at hrl
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hrl
                  obtain ⟨-, -, -, rfl⟩ := hrl
                  simp [h0]
              · rw [ite_eq_right hfit] at hrl; cases hrl
            · obtain ⟨err, herr⟩ := DnsName.rl_ext M tbl limit pos b hlt hb (by omega) (by omega)
              rw [herr] at hrl; cases hrl
      · rw [Dns.readLabels] at hrl; simp [hlt] at hrl

theorem opt_present_eq (m : RM) :
    dns_message.ReadMessage.opt_present m =
      ok (m.opt_seen ||
        (m.section != 0#usize && 2 ≤ m.have.val &&
         m.fixed.val[0]! = 0#u8 && m.fixed.val[1]! = 41#u8)) := by
  unfold dns_message.ReadMessage.opt_present
  by_cases hopt : m.opt_seen
  · simp [hopt]
  · simp only [hopt, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    by_cases hs : m.section != 0#usize
    · simp only [hs, ↓reduceIte, Bool.true_and]
      have hge : (m.have ≥ 2#usize) ↔ 2 ≤ m.have.val := by
        simp [GE.ge, UScalar.le_equiv]
      by_cases hh : 2 ≤ m.have.val
      · have hh' : m.have ≥ 2#usize := hge.mpr hh
        obtain ⟨a0, ha0, ha0v⟩ := Library.ok_of_spec
          (Array.index_usize_spec m.fixed 0#usize (by simp))
        obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec
          (Array.index_usize_spec m.fixed 1#usize (by simp))
        simp only [hh', hh, ↓reduceIte, ha0, bind_ok, decide_true, Bool.true_and]
        have ha0e : a0 = m.fixed.val[0]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; exact ha0v
        have ha1e : a1 = m.fixed.val[1]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; exact ha1v
        by_cases h0 : a0 = 0#u8
        · rw [← ha0e, ← ha1e]; simp [h0, ha1]
        · rw [← ha0e]; simp [h0]
      · have hh' : ¬ (m.have ≥ 2#usize) := fun h => hh (hge.mp h)
        simp [hh', hh]
    · simp [hs]

/-! ## Short fixed-field consumption (`< need` bytes left in `Header`/`Question`/`Record`) -/

/-- `ReadMessage::byte` in a fixed-field stage (`Header`, `Question`, `Record`) when
`m.have + 1 < need`: stores the byte at `m.fixed[m.have]`, increments `offset` and
`have`, and stays in the same stage with `out = none`. -/
theorem fixed_byte_short (m : RM) (b : U8) (need : Nat)
    (hst : (m.stage = .Header ∧ need = 12) ∨ (m.stage = .Question ∧ need = 4) ∨
           (m.stage = .Record ∧ need = 10))
    (ho : m.out = none) (hh : m.have.val + 1 < need) (hmax : m.offset.val + 1 ≤ Usize.max) :
    ∃ (o1 h1 : Usize) (fx1 : Std.Array U8 12#usize),
      o1.val = m.offset.val + 1 ∧ h1.val = m.have.val + 1 ∧
      fx1.val = m.fixed.val.set m.have.val b ∧
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.byte m b =
        ok { m with offset := o1, fixed := fx1, «have» := h1 } := by
  have h12 : m.have.val < 12 := by rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hlen12 : m.fixed.val.length = 12 := by simp
  obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some m.offset hmax
  obtain ⟨h1, hh1, hh1v⟩ := DnsData.usize_succ_some m.have (by scalar_tac)
  let fx1 := m.fixed.from_slice (m.fixed.to_slice.set_opt m.have (some b))
  have hfx1 : fx1.val = m.fixed.val.set m.have.val b := by
    show (m.fixed.from_slice _).val = _
    rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, Array.to_slice])]
    simp [Slice.set_opt_val_eq, Array.to_slice, DnsName.set_opt_some]
  have hne : h1 ≠ DnsRData.mkUsize need := fun h => by
    have := congrArg UScalar.val h
    rw [hh1v, DnsRData.mkUsize_val _ (by rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> scalar_tac)] at this
    omega
  refine ⟨o1, h1, fx1, ho1v, hh1v, hfx1, ?_⟩
  have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
    rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      simp [DnsData.full_eq, hs, ho]
  rw [DnsData.byte_eq]
  rcases hst with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · have hne12 : h1 ≠ 12#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
    have hadv := DnsData.advance_byte_fixed_short m b o1 h1 12#usize (Or.inl hs) ho1 hh1
      (by omega : m.have.val < m.fixed.val.length) fx1 rfl
      (by simp [dns_message.ReadMessage.fixed_size, hs]) hne12
    simp [hfull, hadv, DnsData.settle_eq]
  · have hne4 : h1 ≠ 4#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
    have hadv := DnsData.advance_byte_fixed_short m b o1 h1 4#usize (Or.inr (Or.inl hs)) ho1 hh1
      (by omega : m.have.val < m.fixed.val.length) fx1 rfl
      (by simp [dns_message.ReadMessage.fixed_size, hs]) hne4
    simp [hfull, hadv, DnsData.settle_eq]
  · have hne10 : h1 ≠ 10#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
    have hadv := DnsData.advance_byte_fixed_short m b o1 h1 10#usize (Or.inr (Or.inr hs)) ho1 hh1
      (by omega : m.have.val < m.fixed.val.length) fx1 rfl
      (by simp [dns_message.ReadMessage.fixed_size, hs]) hne10
    simp [hfull, hadv, DnsData.settle_eq]

/-- Running `runLoop` from a fixed-field stage when fewer than `need` bytes remain
consumes every remaining byte into `fixed`, stays in `m.stage` with `out = none`,
and records the first two bytes in `fixed[0..2]` whenever at least 2 bytes remain. -/
theorem fixed_short_loop (bytes : Slice U8) (need : Nat) :
    ∀ (y : List U8) (m : RM) (taken : Usize),
      ((m.stage = .Header ∧ need = 12) ∨ (m.stage = .Question ∧ need = 4) ∨
       (m.stage = .Record ∧ need = 10)) →
      m.out = none → m.have.val + y.length < need →
      m.offset.val + y.length ≤ Usize.max →
      bytes.val.drop taken.val = y → taken.val ≤ bytes.val.length →
      ∃ (t o' h' : Usize) (fx' : Std.Array U8 12#usize),
        t.val = taken.val + y.length ∧ o'.val = m.offset.val + y.length ∧
        h'.val = m.have.val + y.length ∧
        (∀ i < m.have.val, fx'.val[i]! = m.fixed.val[i]!) ∧
        (∀ j < y.length, fx'.val[m.have.val + j]! = y[j]!) ∧
        DnsData.runLoop m bytes taken true =
          ok (t, { m with offset := o', fixed := fx', «have» := h' }) := by
  intro y
  induction y with
  | nil =>
    intro m taken hst ho hh hmax hdrop htle
    have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
      rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
        simp [DnsData.full_eq, hs, ho]
    have hrem_nil : (Slice.drop bytes taken).val = [] := by simpa [Slice.drop] using hdrop
    have hget_rem := DnsData.get_from bytes taken htle
    have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        (Slice.drop bytes taken) 0#usize = ok none := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, hrem_nil]
    have hrf : dns_message.ReadMessage.run_fixed m (Slice.drop bytes taken) = ok (0#usize, m) := by
      unfold dns_message.ReadMessage.run_fixed
      by_cases hh0 : m.have != 0#usize
      · rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
          simp [dns_message.ReadMessage.fixed_size, hs, hh0]
      · rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
          simp [dns_message.ReadMessage.fixed_size, hs, hh0, core.slice.Slice.get,
            core.slice.index.SliceIndexRangeToUsizeSlice.get, Slice.length, hrem_nil]
    have hsat : core.num.Usize.saturating_add taken 0#usize = taken := by
      apply UScalar.eq_of_val_eq
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; scalar_tac
    refine ⟨taken, m.offset, m.have, m.fixed, by simp, by simp, by simp,
      fun _ _ => rfl, fun _ h => by simp at h, ?_⟩
    rw [DnsData.runLoop, DnsData.run_loop_eq]
    rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;> (
      simp [hfull, hget_rem, DnsData.run_stage_eq, hs, hrf, hget0, hsat]
      rw [DnsData.run_loop_eq]
      simp
      cases m; simp at hs; subst hs; rfl)
  | cons b ys ih =>
    intro m taken hst ho hh hmax hdrop htle
    have hlen_rem : (Slice.drop bytes taken).val.length = ys.length + 1 := by
      simp [Slice.drop, hdrop]
    have hfull : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full m = ok false := by
      rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
        simp [DnsData.full_eq, hs, ho]
    have hget_rem := DnsData.get_from bytes taken htle
    have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        (Slice.drop bytes taken) 0#usize = ok (some b) := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, Slice.drop, hdrop]
    have hrf : dns_message.ReadMessage.run_fixed m (Slice.drop bytes taken) = ok (0#usize, m) := by
      unfold dns_message.ReadMessage.run_fixed
      by_cases hh0 : m.have != 0#usize
      · rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;>
          simp [dns_message.ReadMessage.fixed_size, hs, hh0]
      · have hlt : (Slice.drop bytes taken).length < need := by
          simp only [Slice.length, hlen_rem]; simp at hh; omega
        have hlen_sub : bytes.val.length - taken.val < need := by
          have := congrArg List.length hdrop; simp at this; simp at hh; omega
        rcases hst with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
        · have hnot : ¬ (12 ≤ bytes.val.length - taken.val) := by omega
          simp [dns_message.ReadMessage.fixed_size, hs, hh0, core.slice.Slice.get,
            core.slice.index.SliceIndexRangeToUsizeSlice.get, hnot]
        · have hnot : ¬ (4 ≤ bytes.val.length - taken.val) := by omega
          simp [dns_message.ReadMessage.fixed_size, hs, hh0, core.slice.Slice.get,
            core.slice.index.SliceIndexRangeToUsizeSlice.get, hnot]
        · have hnot : ¬ (10 ≤ bytes.val.length - taken.val) := by omega
          simp [dns_message.ReadMessage.fixed_size, hs, hh0, core.slice.Slice.get,
            core.slice.index.SliceIndexRangeToUsizeSlice.get, hnot]
    obtain ⟨o1, h1, fx1, ho1v, hh1v, hfx1, hbyte⟩ :=
      fixed_byte_short m b need hst ho (by simp at hh; omega) (by simp at hmax; omega)
    let tk1 := core.num.Usize.saturating_add taken 1#usize
    have htk1v : tk1.val = taken.val + 1 := by
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
      have hlen_b : taken.val + (ys.length + 1) = bytes.val.length := by
        have := congrArg List.length hdrop; simp at this; omega
      have : bytes.val.length ≤ Usize.max := by scalar_tac
      exact Nat.min_eq_right (by simp; omega)
    have hdrop1 : bytes.val.drop tk1.val = ys := by
      rw [htk1v, ← List.drop_drop, hdrop]; rfl
    have hst1 : ({ m with offset := o1, fixed := fx1, «have» := h1 }.stage = .Header ∧ need = 12) ∨
        ({ m with offset := o1, fixed := fx1, «have» := h1 }.stage = .Question ∧ need = 4) ∨
        ({ m with offset := o1, fixed := fx1, «have» := h1 }.stage = .Record ∧ need = 10) := hst
    obtain ⟨tf, of, hf, fxf, htfv, hofv, hhfv, hprev, hnew, hloop⟩ :=
      ih { m with offset := o1, fixed := fx1, «have» := h1 } tk1 hst1 ho
        (by simp only [hh1v]; simp at hh; omega) (by simp only [ho1v]; simp at hmax; omega)
        hdrop1 (by have := congrArg List.length hdrop; simp at this; omega)
    refine ⟨tf, of, hf, fxf, by simp [htfv, htk1v]; omega, by simp [hofv, ho1v]; omega,
      by simp [hhfv, hh1v]; omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [hprev i (by simp [hh1v]; omega), hfx1, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero]
        rw [hprev m.have.val (by simp [hh1v]), hfx1]
        have hlt12 : m.have.val < m.fixed.val.length := by
          rcases hst with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlt12]
      | succ j' =>
        have := hnew j' (by simp at hj; omega)
        simpa [hh1v, Nat.add_assoc, Nat.add_comm 1 j'] using this
    · rw [DnsData.runLoop, DnsData.run_loop_eq]
      rcases hst with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ <;> (
        simp [hfull, hget_rem, DnsData.run_stage_eq, hs, hrf, hget0, hbyte]
        simpa [hs, DnsData.runLoop, tk1, show (1#usize != 0#usize) = true by decide] using hloop)

/-! ## Header stage -/

theorem header_stage_full (msg : Slice U8) (h12 : 12 ≤ msg.val.length)
    (hmax : msg.val.length + 32 ≤ Usize.max) :
    ∃ p0, dns_message.Message.parser = ok p0 ∧
    ∃ (h : dns_message.Header) (s' : Usize) (c : Std.Array U16 4#usize) (p1 : RM),
      dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (12#usize, p1) ∧
      Dns.decodeHeader wire(msg.val) = Dns.decodeHeader wire(h.id.val ++ h.flags.val) ∧
      (core.num.U16.from_be_bytes h.id).val = (Dns.decodeHeader wire(msg.val)).id.val ∧
      c.val.map UScalar.val =
        [Dns.be16 wire(msg.val) 4, Dns.be16 wire(msg.val) 6,
         Dns.be16 wire(msg.val) 8, Dns.be16 wire(msg.val) 10] ∧
      s'.val = DnsRData.nextSection c 0 ∧
      p1.offset = 12#usize ∧
      p1.counts = c ∧
      p1.section = s' ∧
      p1.stage = (if 4 ≤ s'.val then .Done else .Name) ∧
      p1.scan = ⟨.Ok false, 12#usize, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ ∧
      p1.have = 0#usize ∧
      p1.opt_seen = false ∧
      DnsRData.TableRep p1.lengths [] ∧
      p1.out = some (.Ok (if 4 ≤ s'.val then .Last (.Header h) else .More (.Header h))) := by
  obtain ⟨p0, hp0⟩ : ∃ p0, dns_message.Message.parser = ok p0 :=
    ⟨_, by simp only [dns_message.Message.parser, DnsName.nameScan_new_eq, bind_ok]; rfl⟩
  have hp0_eq : p0 = {
      lengths := Array.repeat 16384#usize 0#u8,
      offset := 0#usize,
      stage := .Header,
      counts := Array.repeat 4#usize 0#u16,
      «section» := 0#usize,
      «name» := { wire := fictionet_codec.parse.Span.EMPTY },
      scan := ⟨.Ok false, 12#usize, 0#u8, 0#u8, none, 0#usize, .Allowed⟩,
      labels := Array.repeat 128#usize (0#u16, 0#u8),
      fixed := Array.repeat 12#usize 0#u8,
      «have» := 0#usize,
      record := { «name» := { wire := fictionet_codec.parse.Span.EMPTY },
                  kind := 0#u16, «class» := 0#u16, ttl := 0#u32,
                  data := fictionet_codec.parse.Span.EMPTY },
      data := .Opaque,
      opt_seen := false,
      out := none } := by
    simp only [dns_message.Message.parser, DnsName.nameScan_new_eq, bind_ok, ok.injEq] at hp0
    exact hp0.symm
  obtain ⟨fixed, hget_fixed, hfixed_val⟩ := DnsData.get_to msg 12#usize (by simpa using h12)
  have hfixed_len : fixed.length = 12 := by simp [Slice.length, hfixed_val, h12]
  obtain ⟨rH, hrH, -, hrH12⟩ := DnsFraming.header_read fixed
  obtain ⟨h, restH, rfl, -, hdh_f, hid_f, hq_f, han_f, hns_f, har_f⟩ := hrH12 (by omega)
  have htake12 : ∀ i, i < 12 → Dns.octet wire(fixed.val) i = Dns.octet wire(msg.val) i := by
    intro i hi
    simp [hfixed_val, Dns.octet, List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  have hbe_eq : ∀ k, k + 2 ≤ 12 → Dns.be16 wire(fixed.val) k = Dns.be16 wire(msg.val) k := by
    intro k hk
    rw [DnsFraming.be16_at fixed.val k (by rw [hfixed_val]; simp; omega),
        DnsFraming.be16_at msg.val k (by omega)]
    simp [hfixed_val, List.getElem!_eq_getElem?_getD, List.getElem?_take, show k < 12 by omega,
      show k + 1 < 12 by omega]
  have hdh_msg : Dns.decodeHeader wire(msg.val) = Dns.decodeHeader wire(h.id.val ++ h.flags.val) := by
    rw [DnsFraming.decodeHeader_take wire(msg.val), ← hdh_f, DnsFraming.decodeHeader_take wire(fixed.val)]
    have : wire(msg.val).take 4 = wire(fixed.val).take 4 := by
      rw [hfixed_val]; simp [List.map_take, List.take_take]
    rw [this]
  have hid_msg : (core.num.U16.from_be_bytes h.id).val = (Dns.decodeHeader wire(msg.val)).id.val := by
    rw [hid_f]; simp [Dns.decodeHeader, hbe_eq 0 (by omega)]
  let q0 := core.num.U16.from_be_bytes h.questions
  let q1 := core.num.U16.from_be_bytes h.answers
  let q2 := core.num.U16.from_be_bytes h.authorities
  let q3 := core.num.U16.from_be_bytes h.additionals
  let c : Std.Array U16 4#usize := Array.make 4#usize [q0, q1, q2, q3]
  have hc_map : c.val.map UScalar.val =
      [Dns.be16 wire(msg.val) 4, Dns.be16 wire(msg.val) 6,
       Dns.be16 wire(msg.val) 8, Dns.be16 wire(msg.val) 10] := by
    simp [c, q0, q1, q2, q3, hq_f, han_f, hns_f, har_f,
      hbe_eq 4 (by omega), hbe_eq 6 (by omega), hbe_eq 8 (by omega), hbe_eq 10 (by omega)]
  have hsat12 : core.num.Usize.saturating_add 0#usize 12#usize = 12#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]; simp; omega
  obtain ⟨fxA, hg0_fx, hg1_fx, a1_fx, ha1_fx, ha2_fx⟩ : ∃ (fxA : Std.Array U8 12#usize) (hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) fixed 0#usize = ok (some (fixed.val[0]'(by rw [hfixed_val]; simp; omega))))
      (hg1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) fixed 1#usize = ok (some (fixed.val[1]'(by rw [hfixed_val]; simp; omega))))
      (a1 : Std.Array U8 12#usize),
      Array.update p0.fixed 0#usize (fixed.val[0]'(by rw [hfixed_val]; simp; omega)) = ok a1 ∧
      Array.update a1 1#usize (fixed.val[1]'(by rw [hfixed_val]; simp; omega)) = ok fxA := by
    have hlt0 : (0#usize).val < fixed.val.length := by rw [hfixed_val]; simp; omega
    have hlt1 : (1#usize).val < fixed.val.length := by rw [hfixed_val]; simp; omega
    have hg0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) fixed 0#usize =
        ok (some (fixed.val[0]'hlt0)) := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt0]
    have hg1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) fixed 1#usize =
        ok (some (fixed.val[1]'hlt1)) := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt1]
    obtain ⟨a1, ha1, _⟩ := Library.ok_of_spec
      (Array.update_spec p0.fixed 0#usize (fixed.val[0]'hlt0) (by simp))
    obtain ⟨a2, ha2, _⟩ := Library.ok_of_spec
      (Array.update_spec a1 1#usize (fixed.val[1]'hlt1) (by simp))
    exact ⟨a2, hg0, hg1, a1, ha1, ha2⟩
  have hp0_st : p0.stage = .Header := by rw [hp0_eq]
  have hp0_hv : p0.have = 0#usize := by rw [hp0_eq]
  have hp0_off : p0.offset = 0#usize := by rw [hp0_eq]
  have hp0_out : p0.out = none := by rw [hp0_eq]
  have hp0_opt : p0.opt_seen = false := by rw [hp0_eq]
  have hp0_sec : p0.section = 0#usize := by rw [hp0_eq]
  let mMid : RM := { p0 with offset := 12#usize, fixed := fxA, «have» := 12#usize, counts := c }
  obtain ⟨s', hs', hadv⟩ := DnsRData.advance_spec mMid
  have hrep0 : DnsRData.TableRep p0.lengths [] := by
    intro k hk
    have hl_eq : p0.lengths = Array.repeat 16384#usize 0#u8 := by rw [hp0_eq]
    rw [hl_eq]
    simp only [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate,
      List.lookup_nil]
    have hk' : k < (16384#usize : Usize).val := by simpa using hk
    simp [hk', hk]
  let p1 : RM := {
      lengths := p0.lengths, offset := 12#usize,
      stage := if 4 ≤ s'.val then .Done else .Name,
      counts := c, «section» := s', «name» := p0.name,
      scan := ⟨.Ok false, 12#usize, 0#u8, 0#u8, none, 0#usize, .Allowed⟩,
      labels := p0.labels, fixed := fxA, «have» := 0#usize,
      record := p0.record, data := p0.data, opt_seen := false,
      out := some (.Ok (if 4 ≤ s'.val then .Last (.Header h) else .More (.Header h))) }
  have hrf : dns_message.ReadMessage.run_fixed p0 msg = ok (12#usize, p1) := by
    unfold dns_message.ReadMessage.run_fixed
    have hfd : dns_message.ReadMessage.fixed_done
        { p0 with offset := 12#usize, stage := .Header, fixed := fxA, «have» := 12#usize } fixed =
        ok (.Ok (), p1) := by
      unfold dns_message.ReadMessage.fixed_done
      simp [hrH, Pz.u16_get]
      let mMid' : RM := { p0 with offset := 12#usize, stage := .Header, counts := c, fixed := fxA, «have» := 12#usize }
      have hm_eq : mMid' = mMid := by simp [mMid', mMid, hp0_st]
      change (do
        let self1 ← dns_message.ReadMessage.advance mMid'
        let (s1, b1) ← match self1.stage with
          | .Header => ok (dns_message.Stage.Header, false)
          | .Name => ok (dns_message.Stage.Name, false)
          | .Question => ok (dns_message.Stage.Question, false)
          | .Record => ok (dns_message.Stage.Record, false)
          | .Data => ok (dns_message.Stage.Data, false)
          | .Done => ok (dns_message.Stage.Done, true)
        if b1 = true then ok (core.result.Result.Ok (), { self1 with stage := s1, out := some (core.result.Result.Ok (.Last (.Header h))) })
        else ok (core.result.Result.Ok (), { self1 with stage := s1, out := some (core.result.Result.Ok (.More (.Header h))) })) = ok (.Ok (), p1)
      rw [hm_eq, hadv, bind_ok]
      by_cases h4 : 4 ≤ s'.val <;> simp [h4, p1, mMid, hp0_opt]
    simp only [dns_message.ReadMessage.fixed_size, hp0_st, hp0_hv, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hget_fixed, bind_ok, hg0_fx, hg1_fx, ha1_fx, ha2_fx, hp0_off, lift, hsat12]
    rw [hfd, bind_ok]
    simp [DnsData.settle_eq]
  have hrun : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run p0 msg = ok (12#usize, p1) := by
    rw [DnsData.run_eq, DnsData.run_loop_eq]
    have hfull0 : dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.full p0 = ok false := by
      simp [DnsData.full_eq, hp0_st, hp0_out]
    have hget0 := DnsData.get_from msg 0#usize (by simp)
    have hdrop0 : Slice.drop msg 0#usize = msg := by
      apply Slice.ext; simp [Slice.drop]
    rw [hdrop0] at hget0
    simp [hfull0, hget0, DnsData.run_stage_eq, hp0_st, hrf, hsat12]
    exact DnsData.loop_out p1 msg 12#usize
      (.Ok (if 4 ≤ s'.val then .Last (.Header h) else .More (.Header h))) rfl
  refine ⟨p0, hp0, h, s', c, p1, hrun, hdh_msg, hid_msg, hc_map, by simpa [mMid, hp0_sec] using hs',
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrep0, rfl⟩

/-! ## `NameScan` preserves `start` -/

theorem nameScan_byte_start (s : dns_message.NameScan) (b : U8) (o : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (s' : dns_message.NameScan) (L' : Std.Array U8 16384#usize) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.byte s b o L B = ok (s', L', B')) :
    s'.start = s.start :=
  (DnsName.nameScan_byte_preserves s b o L B s' L' B' h).1

theorem nameScan_fold_start : ∀ (l : List U8) (st0 st : DnsName.St),
    st0.2.2.2.val + l.length ≤ Usize.max →
    List.foldlM DnsName.step st0 l = ok st →
    st.1.start = st0.1.start := by
  intro l; induction l with
  | nil => intro st0 st _ h; simp only [List.foldlM_nil, pure, ok.injEq] at h; subst h; rfl
  | cons b ls ih =>
    intro st0 st hmax h
    rw [List.foldlM_cons] at h
    obtain ⟨st1, hstep, hrest⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨s0, L0, B0, o0⟩ := st0
    rcases hr0 : s0.result with (_ | _) | e
    · obtain ⟨o1, ho1, hso⟩ := DnsName.step_open s0 L0 B0 o0 b hr0 (by simp at hmax; omega)
      rw [hso] at hstep
      obtain ⟨⟨s1, L1, B1⟩, hbyte, hst1⟩ := DnsNameRun.bind_ok_inv hstep
      have hst1' : ok (s1, L1, B1, o1) = ok st1 := hst1
      simp only [ok.injEq] at hst1'; subst hst1'
      have hih := ih (s1, L1, B1, o1) st (by simp at hmax ⊢; omega) hrest
      exact hih.trans (nameScan_byte_start _ _ _ _ _ _ _ _ hbyte)
    · rw [DnsName.step] at hstep; simp only [hr0, ok.injEq] at hstep; subst hstep
      exact ih _ st (by simp at hmax ⊢; omega) hrest
    · rw [DnsName.step] at hstep; simp only [hr0, ok.injEq] at hstep; subst hstep
      exact ih _ st (by simp at hmax ⊢; omega) hrest

theorem parser_eq :
    dns_message.Message.parser = ok {
      lengths := Array.repeat 16384#usize 0#u8,
      offset := 0#usize,
      stage := .Header,
      counts := Array.repeat 4#usize 0#u16,
      «section» := 0#usize,
      «name» := { wire := fictionet_codec.parse.Span.EMPTY },
      scan := ⟨.Ok false, 12#usize, 0#u8, 0#u8, none, 0#usize, .Allowed⟩,
      labels := Array.repeat 128#usize (0#u16, 0#u8),
      fixed := Array.repeat 12#usize 0#u8,
      «have» := 0#usize,
      record := { «name» := { wire := fictionet_codec.parse.Span.EMPTY },
                  kind := 0#u16, «class» := 0#u16, ttl := 0#u32,
                  data := fictionet_codec.parse.Span.EMPTY },
      data := .Opaque,
      opt_seen := false,
      out := none } := by
  simp only [dns_message.Message.parser, DnsName.nameScan_new_eq, bind_ok]

theorem fixed_size_eq (m : RM) :
    dns_message.ReadMessage.fixed_size m = match m.stage with
      | .Header => ok 12#usize
      | .Question => ok 4#usize
      | _ => ok 10#usize := by
  unfold dns_message.ReadMessage.fixed_size
  cases m.stage <;> rfl

theorem run_fixed_eq (m : RM) (bytes : Slice U8) :
    dns_message.ReadMessage.run_fixed m bytes = (do
      let need ← dns_message.ReadMessage.fixed_size m
      if m.have != 0#usize then ok (0#usize, m)
      else
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := need }
        match o with
        | none => ok (0#usize, m)
        | some fixed =>
          let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) fixed 0#usize
          let o2 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) fixed 1#usize
          let a ← match o1, o2 with
            | some high, some low =>
              let a1 ← Array.update m.fixed 0#usize high
              Array.update a1 1#usize low
            | _, _ => ok m.fixed
          let i := core.num.Usize.saturating_add m.offset need
          let (result, self1) ← dns_message.ReadMessage.fixed_done { m with offset := i, fixed := a, «have» := need } fixed
          let self2 ← dns_message.ReadMessage.settle self1 result
          ok (need, self2)) := by
  unfold dns_message.ReadMessage.run_fixed
  congr 1; funext need
  by_cases hh : m.have != 0#usize
  · simp [hh]
  · simp only [hh, ↓reduceIte, lift, bind_ok]
    refine congrArg (Std.bind _) (funext fun o => ?_)
    cases o with
    | none => rfl
    | some fixed =>
      dsimp only
      refine congrArg (Std.bind _) (funext fun o1 => ?_)
      refine congrArg (Std.bind _) (funext fun o2 => ?_)
      cases o1 <;> cases o2 <;> rfl

theorem name_step_eq (m : RM) :
    dns_message.ReadMessage.name_step m =
      match m.scan.result with
      | .Ok true =>
        ok (.Ok (), { m with
          stage := if m.section = 0#usize then .Question else .Record,
          «name» := { wire := { start := m.scan.start, «end» := m.offset } } })
      | .Ok false => ok (.Ok (), m)
      | .Err err => ok (.Err err, m) := by
  unfold dns_message.ReadMessage.name_step
  cases h : m.scan.result with
  | Ok b =>
    cases b with
    | false => simp [Library.result_branch_ok]
    | true => by_cases hs : m.section = 0#usize <;> simp [Library.result_branch_ok, hs]
  | Err e => simp [Library.result_branch_err, Library.result_residual_same]

theorem run_name_eq (m : RM) (bytes : Slice U8) :
    dns_message.ReadMessage.run_name m bytes = (do
      let (taken, ns, a, a1) ← dns_message.NameScan.run m.scan bytes m.offset m.lengths m.labels
      let i := core.num.Usize.saturating_add m.offset taken
      let (result, self1) ← dns_message.ReadMessage.name_step
        { m with lengths := a, offset := i, scan := ns, labels := a1 }
      let self2 ← dns_message.ReadMessage.settle self1 result
      ok (taken, self2)) := by
  unfold dns_message.ReadMessage.run_name
  simp only [lift, bind_ok]

theorem next_eq (m : RM) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next m =
      ok (m.out, { m with out := none }) := by
  unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.next
  cases m.out <;> simp [core.option.Option.take]

theorem end_eq (m : RM) :
    dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end m =
      if m.offset = 0#usize then ok (.Ok (), m)
      else match m.stage with
        | .Done => ok (.Ok (), m)
        | _ => ok (.Err (.Shape .Cut), { m with stage := .Done }) := by
  unfold dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
  by_cases ho : m.offset = 0#usize
  · simp [ho]
  · simp only [ho, ↓reduceIte]
    rcases m with ⟨lengths, offset, stage, counts, sec, nm, scan, labels, fixed, hv, rec, data, opt, out⟩
    cases stage <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      core.convert.IntoFrom.into, dns_message.Error.Insts.CoreConvertFromFlaw.from]

theorem fixed_done_question_eq (m : RM) (fixed : Slice U8) (hs : m.stage = .Question) :
    dns_message.ReadMessage.fixed_done m fixed = (do
      let o ← fictionet_pz.split 4#usize fixed
      match o with
      | none => ok (.Err (.Shape .Cut), m)
      | some (a, _) =>
        let k0 ← Array.index_usize a 0#usize
        let k1 ← Array.index_usize a 1#usize
        let c0 ← Array.index_usize a 2#usize
        let c1 ← Array.index_usize a 3#usize
        let i := core.num.U16.from_be_bytes (Array.make 2#usize [k0, k1])
        let i1 := core.num.U16.from_be_bytes (Array.make 2#usize [c0, c1])
        dns_message.ReadMessage.complete m (.Question { «name» := m.name, kind := i, «class» := i1 })) := by
  rcases m with ⟨lengths, offset, stage, counts, sec, nm, scan, labels, fx, hv, rec, data, opt, out⟩
  simp only at hs; subst hs
  unfold dns_message.ReadMessage.fixed_done
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift]
  refine congrArg (Std.bind _) (funext fun o => ?_)
  cases o with
  | none => simp [core.convert.IntoFrom.into, dns_message.Error.Insts.CoreConvertFromFlaw.from]
  | some p =>
    rcases p with ⟨a, rest⟩
    simp only [uncurry_apply_pair]

theorem fixed_done_record_eq (m : RM) (fixed : Slice U8) (hs : m.stage = .Record) :
    dns_message.ReadMessage.fixed_done m fixed = (do
      let o ← fictionet_pz.split 10#usize fixed
      match o with
      | none => ok (.Err (.Shape .Cut), m)
      | some (a, _) =>
        let k0 ← Array.index_usize a 0#usize
        let k1 ← Array.index_usize a 1#usize
        let c0 ← Array.index_usize a 2#usize
        let c1 ← Array.index_usize a 3#usize
        let t0 ← Array.index_usize a 4#usize
        let t1 ← Array.index_usize a 5#usize
        let t2 ← Array.index_usize a 6#usize
        let t3 ← Array.index_usize a 7#usize
        let l0 ← Array.index_usize a 8#usize
        let l1 ← Array.index_usize a 9#usize
        let kind := core.num.U16.from_be_bytes (Array.make 2#usize [k0, k1])
        let cls := core.num.U16.from_be_bytes (Array.make 2#usize [c0, c1])
        let length := core.num.U16.from_be_bytes (Array.make 2#usize [l0, l1])
        let ttl := core.num.U32.from_be_bytes (Array.make 4#usize [t0, t1, t2, t3])
        let r ← core.option.Option.ok_or (Usize.checked_add m.offset (core.convert.num.FromUsizeU16.from length)) dns_message.Error.Length
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let record1 : dns_message.Record :=
            { «name» := m.name, kind, «class» := cls, ttl, data := { start := m.offset, «end» := val } }
          if kind = 41#u16 then
            if m.section != 3#usize then ok (.Err (.Opt .OutsideAdditional), { m with record := record1 })
            else
              let i2 ← fictionet_codec.parse.Span.len m.name.wire
              if i2 != 1#usize then ok (.Err (.Opt .NameNotRoot), { m with record := record1 })
              else if m.opt_seen then ok (.Err (.Opt .Multiple), { m with record := record1 })
              else
                let r1 ← dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from length) m.offset
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | .Continue val1 =>
                  if length = 0#u16 then
                    let (r2, self1) ← dns_message.ReadMessage.record_done
                      { m with stage := .Data, record := record1, data := val1, opt_seen := true }
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf2 with
                    | .Continue _ => ok (.Ok (), self1)
                    | .Break residual =>
                      let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame dns_message.Error) residual
                      ok (r3, self1)
                  else ok (.Ok (), { m with stage := .Data, record := record1, data := val1, opt_seen := true })
                | .Break residual =>
                  let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame dns_message.Error) residual
                  ok (r2, { m with record := record1, opt_seen := true })
          else
            let r1 ← dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from length) m.offset
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val1 =>
              if length = 0#u16 then
                let (r2, self1) ← dns_message.ReadMessage.record_done
                  { m with stage := .Data, record := record1, data := val1 }
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | .Continue _ => ok (.Ok (), self1)
                | .Break residual =>
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame dns_message.Error) residual
                  ok (r3, self1)
              else ok (.Ok (), { m with stage := .Data, record := record1, data := val1 })
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame dns_message.Error) residual
              ok (r2, { m with record := record1 })
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame dns_message.Error) residual
          ok (r1, m)) := by
  rcases m with ⟨lengths, offset, stage, counts, sec, nm, scan, labels, fx, hv, rec0, data, opt, out⟩
  simp only at hs; subst hs
  unfold dns_message.ReadMessage.fixed_done
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift]
  refine congrArg (Std.bind _) (funext fun o => ?_)
  cases o with
  | none => simp [core.convert.IntoFrom.into, dns_message.Error.Insts.CoreConvertFromFlaw.from]
  | some p =>
    rcases p with ⟨a, rest⟩
    simp only [uncurry_apply_pair]
    refine congrArg (Std.bind _) (funext fun k0 => ?_)
    refine congrArg (Std.bind _) (funext fun k1 => ?_)
    refine congrArg (Std.bind _) (funext fun c0 => ?_)
    refine congrArg (Std.bind _) (funext fun c1 => ?_)
    refine congrArg (Std.bind _) (funext fun t0 => ?_)
    refine congrArg (Std.bind _) (funext fun t1 => ?_)
    refine congrArg (Std.bind _) (funext fun t2 => ?_)
    refine congrArg (Std.bind _) (funext fun t3 => ?_)
    refine congrArg (Std.bind _) (funext fun l0 => ?_)
    refine congrArg (Std.bind _) (funext fun l1 => ?_)
    refine congrArg (Std.bind _) (funext fun r => ?_)
    refine congrArg (Std.bind _) (funext fun cf => ?_)
    cases cf with
    | Break residual => rfl
    | Continue val =>
      by_cases h41 : core.num.U16.from_be_bytes (Array.make 2#usize [k0, k1]) = 41#u16
      · simp only [h41, ↓reduceIte]
        by_cases hsec : sec != 3#usize
        · simp only [hsec, ↓reduceIte]
        · simp only [hsec, ↓reduceIte]
          refine congrArg (Std.bind _) (funext fun i2 => ?_)
          by_cases hi2 : i2 != 1#usize
          · simp only [hi2, ↓reduceIte]
          · simp only [hi2, ↓reduceIte]
            cases opt
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine congrArg (Std.bind _) (funext fun r1 => ?_)
              refine congrArg (Std.bind _) (funext fun cf1 => ?_)
              cases cf1 with
              | Break residual => rfl
              | Continue val1 =>
                by_cases hl0 : core.num.U16.from_be_bytes (Array.make 2#usize [l0, l1]) = 0#u16
                · simp only [hl0, ↓reduceIte]
                  refine congrArg (Std.bind _) (funext fun p2 => ?_)
                  rcases p2 with ⟨r2, self1⟩
                  simp only [uncurry_apply_pair]
                  refine congrArg (Std.bind _) (funext fun cf2 => ?_)
                  cases cf2 <;> rfl
                · simp only [hl0, ↓reduceIte]
            · simp only [↓reduceIte]
      · simp only [h41, ↓reduceIte]
        refine congrArg (Std.bind _) (funext fun r1 => ?_)
        refine congrArg (Std.bind _) (funext fun cf1 => ?_)
        cases cf1 with
        | Break residual => rfl
        | Continue val1 =>
          by_cases hl0 : core.num.U16.from_be_bytes (Array.make 2#usize [l0, l1]) = 0#u16
          · simp only [hl0, ↓reduceIte]
            refine congrArg (Std.bind _) (funext fun p2 => ?_)
            rcases p2 with ⟨r2, self1⟩
            simp only [uncurry_apply_pair]
            refine congrArg (Std.bind _) (funext fun cf2 => ?_)
            cases cf2 <;> rfl
          · simp only [hl0, ↓reduceIte]

end DnsMessage
